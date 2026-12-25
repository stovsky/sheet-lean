#!/bin/sh
# Compiles the engine to web/sheet.wasm.
#
# The Lean code is compiled twice from the same C that `lake build` writes: natively for the tests,
# and here for the browser. The rest is Lean's own core library and runtime, at the same version.
# Downloads about 180 MB (once) into .tools. Needs a Mac or Linux machine and git.
set -eu
cd "$(dirname "$0")/.."
root=$PWD
export LC_ALL=C  # so that files are always linked in the same order
tools=$root/.tools
version=$(sed 's/.*:v//' lean-toolchain)
prefix=$(lean --print-prefix)
jobs=$(getconf _NPROCESSORS_ONLN)

# ---- Tools, pinned ----
sdk_version=35
runtime_commit=6be762c4573d467cf3159beda61a8e74cc269a36   # v4.37.1
[ "$version" = 4.37.1 ] || { echo "update runtime_commit in wasm/build.sh for Lean $version"; exit 1; }
case "$(uname -s)-$(uname -m)" in
  Darwin-arm64) sdk=arm64-macos sum=257b6c4cf1fa06006418c59e7c53a5ccf7d7020a8f18698ddef5550c17db3109 ;;
  Darwin-x86_64) sdk=x86_64-macos sum= ;;
  Linux-aarch64) sdk=arm64-linux sum= ;;
  Linux-x86_64) sdk=x86_64-linux sum= ;;
  *) echo "no wasi-sdk for this machine"; exit 1 ;;
esac
if [ ! -x "$tools/wasi-sdk/bin/clang" ]; then
  mkdir -p "$tools/wasi-sdk"
  curl -sSfL -o "$tools/wasi-sdk.tar.gz" \
    "https://github.com/WebAssembly/wasi-sdk/releases/download/wasi-sdk-$sdk_version/wasi-sdk-$sdk_version.0-$sdk.tar.gz"
  if [ -n "$sum" ]; then echo "$sum  $tools/wasi-sdk.tar.gz" | shasum -a 256 -c - > /dev/null; fi
  tar xzf "$tools/wasi-sdk.tar.gz" -C "$tools/wasi-sdk" --strip-components=1
  rm "$tools/wasi-sdk.tar.gz"
fi
if [ ! -d "$tools/lean4/src/runtime" ]; then
  git clone -q --depth 1 --branch "v$version" --filter=blob:none --sparse https://github.com/leanprover/lean4 "$tools/lean4"
  git -C "$tools/lean4" sparse-checkout set --no-cone /src/runtime/ /src/util/ /src/include/
fi
[ "$(git -C "$tools/lean4" rev-parse HEAD)" = "$runtime_commit" ] || { echo "unexpected runtime source"; exit 1; }

cc="$tools/wasi-sdk/bin/clang --target=wasm32-wasip1 -O2 -DNDEBUG -ffunction-sections -fdata-sections -ffile-prefix-map=$tools/= -ffile-prefix-map=$root/="
cxx="$tools/wasi-sdk/bin/clang++ --target=wasm32-wasip1 -O2 -DNDEBUG -ffunction-sections -fdata-sections -ffile-prefix-map=$tools/= -ffile-prefix-map=$root/= -std=c++20"
# our config.h must be found before Lean's, so Lean's headers are copied next to it
out=$tools/wasm-$version
inc=$out/include
app=$root/.lake/wasm
mkdir -p "$inc/lean" "$out/core" "$out/runtime" "$app"
for f in "$prefix/include/lean/lean.h" "$prefix/include/lean/version.h" wasm/include/lean/config.h; do
  cmp -s "$f" "$inc/lean/${f##*/}" || cp "$f" "$inc/lean/"
done
for f in wasm/include/compat.h wasm/include/githash.h; do cmp -s "$f" "$inc/${f##*/}" || cp "$f" "$inc/"; done

# ---- Lean's core library (once per version) ----
if [ ! -f "$out/libcore.a" ]; then
  echo "compiling Lean's core library to wasm"
  cat > "$out/core.sh" <<'EOF'
set -eu
m=$(echo "${1%.lean}" | tr / .)
cd "$OUT/core"
printf '{"name":"%s","isModule":true,"importArts":{},"dynlibs":[],"plugins":[],"options":{}}' "$m" > "$m.json"
lean --setup="$m.json" -o "$m.olean" -c "$m.c" "$PREFIX/src/lean/$1" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
$CC -I"$OUT/include" -c "$m.c" -o "$m.o"
rm -f "$m.json" "$m.log" "$m".olean* "$m".ir* "$m.ilean" "$m.c"
EOF
  (cd "$prefix/src/lean"; find Init -name '*.lean'; echo Init.lean) |
    OUT=$out PREFIX=$prefix CC=$cc xargs -P "$jobs" -n 1 sh "$out/core.sh"
  "$tools/wasi-sdk/bin/llvm-ar" rcs "$out/libcore.a.tmp" "$out"/core/*.o
  mv "$out/libcore.a.tmp" "$out/libcore.a"
fi

# ---- Lean's runtime (once per version) ----
if [ ! -f "$out/libruntime.a" ]; then
  echo "compiling Lean's runtime to wasm"
  echo object alloc mpz mpn utf8 hash apply exception interrupt byteslice platform debug | tr ' ' '\n' |
    CXX=$cxx INC=$inc OUT=$out SRC=$tools/lean4/src xargs -P "$jobs" -n 1 sh -c \
      '$CXX -w -fignore-exceptions -include compat.h -I"$INC" -I"$SRC" -c "$SRC/runtime/$1.cpp" -o "$OUT/runtime/$1.o"' sh
  "$tools/wasi-sdk/bin/llvm-ar" rcs "$out/libruntime.a.tmp" "$out"/runtime/*.o
  mv "$out/libruntime.a.tmp" "$out/libruntime.a"
fi

# ---- The engine and the app ----
lake build Sheet App
rm -f "$app"/*.o
$cxx -I"$inc" -c wasm/glue.cpp -o "$app/glue.o"
# only modules that still have a source file: lake leaves old C files behind
find App.lean App Sheet.lean Sheet -name '*.lean' | sed 's/\.lean$//' | sort |
  CC=$cc INC=$inc OUT=$app xargs -P "$jobs" -n 1 sh -c \
    '$CC -I"$INC" -c ".lake/build/ir/$1.c" -o "$OUT/$(echo "$1" | tr / .).o"' sh
$cxx -mexec-model=reactor -Wl,--gc-sections -Wl,--strip-all -Wl,-z,stack-size=8388608 -Wl,--stack-first \
  "$app"/*.o "$out/libruntime.a" "$out/libcore.a" -o web/sheet.wasm
echo "web/sheet.wasm: $(wc -c < web/sheet.wasm | tr -d ' ') bytes, $(gzip -9 -c web/sheet.wasm | wc -c | tr -d ' ') compressed"
