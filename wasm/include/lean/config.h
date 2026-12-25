// Replaces Lean's own config.h: the wasm build uses plain malloc instead of mimalloc.
#pragma once
#include <lean/version.h>
#define LEAN_IS_STAGE0 0
