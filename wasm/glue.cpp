// The only hand-written code between the web page and the Lean engine.
//
// The page calls the functions marked PAGE. They keep the current sheet and pass strings to the
// functions in App/Wasm.lean. Below them are the few pieces of Lean's runtime that a browser needs
// differently: no threads, no files, no exceptions.
#include <lean/lean.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>

#define PAGE(name) extern "C" __attribute__((export_name(#name)))

extern "C" {
lean_object * initialize_sheet_App(uint8_t builtin);
lean_object * sheet_load(lean_object * text);
lean_object * sheet_update(lean_object * app, lean_object * text);
lean_object * sheet_recomputed(lean_object * app);
lean_object * sheet_values(lean_object * app);
lean_object * race_start(uint32_t groups);
lean_object * race_order(lean_object * lane, uint32_t times);
lean_object * race_rate(lean_object * lane, uint32_t times);
uint32_t race_cells(lean_object * lane);
uint32_t race_recomputed(lean_object * lane);
uint32_t race_full(lean_object * lane);
}

static lean_object * app = nullptr;   // the current sheet
static lean_object * lane = nullptr;  // the race
static lean_object * reply = nullptr; // the last string handed to the page

// Lean functions use up the reference they are given. This one is for functions that only look.
static lean_object * look(lean_object * x) { lean_inc(x); return x; }

static const char * answer(lean_object * s) {
    if (reply) lean_dec(reply);
    reply = s;
    return lean_string_cstr(s);
}

PAGE(init) int page_init() {
    lean_object * r = initialize_sheet_App(1);
    return lean_io_result_is_ok(r);
}
PAGE(alloc) char * page_alloc(size_t n) { return static_cast<char *>(malloc(n)); }
PAGE(release) void page_release(char * p) { free(p); }

// Loads a sheet. Returns an empty string, or what is wrong, in which case the old sheet stays.
PAGE(load) const char * page_load(const char * text) {
    lean_object * r = sheet_load(lean_mk_string(text));
    lean_object * x = lean_ctor_get(r, 0);
    lean_inc(x);
    bool ok = lean_obj_tag(r) == 1;
    lean_dec(r);
    if (!ok) return answer(x);
    if (app) lean_dec(app);
    app = x;
    return "";
}
PAGE(update) void page_update(const char * text) { app = sheet_update(app, lean_mk_string(text)); }
PAGE(recomputed) const char * page_recomputed() { return answer(sheet_recomputed(look(app))); }
PAGE(values) const char * page_values() { return answer(sheet_values(look(app))); }

PAGE(race_start_) uint32_t page_race_start(uint32_t groups) {
    if (lane) { lean_dec(lane); lane = nullptr; }
    if (groups == 0) return 0;
    lean_object * r = race_start(groups);
    if (lean_obj_tag(r) == 0) return 0;
    lane = lean_ctor_get(r, 0);
    lean_inc(lane);
    lean_dec(r);
    return race_cells(look(lane));
}
PAGE(race_order_) uint32_t page_race_order(uint32_t times) { lane = race_order(lane, times); return race_recomputed(look(lane)); }
PAGE(race_rate_) uint32_t page_race_rate(uint32_t times) { lane = race_rate(lane, times); return race_recomputed(look(lane)); }
PAGE(race_full_) uint32_t page_race_full() { return race_full(look(lane)); }

// ---- Runtime pieces ----

namespace lean {
void initialize_alloc();
void initialize_object();
void save_stack_info(bool) {}
}

extern "C" void lean_initialize_runtime_module() {
    static bool done = false;
    if (done) return;
    done = true;
    lean::initialize_alloc();
    lean::initialize_object();
}

// Copied from io.cpp in Lean's runtime.
extern "C" lean_object * lean_st_mk_ref(lean_object * a) {
    lean_ref_object * o = reinterpret_cast<lean_ref_object *>(lean_alloc_small_object(sizeof(lean_ref_object)));
    lean_set_st_header(reinterpret_cast<lean_object *>(o), LeanRef, 0);
    o->m_value = a;
    return reinterpret_cast<lean_object *>(o);
}

// Startup seeds Lean's random number generator. Nothing here uses it.
extern "C" lean_object * lean_io_get_random_bytes(size_t n) {
    lean_object * r = lean_alloc_sarray(1, n, n);
    memset(lean_sarray_cptr(r), 0, n);
    return lean_io_result_mk_ok(r);
}

// Linked in by code that is never reached. Stopping is the right thing to do if it ever is.
extern "C" void * __cxa_allocate_exception(size_t) { abort(); }
extern "C" void __cxa_throw(void *, void *, void (*)(void *)) { abort(); }
extern "C" lean_object * lean_get_stderr() { abort(); }
extern "C" int getpid() { return 1; }
extern "C" int system(const char *) { abort(); }
