// Step M75: counts the calls of step M30's finder in the linked program. The linker sends each call from another module here (`--wrap`), so neither step M51's
// source nor its emitted code is touched.
#include <lean/lean.h>

lean_object *__real_lp_KicsLean_Cleap_Bridge_M30Bound_find(lean_object *, lean_object *, lean_object *);

static size_t calls = 0;

lean_object *__wrap_lp_KicsLean_Cleap_Bridge_M30Bound_find(lean_object *lim, lean_object *n, lean_object *gs) {
    calls++;
    return __real_lp_KicsLean_Cleap_Bridge_M30Bound_find(lim, n, gs);
}

LEAN_EXPORT lean_obj_res m75_calls(void) { return lean_io_result_mk_ok(lean_usize_to_nat(calls)); }
