// Step M84: counts the calls of `LeastPoint.solve` in the linked program. The linker sends each call from another module here (`--wrap`), so neither the
// source of the search nor its emitted code is touched.
#include <lean/lean.h>

lean_object *__real_lp_KicsLean_Cleap_Bridge_LeastPoint_solve(lean_object *, lean_object *, lean_object *);

static size_t calls = 0;

lean_object *__wrap_lp_KicsLean_Cleap_Bridge_LeastPoint_solve(lean_object *gs, lean_object *fuel, lean_object *x) {
    calls++;
    return __real_lp_KicsLean_Cleap_Bridge_LeastPoint_solve(gs, fuel, x);
}

LEAN_EXPORT lean_obj_res m84_calls(void) { return lean_io_result_mk_ok(lean_usize_to_nat(calls)); }
