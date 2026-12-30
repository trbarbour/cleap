// Lean compiler output
// Module: Sums
// Imports: public import Init public meta import Init public import Cleap.Bridge.M143Sums
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* l_Lean_Elab_Command_liftTermElabM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_logInfo___at___00__private_Lean_Elab_DocString_Builtin_0__Lean_Doc_lean_runCommand_spec__1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_JsonNumber_fromInt(lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_String_splitOnAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
extern lean_object* lp_KicsLean_Cleap_Bridge_NegTableGen_showCmd;
lean_object* lp_KicsLean_Cleap_Bridge_NegShow_ask(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_Target_of(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_Target_known(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_read_x3f___at___00Cleap_Bridge_NegFind_direct_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_importedRelevantConstants_spec__0_spec__0_spec__1_spec__10_spec__12_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_read_x3f___at___00Cleap_Bridge_NegFind_direct_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* lp_KicsLean_Cleap_Bridge_NegFind_limits;
lean_object* lp_KicsLean_Cleap_Bridge_M143Sums_sum___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_get_num_heartbeats();
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_withShare___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegShow_Asked_settle_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegShow_Asked_record(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabStoreTraceAs_spec__0___redArg();
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getString(lean_object*);
lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0(lean_object*);
lean_object* l_Lean_Option_toJson___at___00Lean_Json_toStructured_x3f___at___00Lean_Server_FileWorker_sendServerRequest___at___00Lean_Server_FileWorker_runRefreshTasks_spec__0_spec__1_spec__3(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* l_List_zipIdxTR___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lp_KicsLean___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Cleap_Meta_PairGen_Predicted_originOf_spec__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_M143Sums_claim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_confirms_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_instReprWhy_repr(lean_object*, lean_object*);
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Array_toJson___at___00Lean_Server_Test_Runner_Client_instToJsonHyp_toJson_spec__1(lean_object*);
lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegShow_options(lean_object*);
lean_object* l_Lean_Elab_Command_liftTermElabM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_withScope___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_reply___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isMaxHeartbeat(lean_object*);
uint8_t l_Lean_Exception_isMaxRecDepth(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_Direct_text(lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_Choice_text(lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_Reply_text(lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_M143Sums_reply___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* l_Lean_Elab_Command_elabCommand(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_toList(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_M143Sums_reply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Meta_Atomic_atomically___at___00Cleap_Meta___aux__Cleap__Meta__Admissible______elabRules__Cleap__Meta__command_x23logic__witness____1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M202_M143_command_x23m143__find___00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "M143"};
static const lean_object* lp_M202_M143_command_x23m143__find___00__closed__0 = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__0_value;
static const lean_string_object lp_M202_M143_command_x23m143__find___00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "command#m143_find_"};
static const lean_object* lp_M202_M143_command_x23m143__find___00__closed__1 = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__1_value;
static const lean_ctor_object lp_M202_M143_command_x23m143__find___00__closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 54, 67, 217, 83, 229, 168, 3)}};
static const lean_ctor_object lp_M202_M143_command_x23m143__find___00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__2_value_aux_0),((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__1_value),LEAN_SCALAR_PTR_LITERAL(78, 249, 255, 248, 42, 209, 130, 134)}};
static const lean_object* lp_M202_M143_command_x23m143__find___00__closed__2 = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__2_value;
static const lean_string_object lp_M202_M143_command_x23m143__find___00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* lp_M202_M143_command_x23m143__find___00__closed__3 = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__3_value;
static const lean_ctor_object lp_M202_M143_command_x23m143__find___00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__3_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* lp_M202_M143_command_x23m143__find___00__closed__4 = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__4_value;
static const lean_string_object lp_M202_M143_command_x23m143__find___00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "#m143_find "};
static const lean_object* lp_M202_M143_command_x23m143__find___00__closed__5 = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__5_value;
static const lean_ctor_object lp_M202_M143_command_x23m143__find___00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__5_value)}};
static const lean_object* lp_M202_M143_command_x23m143__find___00__closed__6 = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__6_value;
static const lean_string_object lp_M202_M143_command_x23m143__find___00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* lp_M202_M143_command_x23m143__find___00__closed__7 = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__7_value;
static const lean_ctor_object lp_M202_M143_command_x23m143__find___00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__7_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* lp_M202_M143_command_x23m143__find___00__closed__8 = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__8_value;
static const lean_ctor_object lp_M202_M143_command_x23m143__find___00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M202_M143_command_x23m143__find___00__closed__9 = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__9_value;
static const lean_ctor_object lp_M202_M143_command_x23m143__find___00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__4_value),((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__6_value),((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__9_value)}};
static const lean_object* lp_M202_M143_command_x23m143__find___00__closed__10 = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__10_value;
static const lean_ctor_object lp_M202_M143_command_x23m143__find___00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__2_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__10_value)}};
static const lean_object* lp_M202_M143_command_x23m143__find___00__closed__11 = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__11_value;
LEAN_EXPORT const lean_object* lp_M202_M143_command_x23m143__find__ = (const lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__11_value;
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___closed__0 = (const lean_object*)&lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___closed__0_value;
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_Lean_Prod_toJson___at___00M143_src_spec__0(lean_object*);
static const lean_string_object lp_M202_M143_src___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "row"};
static const lean_object* lp_M202_M143_src___closed__0 = (const lean_object*)&lp_M202_M143_src___closed__0_value;
static const lean_string_object lp_M202_M143_src___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "line"};
static const lean_object* lp_M202_M143_src___closed__1 = (const lean_object*)&lp_M202_M143_src___closed__1_value;
static const lean_string_object lp_M202_M143_src___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "unknown"};
static const lean_object* lp_M202_M143_src___closed__2 = (const lean_object*)&lp_M202_M143_src___closed__2_value;
LEAN_EXPORT lean_object* lp_M202_M143_src(lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_src___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_mapTR_loop___at___00M143_rule_spec__0(lean_object*, lean_object*);
static const lean_string_object lp_M202_M143_rule___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sum"};
static const lean_object* lp_M202_M143_rule___closed__0 = (const lean_object*)&lp_M202_M143_rule___closed__0_value;
static const lean_ctor_object lp_M202_M143_rule___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M202_M143_rule___closed__0_value)}};
static const lean_object* lp_M202_M143_rule___closed__1 = (const lean_object*)&lp_M202_M143_rule___closed__1_value;
static lean_once_cell_t lp_M202_M143_rule___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143_rule___closed__2;
static const lean_string_object lp_M202_M143_rule___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "div"};
static const lean_object* lp_M202_M143_rule___closed__3 = (const lean_object*)&lp_M202_M143_rule___closed__3_value;
static const lean_ctor_object lp_M202_M143_rule___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M202_M143_rule___closed__3_value)}};
static const lean_object* lp_M202_M143_rule___closed__4 = (const lean_object*)&lp_M202_M143_rule___closed__4_value;
static lean_once_cell_t lp_M202_M143_rule___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143_rule___closed__5;
LEAN_EXPORT lean_object* lp_M202_M143_rule(lean_object*);
LEAN_EXPORT lean_object* lp_M202_Lean_List_toJson___at___00M143_derivation_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_mapTR_loop___at___00M143_derivation_spec__1(lean_object*, lean_object*);
static const lean_string_object lp_M202_M143_derivation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "lines"};
static const lean_object* lp_M202_M143_derivation___closed__0 = (const lean_object*)&lp_M202_M143_derivation___closed__0_value;
static const lean_string_object lp_M202_M143_derivation___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "last"};
static const lean_object* lp_M202_M143_derivation___closed__1 = (const lean_object*)&lp_M202_M143_derivation___closed__1_value;
LEAN_EXPORT lean_object* lp_M202_M143_derivation(lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_row(lean_object*);
LEAN_EXPORT lean_object* lp_M202_Lean_List_toJson___at___00M143_direct_spec__1(lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_mapTR_loop___at___00M143_direct_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_Lean_List_toJson___at___00M143_direct_spec__0(lean_object*);
static const lean_string_object lp_M202_M143_direct___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "answer"};
static const lean_object* lp_M202_M143_direct___closed__0 = (const lean_object*)&lp_M202_M143_direct___closed__0_value;
static const lean_string_object lp_M202_M143_direct___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "yes"};
static const lean_object* lp_M202_M143_direct___closed__1 = (const lean_object*)&lp_M202_M143_direct___closed__1_value;
static const lean_ctor_object lp_M202_M143_direct___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M202_M143_direct___closed__1_value)}};
static const lean_object* lp_M202_M143_direct___closed__2 = (const lean_object*)&lp_M202_M143_direct___closed__2_value;
static const lean_ctor_object lp_M202_M143_direct___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_direct___closed__0_value),((lean_object*)&lp_M202_M143_direct___closed__2_value)}};
static const lean_object* lp_M202_M143_direct___closed__3 = (const lean_object*)&lp_M202_M143_direct___closed__3_value;
static const lean_string_object lp_M202_M143_direct___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "names"};
static const lean_object* lp_M202_M143_direct___closed__4 = (const lean_object*)&lp_M202_M143_direct___closed__4_value;
static const lean_string_object lp_M202_M143_direct___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "us"};
static const lean_object* lp_M202_M143_direct___closed__5 = (const lean_object*)&lp_M202_M143_direct___closed__5_value;
static const lean_string_object lp_M202_M143_direct___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "result"};
static const lean_object* lp_M202_M143_direct___closed__6 = (const lean_object*)&lp_M202_M143_direct___closed__6_value;
static const lean_string_object lp_M202_M143_direct___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "no"};
static const lean_object* lp_M202_M143_direct___closed__7 = (const lean_object*)&lp_M202_M143_direct___closed__7_value;
static const lean_ctor_object lp_M202_M143_direct___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M202_M143_direct___closed__7_value)}};
static const lean_object* lp_M202_M143_direct___closed__8 = (const lean_object*)&lp_M202_M143_direct___closed__8_value;
static const lean_ctor_object lp_M202_M143_direct___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_direct___closed__0_value),((lean_object*)&lp_M202_M143_direct___closed__8_value)}};
static const lean_object* lp_M202_M143_direct___closed__9 = (const lean_object*)&lp_M202_M143_direct___closed__9_value;
static const lean_string_object lp_M202_M143_direct___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "rows"};
static const lean_object* lp_M202_M143_direct___closed__10 = (const lean_object*)&lp_M202_M143_direct___closed__10_value;
static const lean_string_object lp_M202_M143_direct___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "value"};
static const lean_object* lp_M202_M143_direct___closed__11 = (const lean_object*)&lp_M202_M143_direct___closed__11_value;
static const lean_string_object lp_M202_M143_direct___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "derivation"};
static const lean_object* lp_M202_M143_direct___closed__12 = (const lean_object*)&lp_M202_M143_direct___closed__12_value;
LEAN_EXPORT lean_object* lp_M202_M143_direct(lean_object*);
static const lean_string_object lp_M202_M143_recorded___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "hasResult"};
static const lean_object* lp_M202_M143_recorded___closed__0 = (const lean_object*)&lp_M202_M143_recorded___closed__0_value;
static const lean_ctor_object lp_M202_M143_recorded___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_direct___closed__1_value),((lean_object*)&lp_M202_M143_recorded___closed__0_value)}};
static const lean_object* lp_M202_M143_recorded___closed__1 = (const lean_object*)&lp_M202_M143_recorded___closed__1_value;
static const lean_string_object lp_M202_M143_recorded___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "certified"};
static const lean_object* lp_M202_M143_recorded___closed__2 = (const lean_object*)&lp_M202_M143_recorded___closed__2_value;
static const lean_ctor_object lp_M202_M143_recorded___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_direct___closed__7_value),((lean_object*)&lp_M202_M143_recorded___closed__2_value)}};
static const lean_object* lp_M202_M143_recorded___closed__3 = (const lean_object*)&lp_M202_M143_recorded___closed__3_value;
static const lean_string_object lp_M202_M143_recorded___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "excluded"};
static const lean_object* lp_M202_M143_recorded___closed__4 = (const lean_object*)&lp_M202_M143_recorded___closed__4_value;
static const lean_ctor_object lp_M202_M143_recorded___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_direct___closed__7_value),((lean_object*)&lp_M202_M143_recorded___closed__4_value)}};
static const lean_object* lp_M202_M143_recorded___closed__5 = (const lean_object*)&lp_M202_M143_recorded___closed__5_value;
static const lean_string_object lp_M202_M143_recorded___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "excludedUnknown"};
static const lean_object* lp_M202_M143_recorded___closed__6 = (const lean_object*)&lp_M202_M143_recorded___closed__6_value;
static const lean_ctor_object lp_M202_M143_recorded___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_direct___closed__7_value),((lean_object*)&lp_M202_M143_recorded___closed__6_value)}};
static const lean_object* lp_M202_M143_recorded___closed__7 = (const lean_object*)&lp_M202_M143_recorded___closed__7_value;
static const lean_string_object lp_M202_M143_recorded___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "open"};
static const lean_object* lp_M202_M143_recorded___closed__8 = (const lean_object*)&lp_M202_M143_recorded___closed__8_value;
static const lean_string_object lp_M202_M143_recorded___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "noRule"};
static const lean_object* lp_M202_M143_recorded___closed__9 = (const lean_object*)&lp_M202_M143_recorded___closed__9_value;
static const lean_ctor_object lp_M202_M143_recorded___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_recorded___closed__8_value),((lean_object*)&lp_M202_M143_recorded___closed__9_value)}};
static const lean_object* lp_M202_M143_recorded___closed__10 = (const lean_object*)&lp_M202_M143_recorded___closed__10_value;
static const lean_string_object lp_M202_M143_recorded___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "noCertificate"};
static const lean_object* lp_M202_M143_recorded___closed__11 = (const lean_object*)&lp_M202_M143_recorded___closed__11_value;
static const lean_ctor_object lp_M202_M143_recorded___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_recorded___closed__8_value),((lean_object*)&lp_M202_M143_recorded___closed__11_value)}};
static const lean_object* lp_M202_M143_recorded___closed__12 = (const lean_object*)&lp_M202_M143_recorded___closed__12_value;
static const lean_string_object lp_M202_M143_recorded___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "unattainable"};
static const lean_object* lp_M202_M143_recorded___closed__13 = (const lean_object*)&lp_M202_M143_recorded___closed__13_value;
static const lean_ctor_object lp_M202_M143_recorded___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_recorded___closed__8_value),((lean_object*)&lp_M202_M143_recorded___closed__13_value)}};
static const lean_object* lp_M202_M143_recorded___closed__14 = (const lean_object*)&lp_M202_M143_recorded___closed__14_value;
static const lean_string_object lp_M202_M143_recorded___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "notTotal"};
static const lean_object* lp_M202_M143_recorded___closed__15 = (const lean_object*)&lp_M202_M143_recorded___closed__15_value;
static const lean_ctor_object lp_M202_M143_recorded___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_recorded___closed__8_value),((lean_object*)&lp_M202_M143_recorded___closed__15_value)}};
static const lean_object* lp_M202_M143_recorded___closed__16 = (const lean_object*)&lp_M202_M143_recorded___closed__16_value;
static const lean_string_object lp_M202_M143_recorded___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "absent"};
static const lean_object* lp_M202_M143_recorded___closed__17 = (const lean_object*)&lp_M202_M143_recorded___closed__17_value;
static const lean_ctor_object lp_M202_M143_recorded___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_direct___closed__7_value),((lean_object*)&lp_M202_M143_recorded___closed__17_value)}};
static const lean_object* lp_M202_M143_recorded___closed__18 = (const lean_object*)&lp_M202_M143_recorded___closed__18_value;
LEAN_EXPORT lean_object* lp_M202_M143_recorded(lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_recorded___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_table(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_table___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__0 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__0_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "kernel"};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__1 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__1_value;
static const lean_ctor_object lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__1_value)}};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__2 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__2_value;
static const lean_ctor_object lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__2_value)}};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__3 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__3_value;
static const lean_ctor_object lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__4 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__4_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__5 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__5_value;
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M202_M143_orLimit___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "deterministic) timeout"};
static const lean_object* lp_M202_M143_orLimit___redArg___closed__0 = (const lean_object*)&lp_M202_M143_orLimit___redArg___closed__0_value;
static const lean_string_object lp_M202_M143_orLimit___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "deep recursion"};
static const lean_object* lp_M202_M143_orLimit___redArg___closed__1 = (const lean_object*)&lp_M202_M143_orLimit___redArg___closed__1_value;
static const lean_ctor_object lp_M202_M143_orLimit___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_orLimit___redArg___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M202_M143_orLimit___redArg___closed__2 = (const lean_object*)&lp_M202_M143_orLimit___redArg___closed__2_value;
static const lean_ctor_object lp_M202_M143_orLimit___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_orLimit___redArg___closed__0_value),((lean_object*)&lp_M202_M143_orLimit___redArg___closed__2_value)}};
static const lean_object* lp_M202_M143_orLimit___redArg___closed__3 = (const lean_object*)&lp_M202_M143_orLimit___redArg___closed__3_value;
static const lean_string_object lp_M202_M143_orLimit___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "depth"};
static const lean_object* lp_M202_M143_orLimit___redArg___closed__4 = (const lean_object*)&lp_M202_M143_orLimit___redArg___closed__4_value;
static const lean_ctor_object lp_M202_M143_orLimit___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_orLimit___redArg___closed__4_value)}};
static const lean_object* lp_M202_M143_orLimit___redArg___closed__5 = (const lean_object*)&lp_M202_M143_orLimit___redArg___closed__5_value;
static const lean_string_object lp_M202_M143_orLimit___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "heartbeats"};
static const lean_object* lp_M202_M143_orLimit___redArg___closed__6 = (const lean_object*)&lp_M202_M143_orLimit___redArg___closed__6_value;
static const lean_ctor_object lp_M202_M143_orLimit___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_orLimit___redArg___closed__6_value)}};
static const lean_object* lp_M202_M143_orLimit___redArg___closed__7 = (const lean_object*)&lp_M202_M143_orLimit___redArg___closed__7_value;
LEAN_EXPORT lean_object* lp_M202_M143_orLimit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_orLimit___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_orLimit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_orLimit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M202_M143_line___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\t"};
static const lean_object* lp_M202_M143_line___closed__0 = (const lean_object*)&lp_M202_M143_line___closed__0_value;
LEAN_EXPORT lean_object* lp_M202_M143_line(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_line___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_asCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_asCommand___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_fresh___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_fresh___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_fresh(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_fresh___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M202_M143_system___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Cleap"};
static const lean_object* lp_M202_M143_system___closed__0 = (const lean_object*)&lp_M202_M143_system___closed__0_value;
static const lean_string_object lp_M202_M143_system___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Bridge"};
static const lean_object* lp_M202_M143_system___closed__1 = (const lean_object*)&lp_M202_M143_system___closed__1_value;
static const lean_string_object lp_M202_M143_system___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "M143Flat"};
static const lean_object* lp_M202_M143_system___closed__2 = (const lean_object*)&lp_M202_M143_system___closed__2_value;
static const lean_string_object lp_M202_M143_system___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "flat"};
static const lean_object* lp_M202_M143_system___closed__3 = (const lean_object*)&lp_M202_M143_system___closed__3_value;
static const lean_ctor_object lp_M202_M143_system___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_system___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M202_M143_system___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_system___closed__4_value_aux_0),((lean_object*)&lp_M202_M143_system___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M202_M143_system___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_system___closed__4_value_aux_1),((lean_object*)&lp_M202_M143_system___closed__2_value),LEAN_SCALAR_PTR_LITERAL(242, 45, 178, 253, 76, 245, 18, 7)}};
static const lean_ctor_object lp_M202_M143_system___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_system___closed__4_value_aux_2),((lean_object*)&lp_M202_M143_system___closed__3_value),LEAN_SCALAR_PTR_LITERAL(118, 7, 35, 242, 239, 205, 129, 156)}};
static const lean_object* lp_M202_M143_system___closed__4 = (const lean_object*)&lp_M202_M143_system___closed__4_value;
static const lean_string_object lp_M202_M143_system___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "M143Sums"};
static const lean_object* lp_M202_M143_system___closed__5 = (const lean_object*)&lp_M202_M143_system___closed__5_value;
static const lean_string_object lp_M202_M143_system___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "sumRows"};
static const lean_object* lp_M202_M143_system___closed__6 = (const lean_object*)&lp_M202_M143_system___closed__6_value;
static const lean_ctor_object lp_M202_M143_system___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_system___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M202_M143_system___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_system___closed__7_value_aux_0),((lean_object*)&lp_M202_M143_system___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M202_M143_system___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_system___closed__7_value_aux_1),((lean_object*)&lp_M202_M143_system___closed__5_value),LEAN_SCALAR_PTR_LITERAL(42, 74, 94, 141, 211, 224, 176, 236)}};
static const lean_ctor_object lp_M202_M143_system___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_system___closed__7_value_aux_2),((lean_object*)&lp_M202_M143_system___closed__6_value),LEAN_SCALAR_PTR_LITERAL(252, 182, 178, 51, 171, 26, 161, 8)}};
static const lean_object* lp_M202_M143_system___closed__7 = (const lean_object*)&lp_M202_M143_system___closed__7_value;
static const lean_string_object lp_M202_M143_system___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "the rows aren't read"};
static const lean_object* lp_M202_M143_system___closed__8 = (const lean_object*)&lp_M202_M143_system___closed__8_value;
static lean_once_cell_t lp_M202_M143_system___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143_system___closed__9;
static const lean_string_object lp_M202_M143_system___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "the value isn't read"};
static const lean_object* lp_M202_M143_system___closed__10 = (const lean_object*)&lp_M202_M143_system___closed__10_value;
static lean_once_cell_t lp_M202_M143_system___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143_system___closed__11;
LEAN_EXPORT lean_object* lp_M202_M143_system(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_system___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_Lean_Prod_toJson___at___00M143_replied_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_M202_Lean_Prod_toJson___at___00M143_replied_spec__0___boxed(lean_object*);
static const lean_string_object lp_M202_M143_replied___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "why"};
static const lean_object* lp_M202_M143_replied___closed__0 = (const lean_object*)&lp_M202_M143_replied___closed__0_value;
static const lean_string_object lp_M202_M143_replied___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "table"};
static const lean_object* lp_M202_M143_replied___closed__1 = (const lean_object*)&lp_M202_M143_replied___closed__1_value;
static const lean_ctor_object lp_M202_M143_replied___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M202_M143_replied___closed__1_value)}};
static const lean_object* lp_M202_M143_replied___closed__2 = (const lean_object*)&lp_M202_M143_replied___closed__2_value;
static const lean_ctor_object lp_M202_M143_replied___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_replied___closed__0_value),((lean_object*)&lp_M202_M143_replied___closed__2_value)}};
static const lean_object* lp_M202_M143_replied___closed__3 = (const lean_object*)&lp_M202_M143_replied___closed__3_value;
static const lean_string_object lp_M202_M143_replied___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "limit"};
static const lean_object* lp_M202_M143_replied___closed__4 = (const lean_object*)&lp_M202_M143_replied___closed__4_value;
static const lean_string_object lp_M202_M143_replied___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "text"};
static const lean_object* lp_M202_M143_replied___closed__5 = (const lean_object*)&lp_M202_M143_replied___closed__5_value;
static const lean_ctor_object lp_M202_M143_replied___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__5_value)}};
static const lean_object* lp_M202_M143_replied___closed__6 = (const lean_object*)&lp_M202_M143_replied___closed__6_value;
static const lean_ctor_object lp_M202_M143_replied___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_replied___closed__5_value),((lean_object*)&lp_M202_M143_replied___closed__6_value)}};
static const lean_object* lp_M202_M143_replied___closed__7 = (const lean_object*)&lp_M202_M143_replied___closed__7_value;
static const lean_ctor_object lp_M202_M143_replied___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_replied___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M202_M143_replied___closed__8 = (const lean_object*)&lp_M202_M143_replied___closed__8_value;
static const lean_string_object lp_M202_M143_replied___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "direct"};
static const lean_object* lp_M202_M143_replied___closed__9 = (const lean_object*)&lp_M202_M143_replied___closed__9_value;
static const lean_string_object lp_M202_M143_replied___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "choice"};
static const lean_object* lp_M202_M143_replied___closed__10 = (const lean_object*)&lp_M202_M143_replied___closed__10_value;
static const lean_ctor_object lp_M202_M143_replied___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M202_M143_replied___closed__10_value)}};
static const lean_object* lp_M202_M143_replied___closed__11 = (const lean_object*)&lp_M202_M143_replied___closed__11_value;
static const lean_ctor_object lp_M202_M143_replied___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_replied___closed__0_value),((lean_object*)&lp_M202_M143_replied___closed__11_value)}};
static const lean_object* lp_M202_M143_replied___closed__12 = (const lean_object*)&lp_M202_M143_replied___closed__12_value;
LEAN_EXPORT lean_object* lp_M202_M143_replied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_replied___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M202_M143_commandM143__typed_____00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "commandM143_typed__"};
static const lean_object* lp_M202_M143_commandM143__typed_____00__closed__0 = (const lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__0_value;
static const lean_ctor_object lp_M202_M143_commandM143__typed_____00__closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 54, 67, 217, 83, 229, 168, 3)}};
static const lean_ctor_object lp_M202_M143_commandM143__typed_____00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__1_value_aux_0),((lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 37, 101, 163, 162, 157, 155, 86)}};
static const lean_object* lp_M202_M143_commandM143__typed_____00__closed__1 = (const lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__1_value;
static const lean_string_object lp_M202_M143_commandM143__typed_____00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "m143_typed "};
static const lean_object* lp_M202_M143_commandM143__typed_____00__closed__2 = (const lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__2_value;
static const lean_ctor_object lp_M202_M143_commandM143__typed_____00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__2_value)}};
static const lean_object* lp_M202_M143_commandM143__typed_____00__closed__3 = (const lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__3_value;
static const lean_string_object lp_M202_M143_commandM143__typed_____00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* lp_M202_M143_commandM143__typed_____00__closed__4 = (const lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__4_value;
static const lean_ctor_object lp_M202_M143_commandM143__typed_____00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__4_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* lp_M202_M143_commandM143__typed_____00__closed__5 = (const lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__5_value;
static const lean_ctor_object lp_M202_M143_commandM143__typed_____00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__5_value)}};
static const lean_object* lp_M202_M143_commandM143__typed_____00__closed__6 = (const lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__6_value;
static const lean_ctor_object lp_M202_M143_commandM143__typed_____00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__4_value),((lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__3_value),((lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__6_value)}};
static const lean_object* lp_M202_M143_commandM143__typed_____00__closed__7 = (const lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__7_value;
static const lean_ctor_object lp_M202_M143_commandM143__typed_____00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__4_value),((lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__7_value),((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__9_value)}};
static const lean_object* lp_M202_M143_commandM143__typed_____00__closed__8 = (const lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__8_value;
static const lean_ctor_object lp_M202_M143_commandM143__typed_____00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__1_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__8_value)}};
static const lean_object* lp_M202_M143_commandM143__typed_____00__closed__9 = (const lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__9_value;
LEAN_EXPORT const lean_object* lp_M202_M143_commandM143__typed____ = (const lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__9_value;
static const lean_string_object lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "TYPED"};
static const lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__0 = (const lean_object*)&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__0_value;
static const lean_string_object lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "key"};
static const lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__1 = (const lean_object*)&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__1_value;
static const lean_string_object lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "show"};
static const lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__2 = (const lean_object*)&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__2_value;
static const lean_string_object lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "find"};
static const lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__3 = (const lean_object*)&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__3_value;
static const lean_string_object lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "sums"};
static const lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__4 = (const lean_object*)&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__4_value;
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M202_M143_verdict___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* lp_M202_M143_verdict___closed__0 = (const lean_object*)&lp_M202_M143_verdict___closed__0_value;
static const lean_ctor_object lp_M202_M143_verdict___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_verdict___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* lp_M202_M143_verdict___closed__1 = (const lean_object*)&lp_M202_M143_verdict___closed__1_value;
static lean_once_cell_t lp_M202_M143_verdict___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143_verdict___closed__2;
static const lean_string_object lp_M202_M143_verdict___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* lp_M202_M143_verdict___closed__3 = (const lean_object*)&lp_M202_M143_verdict___closed__3_value;
static const lean_string_object lp_M202_M143_verdict___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* lp_M202_M143_verdict___closed__4 = (const lean_object*)&lp_M202_M143_verdict___closed__4_value;
static const lean_ctor_object lp_M202_M143_verdict___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_verdict___closed__3_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object lp_M202_M143_verdict___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_verdict___closed__5_value_aux_0),((lean_object*)&lp_M202_M143_verdict___closed__4_value),LEAN_SCALAR_PTR_LITERAL(90, 150, 134, 113, 145, 38, 173, 251)}};
static const lean_object* lp_M202_M143_verdict___closed__5 = (const lean_object*)&lp_M202_M143_verdict___closed__5_value;
static const lean_ctor_object lp_M202_M143_verdict___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M202_M143_verdict___closed__6 = (const lean_object*)&lp_M202_M143_verdict___closed__6_value;
static lean_once_cell_t lp_M202_M143_verdict___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143_verdict___closed__7;
static lean_once_cell_t lp_M202_M143_verdict___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143_verdict___closed__8;
static const lean_string_object lp_M202_M143_verdict___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NegFind"};
static const lean_object* lp_M202_M143_verdict___closed__9 = (const lean_object*)&lp_M202_M143_verdict___closed__9_value;
static const lean_string_object lp_M202_M143_verdict___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "numberOf"};
static const lean_object* lp_M202_M143_verdict___closed__10 = (const lean_object*)&lp_M202_M143_verdict___closed__10_value;
static const lean_ctor_object lp_M202_M143_verdict___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_system___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M202_M143_verdict___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_verdict___closed__11_value_aux_0),((lean_object*)&lp_M202_M143_system___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M202_M143_verdict___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_verdict___closed__11_value_aux_1),((lean_object*)&lp_M202_M143_verdict___closed__9_value),LEAN_SCALAR_PTR_LITERAL(187, 192, 190, 0, 81, 236, 183, 210)}};
static const lean_ctor_object lp_M202_M143_verdict___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_verdict___closed__11_value_aux_2),((lean_object*)&lp_M202_M143_verdict___closed__10_value),LEAN_SCALAR_PTR_LITERAL(69, 31, 100, 149, 56, 146, 132, 203)}};
static const lean_object* lp_M202_M143_verdict___closed__11 = (const lean_object*)&lp_M202_M143_verdict___closed__11_value;
static const lean_string_object lp_M202_M143_verdict___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cons"};
static const lean_object* lp_M202_M143_verdict___closed__12 = (const lean_object*)&lp_M202_M143_verdict___closed__12_value;
static const lean_ctor_object lp_M202_M143_verdict___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_verdict___closed__3_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object lp_M202_M143_verdict___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_verdict___closed__13_value_aux_0),((lean_object*)&lp_M202_M143_verdict___closed__12_value),LEAN_SCALAR_PTR_LITERAL(98, 170, 59, 223, 79, 132, 139, 119)}};
static const lean_object* lp_M202_M143_verdict___closed__13 = (const lean_object*)&lp_M202_M143_verdict___closed__13_value;
static lean_once_cell_t lp_M202_M143_verdict___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143_verdict___closed__14;
static lean_once_cell_t lp_M202_M143_verdict___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143_verdict___closed__15;
static const lean_string_object lp_M202_M143_verdict___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "accepted"};
static const lean_object* lp_M202_M143_verdict___closed__16 = (const lean_object*)&lp_M202_M143_verdict___closed__16_value;
static const lean_string_object lp_M202_M143_verdict___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "refused"};
static const lean_object* lp_M202_M143_verdict___closed__17 = (const lean_object*)&lp_M202_M143_verdict___closed__17_value;
LEAN_EXPORT lean_object* lp_M202_M143_verdict(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_verdict___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_M202_M143_changed___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143_changed___lam__0___closed__0;
LEAN_EXPORT lean_object* lp_M202_M143_changed___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_changed___lam__1(lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_changed___lam__2(lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_mapTR_loop___at___00M143_changed_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143_changed___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_mapTR_loop___at___00M143_changed_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_mapTR_loop___at___00M143_changed_spec__0(lean_object*, lean_object*);
static const lean_string_object lp_M202_M143_changed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "another result"};
static const lean_object* lp_M202_M143_changed___closed__0 = (const lean_object*)&lp_M202_M143_changed___closed__0_value;
static const lean_string_object lp_M202_M143_changed___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "numbers + 1"};
static const lean_object* lp_M202_M143_changed___closed__1 = (const lean_object*)&lp_M202_M143_changed___closed__1_value;
static const lean_string_object lp_M202_M143_changed___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "all zero"};
static const lean_object* lp_M202_M143_changed___closed__2 = (const lean_object*)&lp_M202_M143_changed___closed__2_value;
static const lean_string_object lp_M202_M143_changed___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "the first number + 1"};
static const lean_object* lp_M202_M143_changed___closed__3 = (const lean_object*)&lp_M202_M143_changed___closed__3_value;
static const lean_string_object lp_M202_M143_changed___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "turned round"};
static const lean_object* lp_M202_M143_changed___closed__4 = (const lean_object*)&lp_M202_M143_changed___closed__4_value;
static const lean_string_object lp_M202_M143_changed___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "one number left out"};
static const lean_object* lp_M202_M143_changed___closed__5 = (const lean_object*)&lp_M202_M143_changed___closed__5_value;
static const lean_closure_object lp_M202_M143_changed___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_M202_M143_changed___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_M202_M143_changed___closed__6 = (const lean_object*)&lp_M202_M143_changed___closed__6_value;
static const lean_closure_object lp_M202_M143_changed___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_M202_M143_changed___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_M202_M143_changed___closed__7 = (const lean_object*)&lp_M202_M143_changed___closed__7_value;
static const lean_closure_object lp_M202_M143_changed___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_M202_M143_changed___lam__2, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_M202_M143_changed___closed__8 = (const lean_object*)&lp_M202_M143_changed___closed__8_value;
static const lean_string_object lp_M202_M143_changed___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "no last line"};
static const lean_object* lp_M202_M143_changed___closed__9 = (const lean_object*)&lp_M202_M143_changed___closed__9_value;
static const lean_string_object lp_M202_M143_changed___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "another multiplier"};
static const lean_object* lp_M202_M143_changed___closed__10 = (const lean_object*)&lp_M202_M143_changed___closed__10_value;
static const lean_string_object lp_M202_M143_changed___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "a negative multiplier"};
static const lean_object* lp_M202_M143_changed___closed__11 = (const lean_object*)&lp_M202_M143_changed___closed__11_value;
static const lean_string_object lp_M202_M143_changed___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "a line says more"};
static const lean_object* lp_M202_M143_changed___closed__12 = (const lean_object*)&lp_M202_M143_changed___closed__12_value;
static const lean_string_object lp_M202_M143_changed___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "it ends at a row"};
static const lean_object* lp_M202_M143_changed___closed__13 = (const lean_object*)&lp_M202_M143_changed___closed__13_value;
static const lean_string_object lp_M202_M143_changed___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "a name left out"};
static const lean_object* lp_M202_M143_changed___closed__14 = (const lean_object*)&lp_M202_M143_changed___closed__14_value;
static const lean_string_object lp_M202_M143_changed___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "another row"};
static const lean_object* lp_M202_M143_changed___closed__15 = (const lean_object*)&lp_M202_M143_changed___closed__15_value;
static const lean_string_object lp_M202_M143_changed___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "rows turned round"};
static const lean_object* lp_M202_M143_changed___closed__16 = (const lean_object*)&lp_M202_M143_changed___closed__16_value;
static const lean_string_object lp_M202_M143_changed___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "another value"};
static const lean_object* lp_M202_M143_changed___closed__17 = (const lean_object*)&lp_M202_M143_changed___closed__17_value;
LEAN_EXPORT lean_object* lp_M202_M143_changed(lean_object*);
static const lean_string_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "commandM143_judge_[_,,]"};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__0 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__0_value;
static const lean_ctor_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 54, 67, 217, 83, 229, 168, 3)}};
static const lean_ctor_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__1_value_aux_0),((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__0_value),LEAN_SCALAR_PTR_LITERAL(120, 230, 35, 69, 129, 88, 246, 230)}};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__1 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__1_value;
static const lean_string_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "m143_judge "};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__2 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__2_value;
static const lean_ctor_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__2_value)}};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__3 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__3_value;
static const lean_ctor_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__4_value),((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__3_value),((lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__6_value)}};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__4 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__4_value;
static const lean_string_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__5 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__5_value;
static const lean_ctor_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__5_value)}};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__6 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__6_value;
static const lean_ctor_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__4_value),((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__4_value),((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__6_value)}};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__7 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__7_value;
static const lean_string_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__8 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__8_value;
static const lean_string_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__9 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__9_value;
static const lean_ctor_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__9_value)}};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__10 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__10_value;
static const lean_ctor_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 10}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__9_value),((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__8_value),((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__10_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__11 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__11_value;
static const lean_ctor_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__4_value),((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__7_value),((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__11_value)}};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__12 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__12_value;
static const lean_string_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__13 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__13_value;
static const lean_ctor_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__13_value)}};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__14 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__14_value;
static const lean_ctor_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__4_value),((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__12_value),((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__14_value)}};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__15 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__15_value;
static const lean_ctor_object lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__1_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__15_value)}};
static const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__16 = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__16_value;
LEAN_EXPORT const lean_object* lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d = (const lean_object*)&lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__16_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "JUDGED"};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__0 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__0_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "what"};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__1 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__1_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "evidence"};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__2 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__2_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "result there"};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__3 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__3_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "verdict"};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__4 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__4_value;
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M202_List_filterMapTR_go___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "from "};
static const lean_object* lp_M202_List_filterMapTR_go___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__1___closed__0 = (const lean_object*)&lp_M202_List_filterMapTR_go___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__1___closed__0_value;
LEAN_EXPORT lean_object* lp_M202_List_filterMapTR_go___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_filterMapTR_go___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "SUBJECT"};
static const lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__0 = (const lean_object*)&lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__0_value;
static const lean_string_object lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "i"};
static const lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__1 = (const lean_object*)&lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__1_value;
static const lean_string_object lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "unknowns"};
static const lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__2 = (const lean_object*)&lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__2_value;
static const lean_string_object lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "as found"};
static const lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__3 = (const lean_object*)&lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__3_value;
static const lean_array_object lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__4 = (const lean_object*)&lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__4_value;
LEAN_EXPORT lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(4, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__0 = (const lean_object*)&lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__0_value;
static const lean_string_object lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "no answer: "};
static const lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__1 = (const lean_object*)&lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__1_value;
static lean_once_cell_t lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__2;
LEAN_EXPORT lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___lam__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___closed__0 = (const lean_object*)&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___closed__0_value;
static const lean_ctor_object lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___boxed__const__1 = (const lean_object*)&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___boxed__const__1_value;
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M202_M143_commandM143__time_____00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "commandM143_time__"};
static const lean_object* lp_M202_M143_commandM143__time_____00__closed__0 = (const lean_object*)&lp_M202_M143_commandM143__time_____00__closed__0_value;
static const lean_ctor_object lp_M202_M143_commandM143__time_____00__closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 54, 67, 217, 83, 229, 168, 3)}};
static const lean_ctor_object lp_M202_M143_commandM143__time_____00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__time_____00__closed__1_value_aux_0),((lean_object*)&lp_M202_M143_commandM143__time_____00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 230, 208, 120, 120, 49, 198, 36)}};
static const lean_object* lp_M202_M143_commandM143__time_____00__closed__1 = (const lean_object*)&lp_M202_M143_commandM143__time_____00__closed__1_value;
static const lean_string_object lp_M202_M143_commandM143__time_____00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "m143_time "};
static const lean_object* lp_M202_M143_commandM143__time_____00__closed__2 = (const lean_object*)&lp_M202_M143_commandM143__time_____00__closed__2_value;
static const lean_ctor_object lp_M202_M143_commandM143__time_____00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__time_____00__closed__2_value)}};
static const lean_object* lp_M202_M143_commandM143__time_____00__closed__3 = (const lean_object*)&lp_M202_M143_commandM143__time_____00__closed__3_value;
static const lean_ctor_object lp_M202_M143_commandM143__time_____00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__4_value),((lean_object*)&lp_M202_M143_commandM143__time_____00__closed__3_value),((lean_object*)&lp_M202_M143_commandM143__typed_____00__closed__6_value)}};
static const lean_object* lp_M202_M143_commandM143__time_____00__closed__4 = (const lean_object*)&lp_M202_M143_commandM143__time_____00__closed__4_value;
static const lean_string_object lp_M202_M143_commandM143__time_____00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "command"};
static const lean_object* lp_M202_M143_commandM143__time_____00__closed__5 = (const lean_object*)&lp_M202_M143_commandM143__time_____00__closed__5_value;
static const lean_ctor_object lp_M202_M143_commandM143__time_____00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M143_commandM143__time_____00__closed__5_value),LEAN_SCALAR_PTR_LITERAL(29, 69, 134, 125, 237, 175, 69, 70)}};
static const lean_object* lp_M202_M143_commandM143__time_____00__closed__6 = (const lean_object*)&lp_M202_M143_commandM143__time_____00__closed__6_value;
static const lean_ctor_object lp_M202_M143_commandM143__time_____00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__time_____00__closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M202_M143_commandM143__time_____00__closed__7 = (const lean_object*)&lp_M202_M143_commandM143__time_____00__closed__7_value;
static const lean_ctor_object lp_M202_M143_commandM143__time_____00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_M143_command_x23m143__find___00__closed__4_value),((lean_object*)&lp_M202_M143_commandM143__time_____00__closed__4_value),((lean_object*)&lp_M202_M143_commandM143__time_____00__closed__7_value)}};
static const lean_object* lp_M202_M143_commandM143__time_____00__closed__8 = (const lean_object*)&lp_M202_M143_commandM143__time_____00__closed__8_value;
static const lean_ctor_object lp_M202_M143_commandM143__time_____00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M202_M143_commandM143__time_____00__closed__1_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&lp_M202_M143_commandM143__time_____00__closed__8_value)}};
static const lean_object* lp_M202_M143_commandM143__time_____00__closed__9 = (const lean_object*)&lp_M202_M143_commandM143__time_____00__closed__9_value;
LEAN_EXPORT const lean_object* lp_M202_M143_commandM143__time____ = (const lean_object*)&lp_M202_M143_commandM143__time_____00__closed__9_value;
static const lean_string_object lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "error"};
static const lean_object* lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___redArg___closed__0 = (const lean_object*)&lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__0;
static lean_once_cell_t lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__1;
static lean_once_cell_t lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__2;
static const lean_string_object lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "TIME"};
static const lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__3 = (const lean_object*)&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__3_value;
static const lean_string_object lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "beats"};
static const lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__4 = (const lean_object*)&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__4_value;
static const lean_string_object lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "said"};
static const lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__5 = (const lean_object*)&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__5_value;
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__0(lean_object* v_s_27_){
_start:
{
lean_object* v_header_28_; lean_object* v_opts_29_; lean_object* v_currNamespace_30_; lean_object* v_openDecls_31_; lean_object* v_levelNames_32_; lean_object* v_varDecls_33_; lean_object* v_varUIds_34_; lean_object* v_includedVars_35_; lean_object* v_omittedVars_36_; uint8_t v_isNoncomputable_37_; uint8_t v_isPublic_38_; uint8_t v_isMeta_39_; lean_object* v_attrs_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_48_; 
v_header_28_ = lean_ctor_get(v_s_27_, 0);
v_opts_29_ = lean_ctor_get(v_s_27_, 1);
v_currNamespace_30_ = lean_ctor_get(v_s_27_, 2);
v_openDecls_31_ = lean_ctor_get(v_s_27_, 3);
v_levelNames_32_ = lean_ctor_get(v_s_27_, 4);
v_varDecls_33_ = lean_ctor_get(v_s_27_, 5);
v_varUIds_34_ = lean_ctor_get(v_s_27_, 6);
v_includedVars_35_ = lean_ctor_get(v_s_27_, 7);
v_omittedVars_36_ = lean_ctor_get(v_s_27_, 8);
v_isNoncomputable_37_ = lean_ctor_get_uint8(v_s_27_, sizeof(void*)*10);
v_isPublic_38_ = lean_ctor_get_uint8(v_s_27_, sizeof(void*)*10 + 1);
v_isMeta_39_ = lean_ctor_get_uint8(v_s_27_, sizeof(void*)*10 + 2);
v_attrs_40_ = lean_ctor_get(v_s_27_, 9);
v_isSharedCheck_48_ = !lean_is_exclusive(v_s_27_);
if (v_isSharedCheck_48_ == 0)
{
v___x_42_ = v_s_27_;
v_isShared_43_ = v_isSharedCheck_48_;
goto v_resetjp_41_;
}
else
{
lean_inc(v_attrs_40_);
lean_inc(v_omittedVars_36_);
lean_inc(v_includedVars_35_);
lean_inc(v_varUIds_34_);
lean_inc(v_varDecls_33_);
lean_inc(v_levelNames_32_);
lean_inc(v_openDecls_31_);
lean_inc(v_currNamespace_30_);
lean_inc(v_opts_29_);
lean_inc(v_header_28_);
lean_dec(v_s_27_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_48_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v___x_44_; lean_object* v___x_46_; 
v___x_44_ = lp_KicsLean_Cleap_Bridge_NegShow_options(v_opts_29_);
if (v_isShared_43_ == 0)
{
lean_ctor_set(v___x_42_, 1, v___x_44_);
v___x_46_ = v___x_42_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_47_; 
v_reuseFailAlloc_47_ = lean_alloc_ctor(0, 10, 3);
lean_ctor_set(v_reuseFailAlloc_47_, 0, v_header_28_);
lean_ctor_set(v_reuseFailAlloc_47_, 1, v___x_44_);
lean_ctor_set(v_reuseFailAlloc_47_, 2, v_currNamespace_30_);
lean_ctor_set(v_reuseFailAlloc_47_, 3, v_openDecls_31_);
lean_ctor_set(v_reuseFailAlloc_47_, 4, v_levelNames_32_);
lean_ctor_set(v_reuseFailAlloc_47_, 5, v_varDecls_33_);
lean_ctor_set(v_reuseFailAlloc_47_, 6, v_varUIds_34_);
lean_ctor_set(v_reuseFailAlloc_47_, 7, v_includedVars_35_);
lean_ctor_set(v_reuseFailAlloc_47_, 8, v_omittedVars_36_);
lean_ctor_set(v_reuseFailAlloc_47_, 9, v_attrs_40_);
lean_ctor_set_uint8(v_reuseFailAlloc_47_, sizeof(void*)*10, v_isNoncomputable_37_);
lean_ctor_set_uint8(v_reuseFailAlloc_47_, sizeof(void*)*10 + 1, v_isPublic_38_);
lean_ctor_set_uint8(v_reuseFailAlloc_47_, sizeof(void*)*10 + 2, v_isMeta_39_);
v___x_46_ = v_reuseFailAlloc_47_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
return v___x_46_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__1(lean_object* v_e_49_, lean_object* v___x_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = lp_KicsLean_Cleap_Bridge_NegShow_ask(v_e_49_, v___x_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_);
if (lean_obj_tag(v___x_58_) == 0)
{
lean_object* v_a_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v_a_59_ = lean_ctor_get(v___x_58_, 0);
lean_inc(v_a_59_);
lean_dec_ref_known(v___x_58_, 1);
v___x_60_ = lp_KicsLean_Cleap_Bridge_NegFind_limits;
v___x_61_ = lean_unsigned_to_nat(4u);
v___x_62_ = lp_KicsLean_Cleap_Bridge_M143Sums_reply(v_a_59_, v___x_60_, v___x_61_, v___y_53_, v___y_54_, v___y_55_, v___y_56_);
if (lean_obj_tag(v___x_62_) == 0)
{
lean_object* v_a_63_; lean_object* v___x_65_; uint8_t v_isShared_66_; uint8_t v_isSharedCheck_71_; 
v_a_63_ = lean_ctor_get(v___x_62_, 0);
v_isSharedCheck_71_ = !lean_is_exclusive(v___x_62_);
if (v_isSharedCheck_71_ == 0)
{
v___x_65_ = v___x_62_;
v_isShared_66_ = v_isSharedCheck_71_;
goto v_resetjp_64_;
}
else
{
lean_inc(v_a_63_);
lean_dec(v___x_62_);
v___x_65_ = lean_box(0);
v_isShared_66_ = v_isSharedCheck_71_;
goto v_resetjp_64_;
}
v_resetjp_64_:
{
lean_object* v___x_67_; lean_object* v___x_69_; 
v___x_67_ = lp_KicsLean_Cleap_Bridge_NegFind_Reply_text(v_a_63_);
if (v_isShared_66_ == 0)
{
lean_ctor_set(v___x_65_, 0, v___x_67_);
v___x_69_ = v___x_65_;
goto v_reusejp_68_;
}
else
{
lean_object* v_reuseFailAlloc_70_; 
v_reuseFailAlloc_70_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_70_, 0, v___x_67_);
v___x_69_ = v_reuseFailAlloc_70_;
goto v_reusejp_68_;
}
v_reusejp_68_:
{
return v___x_69_;
}
}
}
else
{
lean_object* v_a_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_79_; 
v_a_72_ = lean_ctor_get(v___x_62_, 0);
v_isSharedCheck_79_ = !lean_is_exclusive(v___x_62_);
if (v_isSharedCheck_79_ == 0)
{
v___x_74_ = v___x_62_;
v_isShared_75_ = v_isSharedCheck_79_;
goto v_resetjp_73_;
}
else
{
lean_inc(v_a_72_);
lean_dec(v___x_62_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_79_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
lean_object* v___x_77_; 
if (v_isShared_75_ == 0)
{
v___x_77_ = v___x_74_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v_a_72_);
v___x_77_ = v_reuseFailAlloc_78_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
return v___x_77_;
}
}
}
}
else
{
lean_object* v_a_80_; lean_object* v___x_82_; uint8_t v_isShared_83_; uint8_t v_isSharedCheck_87_; 
v_a_80_ = lean_ctor_get(v___x_58_, 0);
v_isSharedCheck_87_ = !lean_is_exclusive(v___x_58_);
if (v_isSharedCheck_87_ == 0)
{
v___x_82_ = v___x_58_;
v_isShared_83_ = v_isSharedCheck_87_;
goto v_resetjp_81_;
}
else
{
lean_inc(v_a_80_);
lean_dec(v___x_58_);
v___x_82_ = lean_box(0);
v_isShared_83_ = v_isSharedCheck_87_;
goto v_resetjp_81_;
}
v_resetjp_81_:
{
lean_object* v___x_85_; 
if (v_isShared_83_ == 0)
{
v___x_85_ = v___x_82_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v_a_80_);
v___x_85_ = v_reuseFailAlloc_86_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
return v___x_85_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__1___boxed(lean_object* v_e_88_, lean_object* v___x_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
lean_object* v_res_97_; 
v_res_97_ = lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__1(v_e_88_, v___x_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec(v___y_93_);
lean_dec_ref(v___y_92_);
lean_dec(v___y_91_);
lean_dec_ref(v___y_90_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__2(lean_object* v___f_98_, lean_object* v___y_99_, lean_object* v___y_100_){
_start:
{
lean_object* v___x_102_; 
v___x_102_ = l_Lean_Elab_Command_liftTermElabM___redArg(v___f_98_, v___y_99_, v___y_100_);
if (lean_obj_tag(v___x_102_) == 0)
{
lean_object* v_a_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; 
v_a_103_ = lean_ctor_get(v___x_102_, 0);
lean_inc(v_a_103_);
lean_dec_ref_known(v___x_102_, 1);
v___x_104_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_104_, 0, v_a_103_);
v___x_105_ = l_Lean_MessageData_ofFormat(v___x_104_);
v___x_106_ = l_Lean_logInfo___at___00__private_Lean_Elab_DocString_Builtin_0__Lean_Doc_lean_runCommand_spec__1(v___x_105_, v___y_99_, v___y_100_);
return v___x_106_;
}
else
{
lean_object* v_a_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_114_; 
v_a_107_ = lean_ctor_get(v___x_102_, 0);
v_isSharedCheck_114_ = !lean_is_exclusive(v___x_102_);
if (v_isSharedCheck_114_ == 0)
{
v___x_109_ = v___x_102_;
v_isShared_110_ = v_isSharedCheck_114_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_a_107_);
lean_dec(v___x_102_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_114_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v___x_112_; 
if (v_isShared_110_ == 0)
{
v___x_112_ = v___x_109_;
goto v_reusejp_111_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v_a_107_);
v___x_112_ = v_reuseFailAlloc_113_;
goto v_reusejp_111_;
}
v_reusejp_111_:
{
return v___x_112_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__2___boxed(lean_object* v___f_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__2(v___f_115_, v___y_116_, v___y_117_);
lean_dec(v___y_117_);
lean_dec_ref(v___y_116_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1(lean_object* v_x_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
lean_object* v___x_125_; uint8_t v___x_126_; 
v___x_125_ = ((lean_object*)(lp_M202_M143_command_x23m143__find___00__closed__2));
lean_inc(v_x_121_);
v___x_126_ = l_Lean_Syntax_isOfKind(v_x_121_, v___x_125_);
if (v___x_126_ == 0)
{
lean_object* v___x_127_; 
lean_dec(v_x_121_);
v___x_127_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabStoreTraceAs_spec__0___redArg();
return v___x_127_;
}
else
{
lean_object* v___f_128_; lean_object* v___x_129_; lean_object* v_e_130_; lean_object* v___x_131_; lean_object* v___f_132_; lean_object* v___f_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___f_128_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___closed__0));
v___x_129_ = lean_unsigned_to_nat(1u);
v_e_130_ = l_Lean_Syntax_getArg(v_x_121_, v___x_129_);
lean_dec(v_x_121_);
v___x_131_ = lp_KicsLean_Cleap_Bridge_NegTableGen_showCmd;
v___f_132_ = lean_alloc_closure((void*)(lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__1___boxed), 9, 2);
lean_closure_set(v___f_132_, 0, v_e_130_);
lean_closure_set(v___f_132_, 1, v___x_131_);
v___f_133_ = lean_alloc_closure((void*)(lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___lam__2___boxed), 4, 1);
lean_closure_set(v___f_133_, 0, v___f_132_);
v___x_134_ = lean_alloc_closure((void*)(lp_KicsLean_Cleap_Meta_Atomic_atomically___at___00Cleap_Meta___aux__Cleap__Meta__Admissible______elabRules__Cleap__Meta__command_x23logic__witness____1_spec__1___boxed), 5, 2);
lean_closure_set(v___x_134_, 0, lean_box(0));
lean_closure_set(v___x_134_, 1, v___f_133_);
v___x_135_ = l_Lean_Elab_Command_withScope___redArg(v___f_128_, v___x_134_, v_a_122_, v_a_123_);
return v___x_135_;
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___boxed(lean_object* v_x_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_){
_start:
{
lean_object* v_res_140_; 
v_res_140_ = lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1(v_x_136_, v_a_137_, v_a_138_);
lean_dec(v_a_138_);
lean_dec_ref(v_a_137_);
return v_res_140_;
}
}
LEAN_EXPORT lean_object* lp_M202_Lean_Prod_toJson___at___00M143_src_spec__0(lean_object* v_x_141_){
_start:
{
lean_object* v_fst_142_; lean_object* v_snd_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v_fst_142_ = lean_ctor_get(v_x_141_, 0);
lean_inc(v_fst_142_);
v_snd_143_ = lean_ctor_get(v_x_141_, 1);
lean_inc(v_snd_143_);
lean_dec_ref(v_x_141_);
v___x_144_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_144_, 0, v_fst_142_);
v___x_145_ = l_Lean_JsonNumber_fromNat(v_snd_143_);
v___x_146_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_146_, 0, v___x_145_);
v___x_147_ = lean_unsigned_to_nat(2u);
v___x_148_ = lean_mk_empty_array_with_capacity(v___x_147_);
v___x_149_ = lean_array_push(v___x_148_, v___x_144_);
v___x_150_ = lean_array_push(v___x_149_, v___x_146_);
v___x_151_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_151_, 0, v___x_150_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_src(lean_object* v_x_155_){
_start:
{
switch(lean_obj_tag(v_x_155_))
{
case 0:
{
lean_object* v_i_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v_i_156_ = lean_ctor_get(v_x_155_, 0);
v___x_157_ = ((lean_object*)(lp_M202_M143_src___closed__0));
lean_inc(v_i_156_);
v___x_158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_158_, 0, v___x_157_);
lean_ctor_set(v___x_158_, 1, v_i_156_);
v___x_159_ = lp_M202_Lean_Prod_toJson___at___00M143_src_spec__0(v___x_158_);
return v___x_159_;
}
case 1:
{
lean_object* v_i_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; 
v_i_160_ = lean_ctor_get(v_x_155_, 0);
v___x_161_ = ((lean_object*)(lp_M202_M143_src___closed__1));
lean_inc(v_i_160_);
v___x_162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_162_, 0, v___x_161_);
lean_ctor_set(v___x_162_, 1, v_i_160_);
v___x_163_ = lp_M202_Lean_Prod_toJson___at___00M143_src_spec__0(v___x_162_);
return v___x_163_;
}
default: 
{
lean_object* v_j_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; 
v_j_164_ = lean_ctor_get(v_x_155_, 0);
v___x_165_ = ((lean_object*)(lp_M202_M143_src___closed__2));
lean_inc(v_j_164_);
v___x_166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_166_, 0, v___x_165_);
lean_ctor_set(v___x_166_, 1, v_j_164_);
v___x_167_ = lp_M202_Lean_Prod_toJson___at___00M143_src_spec__0(v___x_166_);
return v___x_167_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_src___boxed(lean_object* v_x_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = lp_M202_M143_src(v_x_168_);
lean_dec_ref(v_x_168_);
return v_res_169_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_mapTR_loop___at___00M143_rule_spec__0(lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
if (lean_obj_tag(v_a_170_) == 0)
{
lean_object* v___x_172_; 
v___x_172_ = l_List_reverse___redArg(v_a_171_);
return v___x_172_;
}
else
{
lean_object* v_head_173_; lean_object* v_tail_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_192_; 
v_head_173_ = lean_ctor_get(v_a_170_, 0);
v_tail_174_ = lean_ctor_get(v_a_170_, 1);
v_isSharedCheck_192_ = !lean_is_exclusive(v_a_170_);
if (v_isSharedCheck_192_ == 0)
{
v___x_176_ = v_a_170_;
v_isShared_177_ = v_isSharedCheck_192_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_tail_174_);
lean_inc(v_head_173_);
lean_dec(v_a_170_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_192_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v_fst_178_; lean_object* v_snd_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_189_; 
v_fst_178_ = lean_ctor_get(v_head_173_, 0);
lean_inc(v_fst_178_);
v_snd_179_ = lean_ctor_get(v_head_173_, 1);
lean_inc(v_snd_179_);
lean_dec(v_head_173_);
v___x_180_ = l_Lean_JsonNumber_fromInt(v_fst_178_);
v___x_181_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_181_, 0, v___x_180_);
v___x_182_ = lp_M202_M143_src(v_snd_179_);
lean_dec(v_snd_179_);
v___x_183_ = lean_unsigned_to_nat(2u);
v___x_184_ = lean_mk_empty_array_with_capacity(v___x_183_);
v___x_185_ = lean_array_push(v___x_184_, v___x_181_);
v___x_186_ = lean_array_push(v___x_185_, v___x_182_);
v___x_187_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_187_, 0, v___x_186_);
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 1, v_a_171_);
lean_ctor_set(v___x_176_, 0, v___x_187_);
v___x_189_ = v___x_176_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v___x_187_);
lean_ctor_set(v_reuseFailAlloc_191_, 1, v_a_171_);
v___x_189_ = v_reuseFailAlloc_191_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
v_a_170_ = v_tail_174_;
v_a_171_ = v___x_189_;
goto _start;
}
}
}
}
}
static lean_object* _init_lp_M202_M143_rule___closed__2(void){
_start:
{
lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_196_ = ((lean_object*)(lp_M202_M143_rule___closed__1));
v___x_197_ = lean_unsigned_to_nat(2u);
v___x_198_ = lean_mk_empty_array_with_capacity(v___x_197_);
v___x_199_ = lean_array_push(v___x_198_, v___x_196_);
return v___x_199_;
}
}
static lean_object* _init_lp_M202_M143_rule___closed__5(void){
_start:
{
lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_203_ = ((lean_object*)(lp_M202_M143_rule___closed__4));
v___x_204_ = lean_unsigned_to_nat(3u);
v___x_205_ = lean_mk_empty_array_with_capacity(v___x_204_);
v___x_206_ = lean_array_push(v___x_205_, v___x_203_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_rule(lean_object* v_x_207_){
_start:
{
if (lean_obj_tag(v_x_207_) == 0)
{
lean_object* v_parts_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_221_; 
v_parts_208_ = lean_ctor_get(v_x_207_, 0);
v_isSharedCheck_221_ = !lean_is_exclusive(v_x_207_);
if (v_isSharedCheck_221_ == 0)
{
v___x_210_ = v_x_207_;
v_isShared_211_ = v_isSharedCheck_221_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_parts_208_);
lean_dec(v_x_207_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_221_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_216_; 
v___x_212_ = lean_box(0);
v___x_213_ = lp_M202_List_mapTR_loop___at___00M143_rule_spec__0(v_parts_208_, v___x_212_);
v___x_214_ = lean_array_mk(v___x_213_);
if (v_isShared_211_ == 0)
{
lean_ctor_set_tag(v___x_210_, 4);
lean_ctor_set(v___x_210_, 0, v___x_214_);
v___x_216_ = v___x_210_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v___x_214_);
v___x_216_ = v_reuseFailAlloc_220_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_217_ = lean_obj_once(&lp_M202_M143_rule___closed__2, &lp_M202_M143_rule___closed__2_once, _init_lp_M202_M143_rule___closed__2);
v___x_218_ = lean_array_push(v___x_217_, v___x_216_);
v___x_219_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_219_, 0, v___x_218_);
return v___x_219_;
}
}
}
else
{
lean_object* v_d_222_; lean_object* v_of_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v_d_222_ = lean_ctor_get(v_x_207_, 0);
lean_inc(v_d_222_);
v_of_223_ = lean_ctor_get(v_x_207_, 1);
lean_inc_ref(v_of_223_);
lean_dec_ref_known(v_x_207_, 2);
v___x_224_ = l_Lean_JsonNumber_fromNat(v_d_222_);
v___x_225_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
v___x_226_ = lp_M202_M143_src(v_of_223_);
lean_dec_ref(v_of_223_);
v___x_227_ = lean_obj_once(&lp_M202_M143_rule___closed__5, &lp_M202_M143_rule___closed__5_once, _init_lp_M202_M143_rule___closed__5);
v___x_228_ = lean_array_push(v___x_227_, v___x_225_);
v___x_229_ = lean_array_push(v___x_228_, v___x_226_);
v___x_230_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_230_, 0, v___x_229_);
return v___x_230_;
}
}
}
LEAN_EXPORT lean_object* lp_M202_Lean_List_toJson___at___00M143_derivation_spec__0(lean_object* v_a_231_){
_start:
{
lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_232_ = lean_array_mk(v_a_231_);
v___x_233_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0(v___x_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_mapTR_loop___at___00M143_derivation_spec__1(lean_object* v_a_234_, lean_object* v_a_235_){
_start:
{
if (lean_obj_tag(v_a_234_) == 0)
{
lean_object* v___x_236_; 
v___x_236_ = l_List_reverse___redArg(v_a_235_);
return v___x_236_;
}
else
{
lean_object* v_head_237_; lean_object* v_says_238_; lean_object* v_tail_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_260_; 
v_head_237_ = lean_ctor_get(v_a_234_, 0);
lean_inc(v_head_237_);
v_says_238_ = lean_ctor_get(v_head_237_, 1);
lean_inc_ref(v_says_238_);
v_tail_239_ = lean_ctor_get(v_a_234_, 1);
v_isSharedCheck_260_ = !lean_is_exclusive(v_a_234_);
if (v_isSharedCheck_260_ == 0)
{
lean_object* v_unused_261_; 
v_unused_261_ = lean_ctor_get(v_a_234_, 0);
lean_dec(v_unused_261_);
v___x_241_ = v_a_234_;
v_isShared_242_ = v_isSharedCheck_260_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_tail_239_);
lean_dec(v_a_234_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_260_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v_how_243_; lean_object* v_fst_244_; lean_object* v_snd_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_257_; 
v_how_243_ = lean_ctor_get(v_head_237_, 0);
lean_inc_ref(v_how_243_);
lean_dec(v_head_237_);
v_fst_244_ = lean_ctor_get(v_says_238_, 0);
lean_inc(v_fst_244_);
v_snd_245_ = lean_ctor_get(v_says_238_, 1);
lean_inc(v_snd_245_);
lean_dec_ref(v_says_238_);
v___x_246_ = lp_M202_M143_rule(v_how_243_);
v___x_247_ = lp_M202_Lean_List_toJson___at___00M143_derivation_spec__0(v_fst_244_);
v___x_248_ = l_Lean_JsonNumber_fromInt(v_snd_245_);
v___x_249_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_249_, 0, v___x_248_);
v___x_250_ = lean_unsigned_to_nat(3u);
v___x_251_ = lean_mk_empty_array_with_capacity(v___x_250_);
v___x_252_ = lean_array_push(v___x_251_, v___x_246_);
v___x_253_ = lean_array_push(v___x_252_, v___x_247_);
v___x_254_ = lean_array_push(v___x_253_, v___x_249_);
v___x_255_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_255_, 0, v___x_254_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 1, v_a_235_);
lean_ctor_set(v___x_241_, 0, v___x_255_);
v___x_257_ = v___x_241_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_255_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_a_235_);
v___x_257_ = v_reuseFailAlloc_259_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
v_a_234_ = v_tail_239_;
v_a_235_ = v___x_257_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_derivation(lean_object* v_D_264_){
_start:
{
lean_object* v_lines_265_; lean_object* v_last_266_; lean_object* v___x_268_; uint8_t v_isShared_269_; uint8_t v_isSharedCheck_284_; 
v_lines_265_ = lean_ctor_get(v_D_264_, 0);
v_last_266_ = lean_ctor_get(v_D_264_, 1);
v_isSharedCheck_284_ = !lean_is_exclusive(v_D_264_);
if (v_isSharedCheck_284_ == 0)
{
v___x_268_ = v_D_264_;
v_isShared_269_ = v_isSharedCheck_284_;
goto v_resetjp_267_;
}
else
{
lean_inc(v_last_266_);
lean_inc(v_lines_265_);
lean_dec(v_D_264_);
v___x_268_ = lean_box(0);
v_isShared_269_ = v_isSharedCheck_284_;
goto v_resetjp_267_;
}
v_resetjp_267_:
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_276_; 
v___x_270_ = ((lean_object*)(lp_M202_M143_derivation___closed__0));
v___x_271_ = lean_box(0);
v___x_272_ = lp_M202_List_mapTR_loop___at___00M143_derivation_spec__1(v_lines_265_, v___x_271_);
v___x_273_ = lean_array_mk(v___x_272_);
v___x_274_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_274_, 0, v___x_273_);
if (v_isShared_269_ == 0)
{
lean_ctor_set(v___x_268_, 1, v___x_274_);
lean_ctor_set(v___x_268_, 0, v___x_270_);
v___x_276_ = v___x_268_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_270_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v___x_274_);
v___x_276_ = v_reuseFailAlloc_283_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_277_ = ((lean_object*)(lp_M202_M143_derivation___closed__1));
v___x_278_ = lp_M202_M143_src(v_last_266_);
lean_dec_ref(v_last_266_);
v___x_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_279_, 0, v___x_277_);
lean_ctor_set(v___x_279_, 1, v___x_278_);
v___x_280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_280_, 0, v___x_279_);
lean_ctor_set(v___x_280_, 1, v___x_271_);
v___x_281_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_281_, 0, v___x_276_);
lean_ctor_set(v___x_281_, 1, v___x_280_);
v___x_282_ = l_Lean_Json_mkObj(v___x_281_);
lean_dec_ref_known(v___x_281_, 2);
return v___x_282_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_row(lean_object* v_g_285_){
_start:
{
lean_object* v_guard_286_; lean_object* v_cs_287_; lean_object* v_k_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v_guard_286_ = lean_ctor_get(v_g_285_, 0);
lean_inc(v_guard_286_);
v_cs_287_ = lean_ctor_get(v_g_285_, 1);
lean_inc(v_cs_287_);
v_k_288_ = lean_ctor_get(v_g_285_, 2);
lean_inc(v_k_288_);
lean_dec_ref(v_g_285_);
v___x_289_ = l_Lean_JsonNumber_fromNat(v_guard_286_);
v___x_290_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
v___x_291_ = lp_M202_Lean_List_toJson___at___00M143_derivation_spec__0(v_cs_287_);
v___x_292_ = l_Lean_JsonNumber_fromInt(v_k_288_);
v___x_293_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_293_, 0, v___x_292_);
v___x_294_ = lean_unsigned_to_nat(3u);
v___x_295_ = lean_mk_empty_array_with_capacity(v___x_294_);
v___x_296_ = lean_array_push(v___x_295_, v___x_290_);
v___x_297_ = lean_array_push(v___x_296_, v___x_291_);
v___x_298_ = lean_array_push(v___x_297_, v___x_293_);
v___x_299_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
return v___x_299_;
}
}
LEAN_EXPORT lean_object* lp_M202_Lean_List_toJson___at___00M143_direct_spec__1(lean_object* v_a_300_){
_start:
{
lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_301_ = lean_array_mk(v_a_300_);
v___x_302_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v___x_301_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_mapTR_loop___at___00M143_direct_spec__2(lean_object* v_a_303_, lean_object* v_a_304_){
_start:
{
if (lean_obj_tag(v_a_303_) == 0)
{
lean_object* v___x_305_; 
v___x_305_ = l_List_reverse___redArg(v_a_304_);
return v___x_305_;
}
else
{
lean_object* v_head_306_; lean_object* v_tail_307_; lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_316_; 
v_head_306_ = lean_ctor_get(v_a_303_, 0);
v_tail_307_ = lean_ctor_get(v_a_303_, 1);
v_isSharedCheck_316_ = !lean_is_exclusive(v_a_303_);
if (v_isSharedCheck_316_ == 0)
{
v___x_309_ = v_a_303_;
v_isShared_310_ = v_isSharedCheck_316_;
goto v_resetjp_308_;
}
else
{
lean_inc(v_tail_307_);
lean_inc(v_head_306_);
lean_dec(v_a_303_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_316_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
lean_object* v___x_311_; lean_object* v___x_313_; 
v___x_311_ = lp_M202_M143_row(v_head_306_);
if (v_isShared_310_ == 0)
{
lean_ctor_set(v___x_309_, 1, v_a_304_);
lean_ctor_set(v___x_309_, 0, v___x_311_);
v___x_313_ = v___x_309_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v___x_311_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_a_304_);
v___x_313_ = v_reuseFailAlloc_315_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
v_a_303_ = v_tail_307_;
v_a_304_ = v___x_313_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_Lean_List_toJson___at___00M143_direct_spec__0(lean_object* v_a_317_){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_318_ = lean_array_mk(v_a_317_);
v___x_319_ = l_Lean_Array_toJson___at___00Lean_Server_Test_Runner_Client_instToJsonHyp_toJson_spec__1(v___x_318_);
return v___x_319_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_direct(lean_object* v_d_339_){
_start:
{
if (lean_obj_tag(v_d_339_) == 0)
{
lean_object* v_names_340_; lean_object* v_us_341_; lean_object* v_m_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; 
v_names_340_ = lean_ctor_get(v_d_339_, 0);
lean_inc(v_names_340_);
v_us_341_ = lean_ctor_get(v_d_339_, 1);
lean_inc(v_us_341_);
v_m_342_ = lean_ctor_get(v_d_339_, 2);
lean_inc(v_m_342_);
lean_dec_ref_known(v_d_339_, 3);
v___x_343_ = ((lean_object*)(lp_M202_M143_direct___closed__3));
v___x_344_ = ((lean_object*)(lp_M202_M143_direct___closed__4));
v___x_345_ = lp_M202_Lean_List_toJson___at___00M143_direct_spec__0(v_names_340_);
v___x_346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_346_, 0, v___x_344_);
lean_ctor_set(v___x_346_, 1, v___x_345_);
v___x_347_ = ((lean_object*)(lp_M202_M143_direct___closed__5));
v___x_348_ = lp_M202_Lean_List_toJson___at___00M143_direct_spec__1(v_us_341_);
v___x_349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_349_, 0, v___x_347_);
lean_ctor_set(v___x_349_, 1, v___x_348_);
v___x_350_ = ((lean_object*)(lp_M202_M143_direct___closed__6));
v___x_351_ = l_Lean_JsonNumber_fromNat(v_m_342_);
v___x_352_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_352_, 0, v___x_351_);
v___x_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_353_, 0, v___x_350_);
lean_ctor_set(v___x_353_, 1, v___x_352_);
v___x_354_ = lean_box(0);
v___x_355_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_355_, 0, v___x_353_);
lean_ctor_set(v___x_355_, 1, v___x_354_);
v___x_356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_356_, 0, v___x_349_);
lean_ctor_set(v___x_356_, 1, v___x_355_);
v___x_357_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_357_, 0, v___x_346_);
lean_ctor_set(v___x_357_, 1, v___x_356_);
v___x_358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_358_, 0, v___x_343_);
lean_ctor_set(v___x_358_, 1, v___x_357_);
v___x_359_ = l_Lean_Json_mkObj(v___x_358_);
lean_dec_ref_known(v___x_358_, 2);
return v___x_359_;
}
else
{
lean_object* v_names_360_; lean_object* v_gs_361_; lean_object* v_m_362_; lean_object* v_D_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; 
v_names_360_ = lean_ctor_get(v_d_339_, 0);
lean_inc(v_names_360_);
v_gs_361_ = lean_ctor_get(v_d_339_, 1);
lean_inc(v_gs_361_);
v_m_362_ = lean_ctor_get(v_d_339_, 2);
lean_inc(v_m_362_);
v_D_363_ = lean_ctor_get(v_d_339_, 3);
lean_inc_ref(v_D_363_);
lean_dec_ref_known(v_d_339_, 4);
v___x_364_ = ((lean_object*)(lp_M202_M143_direct___closed__9));
v___x_365_ = ((lean_object*)(lp_M202_M143_direct___closed__4));
v___x_366_ = lp_M202_Lean_List_toJson___at___00M143_direct_spec__0(v_names_360_);
v___x_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_367_, 0, v___x_365_);
lean_ctor_set(v___x_367_, 1, v___x_366_);
v___x_368_ = ((lean_object*)(lp_M202_M143_direct___closed__10));
v___x_369_ = lean_box(0);
v___x_370_ = lp_M202_List_mapTR_loop___at___00M143_direct_spec__2(v_gs_361_, v___x_369_);
v___x_371_ = lean_array_mk(v___x_370_);
v___x_372_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_372_, 0, v___x_371_);
v___x_373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_373_, 0, v___x_368_);
lean_ctor_set(v___x_373_, 1, v___x_372_);
v___x_374_ = ((lean_object*)(lp_M202_M143_direct___closed__11));
v___x_375_ = l_Lean_Option_toJson___at___00Lean_Json_toStructured_x3f___at___00Lean_Server_FileWorker_sendServerRequest___at___00Lean_Server_FileWorker_runRefreshTasks_spec__0_spec__1_spec__3(v_m_362_);
v___x_376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_376_, 0, v___x_374_);
lean_ctor_set(v___x_376_, 1, v___x_375_);
v___x_377_ = ((lean_object*)(lp_M202_M143_direct___closed__12));
v___x_378_ = lp_M202_M143_derivation(v_D_363_);
v___x_379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_379_, 0, v___x_377_);
lean_ctor_set(v___x_379_, 1, v___x_378_);
v___x_380_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_380_, 0, v___x_379_);
lean_ctor_set(v___x_380_, 1, v___x_369_);
v___x_381_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_381_, 0, v___x_376_);
lean_ctor_set(v___x_381_, 1, v___x_380_);
v___x_382_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_382_, 0, v___x_373_);
lean_ctor_set(v___x_382_, 1, v___x_381_);
v___x_383_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_383_, 0, v___x_367_);
lean_ctor_set(v___x_383_, 1, v___x_382_);
v___x_384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_384_, 0, v___x_364_);
lean_ctor_set(v___x_384_, 1, v___x_383_);
v___x_385_ = l_Lean_Json_mkObj(v___x_384_);
lean_dec_ref_known(v___x_384_, 2);
return v___x_385_;
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_recorded(lean_object* v_x_423_){
_start:
{
if (lean_obj_tag(v_x_423_) == 0)
{
lean_object* v_r_424_; lean_object* v_status_425_; 
v_r_424_ = lean_ctor_get(v_x_423_, 0);
v_status_425_ = lean_ctor_get(v_r_424_, 3);
switch(lean_obj_tag(v_status_425_))
{
case 0:
{
lean_object* v___x_426_; 
v___x_426_ = ((lean_object*)(lp_M202_M143_recorded___closed__1));
return v___x_426_;
}
case 1:
{
lean_object* v___x_427_; 
v___x_427_ = ((lean_object*)(lp_M202_M143_recorded___closed__3));
return v___x_427_;
}
case 2:
{
lean_object* v___x_428_; 
v___x_428_ = ((lean_object*)(lp_M202_M143_recorded___closed__5));
return v___x_428_;
}
case 3:
{
lean_object* v___x_429_; 
v___x_429_ = ((lean_object*)(lp_M202_M143_recorded___closed__7));
return v___x_429_;
}
case 4:
{
lean_object* v___x_430_; 
v___x_430_ = ((lean_object*)(lp_M202_M143_recorded___closed__10));
return v___x_430_;
}
case 5:
{
lean_object* v___x_431_; 
v___x_431_ = ((lean_object*)(lp_M202_M143_recorded___closed__12));
return v___x_431_;
}
case 6:
{
lean_object* v___x_432_; 
v___x_432_ = ((lean_object*)(lp_M202_M143_recorded___closed__14));
return v___x_432_;
}
default: 
{
lean_object* v___x_433_; 
v___x_433_ = ((lean_object*)(lp_M202_M143_recorded___closed__16));
return v___x_433_;
}
}
}
else
{
lean_object* v_r_434_; lean_object* v_status_435_; 
v_r_434_ = lean_ctor_get(v_x_423_, 1);
v_status_435_ = lean_ctor_get(v_r_434_, 3);
switch(lean_obj_tag(v_status_435_))
{
case 0:
{
lean_object* v___x_436_; 
v___x_436_ = ((lean_object*)(lp_M202_M143_recorded___closed__18));
return v___x_436_;
}
case 1:
{
lean_object* v___x_437_; 
v___x_437_ = ((lean_object*)(lp_M202_M143_recorded___closed__1));
return v___x_437_;
}
case 2:
{
lean_object* v___x_438_; 
v___x_438_ = ((lean_object*)(lp_M202_M143_recorded___closed__10));
return v___x_438_;
}
case 3:
{
lean_object* v___x_439_; 
v___x_439_ = ((lean_object*)(lp_M202_M143_recorded___closed__12));
return v___x_439_;
}
case 4:
{
lean_object* v___x_440_; 
v___x_440_ = ((lean_object*)(lp_M202_M143_recorded___closed__14));
return v___x_440_;
}
default: 
{
lean_object* v___x_441_; 
v___x_441_ = ((lean_object*)(lp_M202_M143_recorded___closed__16));
return v___x_441_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_recorded___boxed(lean_object* v_x_442_){
_start:
{
lean_object* v_res_443_; 
v_res_443_ = lp_M202_M143_recorded(v_x_442_);
lean_dec_ref(v_x_442_);
return v_res_443_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_table(lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
lean_object* v___x_450_; 
lean_inc_ref(v_a_444_);
v___x_450_ = lp_KicsLean_Cleap_Bridge_NegShow_Asked_settle_x3f(v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
if (lean_obj_tag(v___x_450_) == 0)
{
lean_object* v_a_451_; lean_object* v___x_452_; 
v_a_451_ = lean_ctor_get(v___x_450_, 0);
lean_inc(v_a_451_);
lean_dec_ref_known(v___x_450_, 1);
v___x_452_ = lp_KicsLean_Cleap_Bridge_NegShow_Asked_record(v_a_444_, v_a_451_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
return v___x_452_;
}
else
{
lean_object* v_a_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_463_; 
v_a_453_ = lean_ctor_get(v___x_450_, 0);
v_isSharedCheck_463_ = !lean_is_exclusive(v___x_450_);
if (v_isSharedCheck_463_ == 0)
{
v___x_455_ = v___x_450_;
v_isShared_456_ = v_isSharedCheck_463_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_a_453_);
lean_dec(v___x_450_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_463_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
uint8_t v___x_457_; 
v___x_457_ = l_Lean_Exception_isInterrupt(v_a_453_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; lean_object* v___x_459_; 
lean_del_object(v___x_455_);
lean_dec(v_a_453_);
v___x_458_ = lean_box(0);
v___x_459_ = lp_KicsLean_Cleap_Bridge_NegShow_Asked_record(v_a_444_, v___x_458_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
return v___x_459_;
}
else
{
lean_object* v___x_461_; 
lean_dec_ref(v_a_444_);
if (v_isShared_456_ == 0)
{
v___x_461_ = v___x_455_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_a_453_);
v___x_461_ = v_reuseFailAlloc_462_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
return v___x_461_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_table___boxed(lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_){
_start:
{
lean_object* v_res_470_; 
v_res_470_ = lp_M202_M143_table(v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_);
lean_dec(v_a_468_);
lean_dec_ref(v_a_467_);
lean_dec(v_a_466_);
lean_dec_ref(v_a_465_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg(lean_object* v_val_483_, lean_object* v_as_x27_484_, lean_object* v_b_485_){
_start:
{
if (lean_obj_tag(v_as_x27_484_) == 0)
{
lean_object* v___x_487_; 
lean_dec_ref(v_val_483_);
v___x_487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_487_, 0, v_b_485_);
return v___x_487_;
}
else
{
lean_object* v_head_488_; lean_object* v_tail_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___y_493_; lean_object* v___x_499_; uint8_t v___x_500_; 
lean_dec_ref(v_b_485_);
v_head_488_ = lean_ctor_get(v_as_x27_484_, 0);
v_tail_489_ = lean_ctor_get(v_as_x27_484_, 1);
v___x_490_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__0));
v___x_491_ = lean_unsigned_to_nat(1u);
v___x_499_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__5));
v___x_500_ = lean_string_dec_eq(v_head_488_, v___x_499_);
if (v___x_500_ == 0)
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_501_ = lean_unsigned_to_nat(0u);
v___x_502_ = lean_box(0);
v___x_503_ = l_String_splitOnAux(v_val_483_, v_head_488_, v___x_501_, v___x_501_, v___x_501_, v___x_502_);
v___y_493_ = v___x_503_;
goto v___jp_492_;
}
else
{
lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_504_ = lean_box(0);
lean_inc_ref(v_val_483_);
v___x_505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_505_, 0, v_val_483_);
lean_ctor_set(v___x_505_, 1, v___x_504_);
v___y_493_ = v___x_505_;
goto v___jp_492_;
}
v___jp_492_:
{
lean_object* v___x_494_; uint8_t v___x_495_; 
v___x_494_ = l_List_lengthTR___redArg(v___y_493_);
lean_dec(v___y_493_);
v___x_495_ = lean_nat_dec_lt(v___x_491_, v___x_494_);
lean_dec(v___x_494_);
if (v___x_495_ == 0)
{
v_as_x27_484_ = v_tail_489_;
v_b_485_ = v___x_490_;
goto _start;
}
else
{
lean_object* v___x_497_; lean_object* v___x_498_; 
lean_dec_ref(v_val_483_);
v___x_497_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__4));
v___x_498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
return v___x_498_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___boxed(lean_object* v_val_506_, lean_object* v_as_x27_507_, lean_object* v_b_508_, lean_object* v___y_509_){
_start:
{
lean_object* v_res_510_; 
v_res_510_ = lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg(v_val_506_, v_as_x27_507_, v_b_508_);
lean_dec(v_as_x27_507_);
return v_res_510_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_orLimit___redArg(lean_object* v_x_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_){
_start:
{
lean_object* v___x_531_; 
lean_inc(v_a_529_);
lean_inc_ref(v_a_528_);
lean_inc(v_a_527_);
lean_inc_ref(v_a_526_);
v___x_531_ = lean_apply_5(v_x_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, lean_box(0));
if (lean_obj_tag(v___x_531_) == 0)
{
lean_object* v_a_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_540_; 
v_a_532_ = lean_ctor_get(v___x_531_, 0);
v_isSharedCheck_540_ = !lean_is_exclusive(v___x_531_);
if (v_isSharedCheck_540_ == 0)
{
v___x_534_ = v___x_531_;
v_isShared_535_ = v_isSharedCheck_540_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_a_532_);
lean_dec(v___x_531_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_540_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_536_; lean_object* v___x_538_; 
v___x_536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_536_, 0, v_a_532_);
if (v_isShared_535_ == 0)
{
lean_ctor_set(v___x_534_, 0, v___x_536_);
v___x_538_ = v___x_534_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v___x_536_);
v___x_538_ = v_reuseFailAlloc_539_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
return v___x_538_;
}
}
}
else
{
lean_object* v_a_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_577_; 
v_a_541_ = lean_ctor_get(v___x_531_, 0);
v_isSharedCheck_577_ = !lean_is_exclusive(v___x_531_);
if (v_isSharedCheck_577_ == 0)
{
v___x_543_ = v___x_531_;
v_isShared_544_ = v_isSharedCheck_577_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_a_541_);
lean_dec(v___x_531_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_577_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
uint8_t v___x_545_; 
v___x_545_ = l_Lean_Exception_isInterrupt(v_a_541_);
if (v___x_545_ == 0)
{
uint8_t v___x_546_; 
lean_inc(v_a_541_);
v___x_546_ = l_Lean_Exception_isMaxHeartbeat(v_a_541_);
if (v___x_546_ == 0)
{
uint8_t v___x_547_; 
lean_inc(v_a_541_);
v___x_547_ = l_Lean_Exception_isMaxRecDepth(v_a_541_);
if (v___x_547_ == 0)
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v_a_553_; lean_object* v___x_555_; uint8_t v_isShared_556_; uint8_t v_isSharedCheck_565_; 
lean_del_object(v___x_543_);
lean_inc(v_a_541_);
v___x_548_ = l_Lean_Exception_toMessageData(v_a_541_);
v___x_549_ = l_Lean_MessageData_toString(v___x_548_);
v___x_550_ = ((lean_object*)(lp_M202_M143_orLimit___redArg___closed__3));
v___x_551_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg___closed__0));
v___x_552_ = lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg(v___x_549_, v___x_550_, v___x_551_);
v_a_553_ = lean_ctor_get(v___x_552_, 0);
v_isSharedCheck_565_ = !lean_is_exclusive(v___x_552_);
if (v_isSharedCheck_565_ == 0)
{
v___x_555_ = v___x_552_;
v_isShared_556_ = v_isSharedCheck_565_;
goto v_resetjp_554_;
}
else
{
lean_inc(v_a_553_);
lean_dec(v___x_552_);
v___x_555_ = lean_box(0);
v_isShared_556_ = v_isSharedCheck_565_;
goto v_resetjp_554_;
}
v_resetjp_554_:
{
lean_object* v_fst_557_; 
v_fst_557_ = lean_ctor_get(v_a_553_, 0);
lean_inc(v_fst_557_);
lean_dec(v_a_553_);
if (lean_obj_tag(v_fst_557_) == 0)
{
lean_object* v___x_559_; 
if (v_isShared_556_ == 0)
{
lean_ctor_set_tag(v___x_555_, 1);
lean_ctor_set(v___x_555_, 0, v_a_541_);
v___x_559_ = v___x_555_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v_a_541_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
else
{
lean_object* v_val_561_; lean_object* v___x_563_; 
lean_dec(v_a_541_);
v_val_561_ = lean_ctor_get(v_fst_557_, 0);
lean_inc(v_val_561_);
lean_dec_ref_known(v_fst_557_, 1);
if (v_isShared_556_ == 0)
{
lean_ctor_set(v___x_555_, 0, v_val_561_);
v___x_563_ = v___x_555_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_564_; 
v_reuseFailAlloc_564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_564_, 0, v_val_561_);
v___x_563_ = v_reuseFailAlloc_564_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
return v___x_563_;
}
}
}
}
else
{
lean_object* v___x_566_; lean_object* v___x_568_; 
lean_dec(v_a_541_);
v___x_566_ = ((lean_object*)(lp_M202_M143_orLimit___redArg___closed__5));
if (v_isShared_544_ == 0)
{
lean_ctor_set_tag(v___x_543_, 0);
lean_ctor_set(v___x_543_, 0, v___x_566_);
v___x_568_ = v___x_543_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v___x_566_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
}
else
{
lean_object* v___x_570_; lean_object* v___x_572_; 
lean_dec(v_a_541_);
v___x_570_ = ((lean_object*)(lp_M202_M143_orLimit___redArg___closed__7));
if (v_isShared_544_ == 0)
{
lean_ctor_set_tag(v___x_543_, 0);
lean_ctor_set(v___x_543_, 0, v___x_570_);
v___x_572_ = v___x_543_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v___x_570_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
return v___x_572_;
}
}
}
else
{
lean_object* v___x_575_; 
if (v_isShared_544_ == 0)
{
v___x_575_ = v___x_543_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v_a_541_);
v___x_575_ = v_reuseFailAlloc_576_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
return v___x_575_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_orLimit___redArg___boxed(lean_object* v_x_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_){
_start:
{
lean_object* v_res_584_; 
v_res_584_ = lp_M202_M143_orLimit___redArg(v_x_578_, v_a_579_, v_a_580_, v_a_581_, v_a_582_);
lean_dec(v_a_582_);
lean_dec_ref(v_a_581_);
lean_dec(v_a_580_);
lean_dec_ref(v_a_579_);
return v_res_584_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_orLimit(lean_object* v_00_u03b1_585_, lean_object* v_x_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_){
_start:
{
lean_object* v___x_592_; 
v___x_592_ = lp_M202_M143_orLimit___redArg(v_x_586_, v_a_587_, v_a_588_, v_a_589_, v_a_590_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_orLimit___boxed(lean_object* v_00_u03b1_593_, lean_object* v_x_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_){
_start:
{
lean_object* v_res_600_; 
v_res_600_ = lp_M202_M143_orLimit(v_00_u03b1_593_, v_x_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
lean_dec(v_a_598_);
lean_dec_ref(v_a_597_);
lean_dec(v_a_596_);
lean_dec_ref(v_a_595_);
return v_res_600_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0(lean_object* v_00_u03b1_601_, lean_object* v_val_602_, lean_object* v_as_603_, lean_object* v_as_x27_604_, lean_object* v_b_605_, lean_object* v_a_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_){
_start:
{
lean_object* v___x_612_; 
v___x_612_ = lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___redArg(v_val_602_, v_as_x27_604_, v_b_605_);
return v___x_612_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0___boxed(lean_object* v_00_u03b1_613_, lean_object* v_val_614_, lean_object* v_as_615_, lean_object* v_as_x27_616_, lean_object* v_b_617_, lean_object* v_a_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_){
_start:
{
lean_object* v_res_624_; 
v_res_624_ = lp_M202_List_forIn_x27_loop___at___00M143_orLimit_spec__0(v_00_u03b1_613_, v_val_614_, v_as_615_, v_as_x27_616_, v_b_617_, v_a_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
lean_dec(v___y_622_);
lean_dec_ref(v___y_621_);
lean_dec(v___y_620_);
lean_dec_ref(v___y_619_);
lean_dec(v_as_x27_616_);
lean_dec(v_as_615_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_line(lean_object* v_tag_626_, lean_object* v_fields_627_){
_start:
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_629_ = ((lean_object*)(lp_M202_M143_line___closed__0));
v___x_630_ = lean_string_append(v_tag_626_, v___x_629_);
v___x_631_ = l_Lean_Json_mkObj(v_fields_627_);
v___x_632_ = l_Lean_Json_compress(v___x_631_);
v___x_633_ = lean_string_append(v___x_630_, v___x_632_);
lean_dec_ref(v___x_632_);
v___x_634_ = l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(v___x_633_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_line___boxed(lean_object* v_tag_635_, lean_object* v_fields_636_, lean_object* v_a_637_){
_start:
{
lean_object* v_res_638_; 
v_res_638_ = lp_M202_M143_line(v_tag_635_, v_fields_636_);
lean_dec(v_fields_636_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_asCommand(lean_object* v_x_639_, lean_object* v_a_640_, lean_object* v_a_641_){
_start:
{
lean_object* v___f_643_; lean_object* v___x_644_; lean_object* v___x_645_; 
v___f_643_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__command_x23m143__find____1___closed__0));
v___x_644_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_liftTermElabM___boxed), 5, 2);
lean_closure_set(v___x_644_, 0, lean_box(0));
lean_closure_set(v___x_644_, 1, v_x_639_);
v___x_645_ = l_Lean_Elab_Command_withScope___redArg(v___f_643_, v___x_644_, v_a_640_, v_a_641_);
return v___x_645_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_asCommand___boxed(lean_object* v_x_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = lp_M202_M143_asCommand(v_x_646_, v_a_647_, v_a_648_);
lean_dec(v_a_648_);
lean_dec_ref(v_a_647_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_fresh___redArg(lean_object* v_part_651_, lean_object* v_x_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_){
_start:
{
lean_object* v___x_658_; lean_object* v_toCold_659_; lean_object* v_currRecDepth_660_; lean_object* v_ref_661_; uint16_t v_optionFlags_662_; uint8_t v_suppressElabErrors_663_; uint8_t v_isRecordingDeps_664_; lean_object* v_fileName_665_; lean_object* v_fileMap_666_; lean_object* v_options_667_; lean_object* v_maxRecDepth_668_; lean_object* v_currNamespace_669_; lean_object* v_openDecls_670_; lean_object* v_maxHeartbeats_671_; lean_object* v_quotContext_672_; lean_object* v_currMacroScope_673_; lean_object* v_cancelTk_x3f_674_; lean_object* v_inheritedTraceOptions_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_658_ = lean_io_get_num_heartbeats();
v_toCold_659_ = lean_ctor_get(v_a_655_, 0);
v_currRecDepth_660_ = lean_ctor_get(v_a_655_, 1);
v_ref_661_ = lean_ctor_get(v_a_655_, 2);
v_optionFlags_662_ = lean_ctor_get_uint16(v_a_655_, sizeof(void*)*3);
v_suppressElabErrors_663_ = lean_ctor_get_uint8(v_a_655_, sizeof(void*)*3 + 2);
v_isRecordingDeps_664_ = lean_ctor_get_uint8(v_a_655_, sizeof(void*)*3 + 3);
v_fileName_665_ = lean_ctor_get(v_toCold_659_, 0);
v_fileMap_666_ = lean_ctor_get(v_toCold_659_, 1);
v_options_667_ = lean_ctor_get(v_toCold_659_, 2);
v_maxRecDepth_668_ = lean_ctor_get(v_toCold_659_, 3);
v_currNamespace_669_ = lean_ctor_get(v_toCold_659_, 4);
v_openDecls_670_ = lean_ctor_get(v_toCold_659_, 5);
v_maxHeartbeats_671_ = lean_ctor_get(v_toCold_659_, 7);
v_quotContext_672_ = lean_ctor_get(v_toCold_659_, 8);
v_currMacroScope_673_ = lean_ctor_get(v_toCold_659_, 9);
v_cancelTk_x3f_674_ = lean_ctor_get(v_toCold_659_, 10);
v_inheritedTraceOptions_675_ = lean_ctor_get(v_toCold_659_, 11);
lean_inc_ref(v_inheritedTraceOptions_675_);
lean_inc(v_cancelTk_x3f_674_);
lean_inc(v_currMacroScope_673_);
lean_inc(v_quotContext_672_);
lean_inc(v_maxHeartbeats_671_);
lean_inc(v_openDecls_670_);
lean_inc(v_currNamespace_669_);
lean_inc(v_maxRecDepth_668_);
lean_inc_ref(v_options_667_);
lean_inc_ref(v_fileMap_666_);
lean_inc_ref(v_fileName_665_);
v___x_676_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_676_, 0, v_fileName_665_);
lean_ctor_set(v___x_676_, 1, v_fileMap_666_);
lean_ctor_set(v___x_676_, 2, v_options_667_);
lean_ctor_set(v___x_676_, 3, v_maxRecDepth_668_);
lean_ctor_set(v___x_676_, 4, v_currNamespace_669_);
lean_ctor_set(v___x_676_, 5, v_openDecls_670_);
lean_ctor_set(v___x_676_, 6, v___x_658_);
lean_ctor_set(v___x_676_, 7, v_maxHeartbeats_671_);
lean_ctor_set(v___x_676_, 8, v_quotContext_672_);
lean_ctor_set(v___x_676_, 9, v_currMacroScope_673_);
lean_ctor_set(v___x_676_, 10, v_cancelTk_x3f_674_);
lean_ctor_set(v___x_676_, 11, v_inheritedTraceOptions_675_);
lean_inc(v_ref_661_);
lean_inc(v_currRecDepth_660_);
v___x_677_ = lean_alloc_ctor(0, 3, 4);
lean_ctor_set(v___x_677_, 0, v___x_676_);
lean_ctor_set(v___x_677_, 1, v_currRecDepth_660_);
lean_ctor_set(v___x_677_, 2, v_ref_661_);
lean_ctor_set_uint16(v___x_677_, sizeof(void*)*3, v_optionFlags_662_);
lean_ctor_set_uint8(v___x_677_, sizeof(void*)*3 + 2, v_suppressElabErrors_663_);
lean_ctor_set_uint8(v___x_677_, sizeof(void*)*3 + 3, v_isRecordingDeps_664_);
v___x_678_ = lp_KicsLean_Cleap_Bridge_NegFind_withShare___redArg(v_part_651_, v_x_652_, v_a_653_, v_a_654_, v___x_677_, v_a_656_);
lean_dec_ref_known(v___x_677_, 3);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_fresh___redArg___boxed(lean_object* v_part_679_, lean_object* v_x_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_){
_start:
{
lean_object* v_res_686_; 
v_res_686_ = lp_M202_M143_fresh___redArg(v_part_679_, v_x_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
lean_dec(v_a_684_);
lean_dec_ref(v_a_683_);
lean_dec(v_a_682_);
lean_dec_ref(v_a_681_);
lean_dec(v_part_679_);
return v_res_686_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_fresh(lean_object* v_00_u03b1_687_, lean_object* v_part_688_, lean_object* v_x_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_){
_start:
{
lean_object* v___x_695_; 
v___x_695_ = lp_M202_M143_fresh___redArg(v_part_688_, v_x_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_fresh___boxed(lean_object* v_00_u03b1_696_, lean_object* v_part_697_, lean_object* v_x_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_){
_start:
{
lean_object* v_res_704_; 
v_res_704_ = lp_M202_M143_fresh(v_00_u03b1_696_, v_part_697_, v_x_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_);
lean_dec(v_a_702_);
lean_dec_ref(v_a_701_);
lean_dec(v_a_700_);
lean_dec_ref(v_a_699_);
lean_dec(v_part_697_);
return v_res_704_;
}
}
static lean_object* _init_lp_M202_M143_system___closed__9(void){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_722_ = ((lean_object*)(lp_M202_M143_system___closed__8));
v___x_723_ = l_Lean_stringToMessageData(v___x_722_);
return v___x_723_;
}
}
static lean_object* _init_lp_M202_M143_system___closed__11(void){
_start:
{
lean_object* v___x_725_; lean_object* v___x_726_; 
v___x_725_ = ((lean_object*)(lp_M202_M143_system___closed__10));
v___x_726_ = l_Lean_stringToMessageData(v___x_725_);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_system(lean_object* v_t_727_, lean_object* v_k_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
lean_object* v_body_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; 
v_body_734_ = lean_ctor_get(v_t_727_, 1);
lean_inc_ref(v_body_734_);
lean_dec_ref(v_t_727_);
v___x_735_ = ((lean_object*)(lp_M202_M143_system___closed__4));
v___x_736_ = lean_unsigned_to_nat(1u);
v___x_737_ = lean_mk_empty_array_with_capacity(v___x_736_);
v___x_738_ = lean_array_push(v___x_737_, v_body_734_);
v___x_739_ = l_Lean_Meta_mkAppM(v___x_735_, v___x_738_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
if (lean_obj_tag(v___x_739_) == 0)
{
lean_object* v_a_740_; lean_object* v_nums_741_; lean_object* v_value_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v_a_740_ = lean_ctor_get(v___x_739_, 0);
lean_inc(v_a_740_);
lean_dec_ref_known(v___x_739_, 1);
v_nums_741_ = lean_ctor_get(v_k_728_, 0);
lean_inc_ref(v_nums_741_);
v_value_742_ = lean_ctor_get(v_k_728_, 1);
lean_inc_ref_n(v_value_742_, 2);
lean_dec_ref(v_k_728_);
v___x_743_ = ((lean_object*)(lp_M202_M143_system___closed__7));
v___x_744_ = lean_unsigned_to_nat(3u);
v___x_745_ = lean_mk_empty_array_with_capacity(v___x_744_);
v___x_746_ = lean_array_push(v___x_745_, v_nums_741_);
v___x_747_ = lean_array_push(v___x_746_, v_a_740_);
v___x_748_ = lean_array_push(v___x_747_, v_value_742_);
v___x_749_ = l_Lean_Meta_mkAppM(v___x_743_, v___x_748_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
if (lean_obj_tag(v___x_749_) == 0)
{
lean_object* v_a_750_; lean_object* v___x_751_; 
v_a_750_ = lean_ctor_get(v___x_749_, 0);
lean_inc(v_a_750_);
lean_dec_ref_known(v___x_749_, 1);
v___x_751_ = lp_KicsLean_Cleap_Bridge_NegFind_read_x3f___at___00Cleap_Bridge_NegFind_direct_spec__1(v_a_750_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
if (lean_obj_tag(v___x_751_) == 0)
{
lean_object* v_a_752_; 
v_a_752_ = lean_ctor_get(v___x_751_, 0);
lean_inc(v_a_752_);
lean_dec_ref_known(v___x_751_, 1);
if (lean_obj_tag(v_a_752_) == 0)
{
lean_object* v___x_753_; lean_object* v___x_754_; 
lean_dec_ref(v_value_742_);
v___x_753_ = lean_obj_once(&lp_M202_M143_system___closed__9, &lp_M202_M143_system___closed__9_once, _init_lp_M202_M143_system___closed__9);
v___x_754_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_importedRelevantConstants_spec__0_spec__0_spec__1_spec__10_spec__12_spec__14___redArg(v___x_753_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
return v___x_754_;
}
else
{
lean_object* v_val_755_; lean_object* v_fst_756_; lean_object* v_snd_757_; lean_object* v___x_759_; uint8_t v_isShared_760_; uint8_t v_isSharedCheck_785_; 
v_val_755_ = lean_ctor_get(v_a_752_, 0);
lean_inc(v_val_755_);
lean_dec_ref_known(v_a_752_, 1);
v_fst_756_ = lean_ctor_get(v_val_755_, 0);
v_snd_757_ = lean_ctor_get(v_val_755_, 1);
v_isSharedCheck_785_ = !lean_is_exclusive(v_val_755_);
if (v_isSharedCheck_785_ == 0)
{
v___x_759_ = v_val_755_;
v_isShared_760_ = v_isSharedCheck_785_;
goto v_resetjp_758_;
}
else
{
lean_inc(v_snd_757_);
lean_inc(v_fst_756_);
lean_dec(v_val_755_);
v___x_759_ = lean_box(0);
v_isShared_760_ = v_isSharedCheck_785_;
goto v_resetjp_758_;
}
v_resetjp_758_:
{
lean_object* v___x_761_; 
v___x_761_ = lp_KicsLean_Cleap_Bridge_NegFind_read_x3f___at___00Cleap_Bridge_NegFind_direct_spec__2(v_value_742_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
if (lean_obj_tag(v___x_761_) == 0)
{
lean_object* v_a_762_; lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_776_; 
v_a_762_ = lean_ctor_get(v___x_761_, 0);
v_isSharedCheck_776_ = !lean_is_exclusive(v___x_761_);
if (v_isSharedCheck_776_ == 0)
{
v___x_764_ = v___x_761_;
v_isShared_765_ = v_isSharedCheck_776_;
goto v_resetjp_763_;
}
else
{
lean_inc(v_a_762_);
lean_dec(v___x_761_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_776_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
if (lean_obj_tag(v_a_762_) == 0)
{
lean_object* v___x_766_; lean_object* v___x_767_; 
lean_del_object(v___x_764_);
lean_del_object(v___x_759_);
lean_dec(v_snd_757_);
lean_dec(v_fst_756_);
v___x_766_ = lean_obj_once(&lp_M202_M143_system___closed__11, &lp_M202_M143_system___closed__11_once, _init_lp_M202_M143_system___closed__11);
v___x_767_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_importedRelevantConstants_spec__0_spec__0_spec__1_spec__10_spec__12_spec__14___redArg(v___x_766_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
return v___x_767_;
}
else
{
lean_object* v_val_768_; lean_object* v___x_770_; 
v_val_768_ = lean_ctor_get(v_a_762_, 0);
lean_inc(v_val_768_);
lean_dec_ref_known(v_a_762_, 1);
if (v_isShared_760_ == 0)
{
lean_ctor_set(v___x_759_, 1, v_val_768_);
lean_ctor_set(v___x_759_, 0, v_snd_757_);
v___x_770_ = v___x_759_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v_snd_757_);
lean_ctor_set(v_reuseFailAlloc_775_, 1, v_val_768_);
v___x_770_ = v_reuseFailAlloc_775_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
lean_object* v___x_771_; lean_object* v___x_773_; 
v___x_771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_771_, 0, v_fst_756_);
lean_ctor_set(v___x_771_, 1, v___x_770_);
if (v_isShared_765_ == 0)
{
lean_ctor_set(v___x_764_, 0, v___x_771_);
v___x_773_ = v___x_764_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v___x_771_);
v___x_773_ = v_reuseFailAlloc_774_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
return v___x_773_;
}
}
}
}
}
else
{
lean_object* v_a_777_; lean_object* v___x_779_; uint8_t v_isShared_780_; uint8_t v_isSharedCheck_784_; 
lean_del_object(v___x_759_);
lean_dec(v_snd_757_);
lean_dec(v_fst_756_);
v_a_777_ = lean_ctor_get(v___x_761_, 0);
v_isSharedCheck_784_ = !lean_is_exclusive(v___x_761_);
if (v_isSharedCheck_784_ == 0)
{
v___x_779_ = v___x_761_;
v_isShared_780_ = v_isSharedCheck_784_;
goto v_resetjp_778_;
}
else
{
lean_inc(v_a_777_);
lean_dec(v___x_761_);
v___x_779_ = lean_box(0);
v_isShared_780_ = v_isSharedCheck_784_;
goto v_resetjp_778_;
}
v_resetjp_778_:
{
lean_object* v___x_782_; 
if (v_isShared_780_ == 0)
{
v___x_782_ = v___x_779_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v_a_777_);
v___x_782_ = v_reuseFailAlloc_783_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
return v___x_782_;
}
}
}
}
}
}
else
{
lean_object* v_a_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_793_; 
lean_dec_ref(v_value_742_);
v_a_786_ = lean_ctor_get(v___x_751_, 0);
v_isSharedCheck_793_ = !lean_is_exclusive(v___x_751_);
if (v_isSharedCheck_793_ == 0)
{
v___x_788_ = v___x_751_;
v_isShared_789_ = v_isSharedCheck_793_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_a_786_);
lean_dec(v___x_751_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_793_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
lean_object* v___x_791_; 
if (v_isShared_789_ == 0)
{
v___x_791_ = v___x_788_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v_a_786_);
v___x_791_ = v_reuseFailAlloc_792_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
return v___x_791_;
}
}
}
}
else
{
lean_object* v_a_794_; lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_801_; 
lean_dec_ref(v_value_742_);
v_a_794_ = lean_ctor_get(v___x_749_, 0);
v_isSharedCheck_801_ = !lean_is_exclusive(v___x_749_);
if (v_isSharedCheck_801_ == 0)
{
v___x_796_ = v___x_749_;
v_isShared_797_ = v_isSharedCheck_801_;
goto v_resetjp_795_;
}
else
{
lean_inc(v_a_794_);
lean_dec(v___x_749_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_801_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v___x_799_; 
if (v_isShared_797_ == 0)
{
v___x_799_ = v___x_796_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v_a_794_);
v___x_799_ = v_reuseFailAlloc_800_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
return v___x_799_;
}
}
}
}
else
{
lean_object* v_a_802_; lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_809_; 
lean_dec_ref(v_k_728_);
v_a_802_ = lean_ctor_get(v___x_739_, 0);
v_isSharedCheck_809_ = !lean_is_exclusive(v___x_739_);
if (v_isSharedCheck_809_ == 0)
{
v___x_804_ = v___x_739_;
v_isShared_805_ = v_isSharedCheck_809_;
goto v_resetjp_803_;
}
else
{
lean_inc(v_a_802_);
lean_dec(v___x_739_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_809_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v___x_807_; 
if (v_isShared_805_ == 0)
{
v___x_807_ = v___x_804_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v_a_802_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_system___boxed(lean_object* v_t_810_, lean_object* v_k_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_){
_start:
{
lean_object* v_res_817_; 
v_res_817_ = lp_M202_M143_system(v_t_810_, v_k_811_, v_a_812_, v_a_813_, v_a_814_, v_a_815_);
lean_dec(v_a_815_);
lean_dec_ref(v_a_814_);
lean_dec(v_a_813_);
lean_dec_ref(v_a_812_);
return v_res_817_;
}
}
LEAN_EXPORT lean_object* lp_M202_Lean_Prod_toJson___at___00M143_replied_spec__0(lean_object* v_x_818_){
_start:
{
lean_object* v_fst_819_; lean_object* v_snd_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; 
v_fst_819_ = lean_ctor_get(v_x_818_, 0);
v_snd_820_ = lean_ctor_get(v_x_818_, 1);
lean_inc(v_fst_819_);
v___x_821_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_821_, 0, v_fst_819_);
lean_inc(v_snd_820_);
v___x_822_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_822_, 0, v_snd_820_);
v___x_823_ = lean_unsigned_to_nat(2u);
v___x_824_ = lean_mk_empty_array_with_capacity(v___x_823_);
v___x_825_ = lean_array_push(v___x_824_, v___x_821_);
v___x_826_ = lean_array_push(v___x_825_, v___x_822_);
v___x_827_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_827_, 0, v___x_826_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* lp_M202_Lean_Prod_toJson___at___00M143_replied_spec__0___boxed(lean_object* v_x_828_){
_start:
{
lean_object* v_res_829_; 
v_res_829_ = lp_M202_Lean_Prod_toJson___at___00M143_replied_spec__0(v_x_828_);
lean_dec_ref(v_x_828_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_replied(lean_object* v_x_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_){
_start:
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_860_ = lean_unsigned_to_nat(1u);
v___x_861_ = lean_alloc_closure((void*)(lp_M202_M143_fresh___boxed), 8, 3);
lean_closure_set(v___x_861_, 0, lean_box(0));
lean_closure_set(v___x_861_, 1, v___x_860_);
lean_closure_set(v___x_861_, 2, v_x_854_);
v___x_862_ = lp_M202_M143_orLimit___redArg(v___x_861_, v_a_855_, v_a_856_, v_a_857_, v_a_858_);
if (lean_obj_tag(v___x_862_) == 0)
{
lean_object* v_a_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_953_; 
v_a_863_ = lean_ctor_get(v___x_862_, 0);
v_isSharedCheck_953_ = !lean_is_exclusive(v___x_862_);
if (v_isSharedCheck_953_ == 0)
{
v___x_865_ = v___x_862_;
v_isShared_866_ = v_isSharedCheck_953_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_a_863_);
lean_dec(v___x_862_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_953_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
if (lean_obj_tag(v_a_863_) == 0)
{
lean_object* v_a_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_879_; 
v_a_867_ = lean_ctor_get(v_a_863_, 0);
lean_inc(v_a_867_);
lean_dec_ref_known(v_a_863_, 1);
v___x_868_ = ((lean_object*)(lp_M202_M143_replied___closed__1));
v___x_869_ = ((lean_object*)(lp_M202_M143_replied___closed__3));
v___x_870_ = ((lean_object*)(lp_M202_M143_replied___closed__4));
v___x_871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_871_, 0, v___x_870_);
lean_ctor_set(v___x_871_, 1, v_a_867_);
v___x_872_ = lp_M202_Lean_Prod_toJson___at___00M143_replied_spec__0(v___x_871_);
lean_dec_ref_known(v___x_871_, 2);
v___x_873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_873_, 0, v___x_868_);
lean_ctor_set(v___x_873_, 1, v___x_872_);
v___x_874_ = ((lean_object*)(lp_M202_M143_replied___closed__8));
v___x_875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_875_, 0, v___x_873_);
lean_ctor_set(v___x_875_, 1, v___x_874_);
v___x_876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_876_, 0, v___x_869_);
lean_ctor_set(v___x_876_, 1, v___x_875_);
v___x_877_ = l_Lean_Json_mkObj(v___x_876_);
lean_dec_ref_known(v___x_876_, 2);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 0, v___x_877_);
v___x_879_ = v___x_865_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v___x_877_);
v___x_879_ = v_reuseFailAlloc_880_;
goto v_reusejp_878_;
}
v_reusejp_878_:
{
return v___x_879_;
}
}
else
{
lean_object* v_a_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_952_; 
v_a_881_ = lean_ctor_get(v_a_863_, 0);
v_isSharedCheck_952_ = !lean_is_exclusive(v_a_863_);
if (v_isSharedCheck_952_ == 0)
{
v___x_883_ = v_a_863_;
v_isShared_884_ = v_isSharedCheck_952_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_a_881_);
lean_dec(v_a_863_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_952_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
switch(lean_obj_tag(v_a_881_))
{
case 0:
{
lean_object* v_d_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_905_; 
lean_del_object(v___x_883_);
v_d_885_ = lean_ctor_get(v_a_881_, 0);
v_isSharedCheck_905_ = !lean_is_exclusive(v_a_881_);
if (v_isSharedCheck_905_ == 0)
{
v___x_887_ = v_a_881_;
v_isShared_888_ = v_isSharedCheck_905_;
goto v_resetjp_886_;
}
else
{
lean_inc(v_d_885_);
lean_dec(v_a_881_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_905_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_895_; 
v___x_889_ = ((lean_object*)(lp_M202_M143_replied___closed__9));
lean_inc_ref(v_d_885_);
v___x_890_ = lp_M202_M143_direct(v_d_885_);
v___x_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_891_, 0, v___x_889_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v___x_892_ = ((lean_object*)(lp_M202_M143_replied___closed__5));
v___x_893_ = lp_KicsLean_Cleap_Bridge_NegFind_Direct_text(v_d_885_);
if (v_isShared_888_ == 0)
{
lean_ctor_set_tag(v___x_887_, 3);
lean_ctor_set(v___x_887_, 0, v___x_893_);
v___x_895_ = v___x_887_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v___x_893_);
v___x_895_ = v_reuseFailAlloc_904_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_902_; 
v___x_896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_896_, 0, v___x_892_);
lean_ctor_set(v___x_896_, 1, v___x_895_);
v___x_897_ = lean_box(0);
v___x_898_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_898_, 0, v___x_896_);
lean_ctor_set(v___x_898_, 1, v___x_897_);
v___x_899_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_899_, 0, v___x_891_);
lean_ctor_set(v___x_899_, 1, v___x_898_);
v___x_900_ = l_Lean_Json_mkObj(v___x_899_);
lean_dec_ref_known(v___x_899_, 2);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 0, v___x_900_);
v___x_902_ = v___x_865_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_900_);
v___x_902_ = v_reuseFailAlloc_903_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
return v___x_902_;
}
}
}
}
case 1:
{
lean_object* v_c_906_; lean_object* v___x_908_; uint8_t v_isShared_909_; uint8_t v_isSharedCheck_924_; 
lean_del_object(v___x_883_);
v_c_906_ = lean_ctor_get(v_a_881_, 0);
v_isSharedCheck_924_ = !lean_is_exclusive(v_a_881_);
if (v_isSharedCheck_924_ == 0)
{
v___x_908_ = v_a_881_;
v_isShared_909_ = v_isSharedCheck_924_;
goto v_resetjp_907_;
}
else
{
lean_inc(v_c_906_);
lean_dec(v_a_881_);
v___x_908_ = lean_box(0);
v_isShared_909_ = v_isSharedCheck_924_;
goto v_resetjp_907_;
}
v_resetjp_907_:
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_914_; 
v___x_910_ = ((lean_object*)(lp_M202_M143_replied___closed__12));
v___x_911_ = ((lean_object*)(lp_M202_M143_replied___closed__5));
v___x_912_ = lp_KicsLean_Cleap_Bridge_NegFind_Choice_text(v_c_906_);
if (v_isShared_909_ == 0)
{
lean_ctor_set_tag(v___x_908_, 3);
lean_ctor_set(v___x_908_, 0, v___x_912_);
v___x_914_ = v___x_908_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_923_; 
v_reuseFailAlloc_923_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_923_, 0, v___x_912_);
v___x_914_ = v_reuseFailAlloc_923_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_921_; 
v___x_915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_911_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
v___x_916_ = lean_box(0);
v___x_917_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_917_, 0, v___x_915_);
lean_ctor_set(v___x_917_, 1, v___x_916_);
v___x_918_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_918_, 0, v___x_910_);
lean_ctor_set(v___x_918_, 1, v___x_917_);
v___x_919_ = l_Lean_Json_mkObj(v___x_918_);
lean_dec_ref_known(v___x_918_, 2);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 0, v___x_919_);
v___x_921_ = v___x_865_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v___x_919_);
v___x_921_ = v_reuseFailAlloc_922_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
return v___x_921_;
}
}
}
}
default: 
{
lean_object* v_why_925_; lean_object* v_record_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_933_; 
v_why_925_ = lean_ctor_get(v_a_881_, 0);
v_record_926_ = lean_ctor_get(v_a_881_, 2);
v___x_927_ = ((lean_object*)(lp_M202_M143_replied___closed__0));
v___x_928_ = lean_unsigned_to_nat(0u);
lean_inc(v_why_925_);
v___x_929_ = lp_KicsLean_Cleap_Bridge_NegFind_instReprWhy_repr(v_why_925_, v___x_928_);
v___x_930_ = lean_unsigned_to_nat(120u);
v___x_931_ = l_Std_Format_pretty(v___x_929_, v___x_930_, v___x_928_, v___x_928_);
if (v_isShared_884_ == 0)
{
lean_ctor_set_tag(v___x_883_, 3);
lean_ctor_set(v___x_883_, 0, v___x_931_);
v___x_933_ = v___x_883_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_951_; 
v_reuseFailAlloc_951_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_951_, 0, v___x_931_);
v___x_933_ = v_reuseFailAlloc_951_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_949_; 
v___x_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_934_, 0, v___x_927_);
lean_ctor_set(v___x_934_, 1, v___x_933_);
v___x_935_ = ((lean_object*)(lp_M202_M143_replied___closed__1));
v___x_936_ = lp_M202_M143_recorded(v_record_926_);
v___x_937_ = lp_M202_Lean_Prod_toJson___at___00M143_replied_spec__0(v___x_936_);
lean_dec_ref(v___x_936_);
v___x_938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_938_, 0, v___x_935_);
lean_ctor_set(v___x_938_, 1, v___x_937_);
v___x_939_ = ((lean_object*)(lp_M202_M143_replied___closed__5));
v___x_940_ = lp_KicsLean_Cleap_Bridge_NegFind_Reply_text(v_a_881_);
v___x_941_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_941_, 0, v___x_940_);
v___x_942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_942_, 0, v___x_939_);
lean_ctor_set(v___x_942_, 1, v___x_941_);
v___x_943_ = lean_box(0);
v___x_944_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_944_, 0, v___x_942_);
lean_ctor_set(v___x_944_, 1, v___x_943_);
v___x_945_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_945_, 0, v___x_938_);
lean_ctor_set(v___x_945_, 1, v___x_944_);
v___x_946_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_946_, 0, v___x_934_);
lean_ctor_set(v___x_946_, 1, v___x_945_);
v___x_947_ = l_Lean_Json_mkObj(v___x_946_);
lean_dec_ref_known(v___x_946_, 2);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 0, v___x_947_);
v___x_949_ = v___x_865_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v___x_947_);
v___x_949_ = v_reuseFailAlloc_950_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
return v___x_949_;
}
}
}
}
}
}
}
}
else
{
lean_object* v_a_954_; lean_object* v___x_956_; uint8_t v_isShared_957_; uint8_t v_isSharedCheck_961_; 
v_a_954_ = lean_ctor_get(v___x_862_, 0);
v_isSharedCheck_961_ = !lean_is_exclusive(v___x_862_);
if (v_isSharedCheck_961_ == 0)
{
v___x_956_ = v___x_862_;
v_isShared_957_ = v_isSharedCheck_961_;
goto v_resetjp_955_;
}
else
{
lean_inc(v_a_954_);
lean_dec(v___x_862_);
v___x_956_ = lean_box(0);
v_isShared_957_ = v_isSharedCheck_961_;
goto v_resetjp_955_;
}
v_resetjp_955_:
{
lean_object* v___x_959_; 
if (v_isShared_957_ == 0)
{
v___x_959_ = v___x_956_;
goto v_reusejp_958_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v_a_954_);
v___x_959_ = v_reuseFailAlloc_960_;
goto v_reusejp_958_;
}
v_reusejp_958_:
{
return v___x_959_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_replied___boxed(lean_object* v_x_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = lp_M202_M143_replied(v_x_962_, v_a_963_, v_a_964_, v_a_965_, v_a_966_);
lean_dec(v_a_966_);
lean_dec_ref(v_a_965_);
lean_dec(v_a_964_);
lean_dec_ref(v_a_963_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0(lean_object* v_e_999_, lean_object* v___x_1000_, lean_object* v_key_1001_, lean_object* v___x_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_){
_start:
{
lean_object* v___x_1010_; 
v___x_1010_ = lp_KicsLean_Cleap_Bridge_NegShow_ask(v_e_999_, v___x_1000_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_);
if (lean_obj_tag(v___x_1010_) == 0)
{
lean_object* v_a_1011_; lean_object* v_slow_1013_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; 
v_a_1011_ = lean_ctor_get(v___x_1010_, 0);
lean_inc_n(v_a_1011_, 2);
lean_dec_ref_known(v___x_1010_, 1);
v___x_1080_ = lean_alloc_closure((void*)(lp_M202_M143_table___boxed), 6, 1);
lean_closure_set(v___x_1080_, 0, v_a_1011_);
v___x_1081_ = lean_alloc_closure((void*)(lp_M202_M143_fresh___boxed), 8, 3);
lean_closure_set(v___x_1081_, 0, lean_box(0));
lean_closure_set(v___x_1081_, 1, v___x_1002_);
lean_closure_set(v___x_1081_, 2, v___x_1080_);
v___x_1082_ = lp_M202_M143_orLimit___redArg(v___x_1081_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_);
if (lean_obj_tag(v___x_1082_) == 0)
{
lean_object* v_a_1083_; 
v_a_1083_ = lean_ctor_get(v___x_1082_, 0);
lean_inc(v_a_1083_);
lean_dec_ref_known(v___x_1082_, 1);
if (lean_obj_tag(v_a_1083_) == 0)
{
lean_object* v_a_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v_a_1084_ = lean_ctor_get(v_a_1083_, 0);
lean_inc(v_a_1084_);
lean_dec_ref_known(v_a_1083_, 1);
v___x_1085_ = ((lean_object*)(lp_M202_M143_replied___closed__4));
v___x_1086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1086_, 0, v___x_1085_);
lean_ctor_set(v___x_1086_, 1, v_a_1084_);
v___x_1087_ = lp_M202_Lean_Prod_toJson___at___00M143_replied_spec__0(v___x_1086_);
lean_dec_ref_known(v___x_1086_, 2);
v_slow_1013_ = v___x_1087_;
v___y_1014_ = v___y_1005_;
v___y_1015_ = v___y_1006_;
v___y_1016_ = v___y_1007_;
v___y_1017_ = v___y_1008_;
goto v___jp_1012_;
}
else
{
lean_object* v_a_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v_a_1088_ = lean_ctor_get(v_a_1083_, 0);
lean_inc(v_a_1088_);
lean_dec_ref_known(v_a_1083_, 1);
v___x_1089_ = lp_M202_M143_recorded(v_a_1088_);
lean_dec(v_a_1088_);
v___x_1090_ = lp_M202_Lean_Prod_toJson___at___00M143_replied_spec__0(v___x_1089_);
lean_dec_ref(v___x_1089_);
v_slow_1013_ = v___x_1090_;
v___y_1014_ = v___y_1005_;
v___y_1015_ = v___y_1006_;
v___y_1016_ = v___y_1007_;
v___y_1017_ = v___y_1008_;
goto v___jp_1012_;
}
}
else
{
lean_object* v_a_1091_; lean_object* v___x_1093_; uint8_t v_isShared_1094_; uint8_t v_isSharedCheck_1098_; 
lean_dec(v_a_1011_);
v_a_1091_ = lean_ctor_get(v___x_1082_, 0);
v_isSharedCheck_1098_ = !lean_is_exclusive(v___x_1082_);
if (v_isSharedCheck_1098_ == 0)
{
v___x_1093_ = v___x_1082_;
v_isShared_1094_ = v_isSharedCheck_1098_;
goto v_resetjp_1092_;
}
else
{
lean_inc(v_a_1091_);
lean_dec(v___x_1082_);
v___x_1093_ = lean_box(0);
v_isShared_1094_ = v_isSharedCheck_1098_;
goto v_resetjp_1092_;
}
v_resetjp_1092_:
{
lean_object* v___x_1096_; 
if (v_isShared_1094_ == 0)
{
v___x_1096_ = v___x_1093_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1097_; 
v_reuseFailAlloc_1097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1097_, 0, v_a_1091_);
v___x_1096_ = v_reuseFailAlloc_1097_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
return v___x_1096_;
}
}
}
v___jp_1012_:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; 
v___x_1018_ = lp_KicsLean_Cleap_Bridge_NegFind_limits;
v___x_1019_ = lean_unsigned_to_nat(4u);
lean_inc(v_a_1011_);
v___x_1020_ = lean_alloc_closure((void*)(lp_KicsLean_Cleap_Bridge_NegFind_reply___boxed), 8, 3);
lean_closure_set(v___x_1020_, 0, v_a_1011_);
lean_closure_set(v___x_1020_, 1, v___x_1018_);
lean_closure_set(v___x_1020_, 2, v___x_1019_);
v___x_1021_ = lp_M202_M143_replied(v___x_1020_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
if (lean_obj_tag(v___x_1021_) == 0)
{
lean_object* v_a_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v_a_1022_ = lean_ctor_get(v___x_1021_, 0);
lean_inc(v_a_1022_);
lean_dec_ref_known(v___x_1021_, 1);
v___x_1023_ = lean_alloc_closure((void*)(lp_KicsLean_Cleap_Bridge_M143Sums_reply___boxed), 8, 3);
lean_closure_set(v___x_1023_, 0, v_a_1011_);
lean_closure_set(v___x_1023_, 1, v___x_1018_);
lean_closure_set(v___x_1023_, 2, v___x_1019_);
v___x_1024_ = lp_M202_M143_replied(v___x_1023_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
if (lean_obj_tag(v___x_1024_) == 0)
{
lean_object* v_a_1025_; lean_object* v_ref_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; 
v_a_1025_ = lean_ctor_get(v___x_1024_, 0);
lean_inc(v_a_1025_);
lean_dec_ref_known(v___x_1024_, 1);
v_ref_1026_ = lean_ctor_get(v___y_1016_, 2);
v___x_1027_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__0));
v___x_1028_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__1));
v___x_1029_ = l_Lean_TSyntax_getString(v_key_1001_);
v___x_1030_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1029_);
v___x_1031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1028_);
lean_ctor_set(v___x_1031_, 1, v___x_1030_);
v___x_1032_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__2));
v___x_1033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1032_);
lean_ctor_set(v___x_1033_, 1, v_slow_1013_);
v___x_1034_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__3));
v___x_1035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1034_);
lean_ctor_set(v___x_1035_, 1, v_a_1022_);
v___x_1036_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__4));
v___x_1037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1037_, 0, v___x_1036_);
lean_ctor_set(v___x_1037_, 1, v_a_1025_);
v___x_1038_ = lean_box(0);
v___x_1039_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1039_, 0, v___x_1037_);
lean_ctor_set(v___x_1039_, 1, v___x_1038_);
v___x_1040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1040_, 0, v___x_1035_);
lean_ctor_set(v___x_1040_, 1, v___x_1039_);
v___x_1041_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1041_, 0, v___x_1033_);
lean_ctor_set(v___x_1041_, 1, v___x_1040_);
v___x_1042_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1031_);
lean_ctor_set(v___x_1042_, 1, v___x_1041_);
v___x_1043_ = lp_M202_M143_line(v___x_1027_, v___x_1042_);
lean_dec_ref_known(v___x_1042_, 2);
if (lean_obj_tag(v___x_1043_) == 0)
{
lean_object* v_a_1044_; lean_object* v___x_1046_; uint8_t v_isShared_1047_; uint8_t v_isSharedCheck_1051_; 
v_a_1044_ = lean_ctor_get(v___x_1043_, 0);
v_isSharedCheck_1051_ = !lean_is_exclusive(v___x_1043_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1046_ = v___x_1043_;
v_isShared_1047_ = v_isSharedCheck_1051_;
goto v_resetjp_1045_;
}
else
{
lean_inc(v_a_1044_);
lean_dec(v___x_1043_);
v___x_1046_ = lean_box(0);
v_isShared_1047_ = v_isSharedCheck_1051_;
goto v_resetjp_1045_;
}
v_resetjp_1045_:
{
lean_object* v___x_1049_; 
if (v_isShared_1047_ == 0)
{
v___x_1049_ = v___x_1046_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v_a_1044_);
v___x_1049_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
return v___x_1049_;
}
}
}
else
{
lean_object* v_a_1052_; lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1063_; 
v_a_1052_ = lean_ctor_get(v___x_1043_, 0);
v_isSharedCheck_1063_ = !lean_is_exclusive(v___x_1043_);
if (v_isSharedCheck_1063_ == 0)
{
v___x_1054_ = v___x_1043_;
v_isShared_1055_ = v_isSharedCheck_1063_;
goto v_resetjp_1053_;
}
else
{
lean_inc(v_a_1052_);
lean_dec(v___x_1043_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1063_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1061_; 
v___x_1056_ = lean_io_error_to_string(v_a_1052_);
v___x_1057_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1057_, 0, v___x_1056_);
v___x_1058_ = l_Lean_MessageData_ofFormat(v___x_1057_);
lean_inc(v_ref_1026_);
v___x_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1059_, 0, v_ref_1026_);
lean_ctor_set(v___x_1059_, 1, v___x_1058_);
if (v_isShared_1055_ == 0)
{
lean_ctor_set(v___x_1054_, 0, v___x_1059_);
v___x_1061_ = v___x_1054_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v___x_1059_);
v___x_1061_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
return v___x_1061_;
}
}
}
}
else
{
lean_object* v_a_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1071_; 
lean_dec(v_a_1022_);
lean_dec(v_slow_1013_);
v_a_1064_ = lean_ctor_get(v___x_1024_, 0);
v_isSharedCheck_1071_ = !lean_is_exclusive(v___x_1024_);
if (v_isSharedCheck_1071_ == 0)
{
v___x_1066_ = v___x_1024_;
v_isShared_1067_ = v_isSharedCheck_1071_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_a_1064_);
lean_dec(v___x_1024_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1071_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v___x_1069_; 
if (v_isShared_1067_ == 0)
{
v___x_1069_ = v___x_1066_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v_a_1064_);
v___x_1069_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
return v___x_1069_;
}
}
}
}
else
{
lean_object* v_a_1072_; lean_object* v___x_1074_; uint8_t v_isShared_1075_; uint8_t v_isSharedCheck_1079_; 
lean_dec(v_slow_1013_);
lean_dec(v_a_1011_);
v_a_1072_ = lean_ctor_get(v___x_1021_, 0);
v_isSharedCheck_1079_ = !lean_is_exclusive(v___x_1021_);
if (v_isSharedCheck_1079_ == 0)
{
v___x_1074_ = v___x_1021_;
v_isShared_1075_ = v_isSharedCheck_1079_;
goto v_resetjp_1073_;
}
else
{
lean_inc(v_a_1072_);
lean_dec(v___x_1021_);
v___x_1074_ = lean_box(0);
v_isShared_1075_ = v_isSharedCheck_1079_;
goto v_resetjp_1073_;
}
v_resetjp_1073_:
{
lean_object* v___x_1077_; 
if (v_isShared_1075_ == 0)
{
v___x_1077_ = v___x_1074_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v_a_1072_);
v___x_1077_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
return v___x_1077_;
}
}
}
}
}
else
{
lean_object* v_a_1099_; lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1106_; 
lean_dec(v___x_1002_);
v_a_1099_ = lean_ctor_get(v___x_1010_, 0);
v_isSharedCheck_1106_ = !lean_is_exclusive(v___x_1010_);
if (v_isSharedCheck_1106_ == 0)
{
v___x_1101_ = v___x_1010_;
v_isShared_1102_ = v_isSharedCheck_1106_;
goto v_resetjp_1100_;
}
else
{
lean_inc(v_a_1099_);
lean_dec(v___x_1010_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1106_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
lean_object* v___x_1104_; 
if (v_isShared_1102_ == 0)
{
v___x_1104_ = v___x_1101_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v_a_1099_);
v___x_1104_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
return v___x_1104_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___boxed(lean_object* v_e_1107_, lean_object* v___x_1108_, lean_object* v_key_1109_, lean_object* v___x_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_){
_start:
{
lean_object* v_res_1118_; 
v_res_1118_ = lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0(v_e_1107_, v___x_1108_, v_key_1109_, v___x_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_);
lean_dec(v___y_1116_);
lean_dec_ref(v___y_1115_);
lean_dec(v___y_1114_);
lean_dec_ref(v___y_1113_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v_key_1109_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1(lean_object* v_x_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_){
_start:
{
lean_object* v___x_1123_; uint8_t v___x_1124_; 
v___x_1123_ = ((lean_object*)(lp_M202_M143_commandM143__typed_____00__closed__1));
lean_inc(v_x_1119_);
v___x_1124_ = l_Lean_Syntax_isOfKind(v_x_1119_, v___x_1123_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; 
lean_dec(v_x_1119_);
v___x_1125_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabStoreTraceAs_spec__0___redArg();
return v___x_1125_;
}
else
{
lean_object* v___x_1126_; lean_object* v_key_1127_; lean_object* v___x_1128_; lean_object* v_e_1129_; lean_object* v___x_1130_; lean_object* v___f_1131_; lean_object* v___x_1132_; 
v___x_1126_ = lean_unsigned_to_nat(1u);
v_key_1127_ = l_Lean_Syntax_getArg(v_x_1119_, v___x_1126_);
v___x_1128_ = lean_unsigned_to_nat(2u);
v_e_1129_ = l_Lean_Syntax_getArg(v_x_1119_, v___x_1128_);
lean_dec(v_x_1119_);
v___x_1130_ = lp_KicsLean_Cleap_Bridge_NegTableGen_showCmd;
v___f_1131_ = lean_alloc_closure((void*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___boxed), 11, 4);
lean_closure_set(v___f_1131_, 0, v_e_1129_);
lean_closure_set(v___f_1131_, 1, v___x_1130_);
lean_closure_set(v___f_1131_, 2, v_key_1127_);
lean_closure_set(v___f_1131_, 3, v___x_1126_);
v___x_1132_ = lp_M202_M143_asCommand(v___f_1131_, v_a_1120_, v_a_1121_);
return v___x_1132_;
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___boxed(lean_object* v_x_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_){
_start:
{
lean_object* v_res_1137_; 
v_res_1137_ = lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1(v_x_1133_, v_a_1134_, v_a_1135_);
lean_dec(v_a_1135_);
lean_dec_ref(v_a_1134_);
return v_res_1137_;
}
}
static lean_object* _init_lp_M202_M143_verdict___closed__2(void){
_start:
{
lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; 
v___x_1141_ = lean_box(0);
v___x_1142_ = ((lean_object*)(lp_M202_M143_verdict___closed__1));
v___x_1143_ = l_Lean_Expr_const___override(v___x_1142_, v___x_1141_);
return v___x_1143_;
}
}
static lean_object* _init_lp_M202_M143_verdict___closed__7(void){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1152_ = ((lean_object*)(lp_M202_M143_verdict___closed__6));
v___x_1153_ = ((lean_object*)(lp_M202_M143_verdict___closed__5));
v___x_1154_ = l_Lean_Expr_const___override(v___x_1153_, v___x_1152_);
return v___x_1154_;
}
}
static lean_object* _init_lp_M202_M143_verdict___closed__8(void){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v_nil_1157_; 
v___x_1155_ = lean_obj_once(&lp_M202_M143_verdict___closed__2, &lp_M202_M143_verdict___closed__2_once, _init_lp_M202_M143_verdict___closed__2);
v___x_1156_ = lean_obj_once(&lp_M202_M143_verdict___closed__7, &lp_M202_M143_verdict___closed__7_once, _init_lp_M202_M143_verdict___closed__7);
v_nil_1157_ = l_Lean_Expr_app___override(v___x_1156_, v___x_1155_);
return v_nil_1157_;
}
}
static lean_object* _init_lp_M202_M143_verdict___closed__14(void){
_start:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; 
v___x_1169_ = ((lean_object*)(lp_M202_M143_verdict___closed__6));
v___x_1170_ = ((lean_object*)(lp_M202_M143_verdict___closed__13));
v___x_1171_ = l_Lean_Expr_const___override(v___x_1170_, v___x_1169_);
return v___x_1171_;
}
}
static lean_object* _init_lp_M202_M143_verdict___closed__15(void){
_start:
{
lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v_cons_1174_; 
v___x_1172_ = lean_obj_once(&lp_M202_M143_verdict___closed__2, &lp_M202_M143_verdict___closed__2_once, _init_lp_M202_M143_verdict___closed__2);
v___x_1173_ = lean_obj_once(&lp_M202_M143_verdict___closed__14, &lp_M202_M143_verdict___closed__14_once, _init_lp_M202_M143_verdict___closed__14);
v_cons_1174_ = l_Lean_Expr_app___override(v___x_1173_, v___x_1172_);
return v_cons_1174_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_verdict(lean_object* v_s_1177_, lean_object* v_d_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_){
_start:
{
lean_object* v___y_1185_; lean_object* v_r_1186_; lean_object* v_target_1189_; lean_object* v_known_1190_; lean_object* v_v_1192_; lean_object* v___y_1193_; lean_object* v___y_1194_; lean_object* v___y_1195_; lean_object* v___y_1196_; lean_object* v___x_1246_; 
v_target_1189_ = lean_ctor_get(v_s_1177_, 0);
lean_inc_ref_n(v_target_1189_, 2);
v_known_1190_ = lean_ctor_get(v_s_1177_, 1);
lean_inc_ref_n(v_known_1190_, 2);
lean_dec_ref(v_s_1177_);
lean_inc_ref(v_d_1178_);
v___x_1246_ = lp_KicsLean_Cleap_Bridge_M143Sums_claim(v_target_1189_, v_known_1190_, v_d_1178_, v_a_1179_, v_a_1180_, v_a_1181_, v_a_1182_);
if (lean_obj_tag(v___x_1246_) == 0)
{
lean_object* v_a_1247_; lean_object* v___x_1248_; 
v_a_1247_ = lean_ctor_get(v___x_1246_, 0);
lean_inc(v_a_1247_);
lean_dec_ref_known(v___x_1246_, 1);
v___x_1248_ = lp_KicsLean_Cleap_Bridge_NegFind_confirms_x3f___redArg(v_a_1247_, v_a_1181_, v_a_1182_);
lean_dec(v_a_1247_);
if (lean_obj_tag(v___x_1248_) == 0)
{
lean_object* v_a_1249_; 
v_a_1249_ = lean_ctor_get(v___x_1248_, 0);
lean_inc(v_a_1249_);
lean_dec_ref_known(v___x_1248_, 1);
if (lean_obj_tag(v_a_1249_) == 0)
{
lean_object* v___x_1250_; 
v___x_1250_ = ((lean_object*)(lp_M202_M143_verdict___closed__16));
v_v_1192_ = v___x_1250_;
v___y_1193_ = v_a_1179_;
v___y_1194_ = v_a_1180_;
v___y_1195_ = v_a_1181_;
v___y_1196_ = v_a_1182_;
goto v___jp_1191_;
}
else
{
lean_object* v_val_1251_; 
v_val_1251_ = lean_ctor_get(v_a_1249_, 0);
lean_inc(v_val_1251_);
lean_dec_ref_known(v_a_1249_, 1);
if (lean_obj_tag(v_val_1251_) == 6)
{
lean_object* v___x_1252_; 
v___x_1252_ = ((lean_object*)(lp_M202_M143_verdict___closed__17));
v_v_1192_ = v___x_1252_;
v___y_1193_ = v_a_1179_;
v___y_1194_ = v_a_1180_;
v___y_1195_ = v_a_1181_;
v___y_1196_ = v_a_1182_;
goto v___jp_1191_;
}
else
{
lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___x_1253_ = lean_unsigned_to_nat(0u);
v___x_1254_ = lp_KicsLean_Cleap_Bridge_NegFind_instReprWhy_repr(v_val_1251_, v___x_1253_);
v___x_1255_ = lean_unsigned_to_nat(120u);
v___x_1256_ = l_Std_Format_pretty(v___x_1254_, v___x_1255_, v___x_1253_, v___x_1253_);
v_v_1192_ = v___x_1256_;
v___y_1193_ = v_a_1179_;
v___y_1194_ = v_a_1180_;
v___y_1195_ = v_a_1181_;
v___y_1196_ = v_a_1182_;
goto v___jp_1191_;
}
}
}
else
{
lean_object* v_a_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1264_; 
lean_dec_ref(v_known_1190_);
lean_dec_ref(v_target_1189_);
lean_dec_ref(v_d_1178_);
v_a_1257_ = lean_ctor_get(v___x_1248_, 0);
v_isSharedCheck_1264_ = !lean_is_exclusive(v___x_1248_);
if (v_isSharedCheck_1264_ == 0)
{
v___x_1259_ = v___x_1248_;
v_isShared_1260_ = v_isSharedCheck_1264_;
goto v_resetjp_1258_;
}
else
{
lean_inc(v_a_1257_);
lean_dec(v___x_1248_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1264_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v___x_1262_; 
if (v_isShared_1260_ == 0)
{
v___x_1262_ = v___x_1259_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v_a_1257_);
v___x_1262_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
return v___x_1262_;
}
}
}
}
else
{
lean_object* v_a_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1272_; 
lean_dec_ref(v_known_1190_);
lean_dec_ref(v_target_1189_);
lean_dec_ref(v_d_1178_);
v_a_1265_ = lean_ctor_get(v___x_1246_, 0);
v_isSharedCheck_1272_ = !lean_is_exclusive(v___x_1246_);
if (v_isSharedCheck_1272_ == 0)
{
v___x_1267_ = v___x_1246_;
v_isShared_1268_ = v_isSharedCheck_1272_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_a_1265_);
lean_dec(v___x_1246_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1272_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
lean_object* v___x_1270_; 
if (v_isShared_1268_ == 0)
{
v___x_1270_ = v___x_1267_;
goto v_reusejp_1269_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v_a_1265_);
v___x_1270_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1269_;
}
v_reusejp_1269_:
{
return v___x_1270_;
}
}
}
v___jp_1184_:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1187_, 0, v___y_1185_);
lean_ctor_set(v___x_1187_, 1, v_r_1186_);
v___x_1188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1187_);
return v___x_1188_;
}
v___jp_1191_:
{
if (lean_obj_tag(v_d_1178_) == 0)
{
lean_object* v_us_1197_; lean_object* v_body_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
v_us_1197_ = lean_ctor_get(v_d_1178_, 1);
lean_inc(v_us_1197_);
lean_dec_ref_known(v_d_1178_, 3);
v_body_1198_ = lean_ctor_get(v_target_1189_, 1);
lean_inc_ref(v_body_1198_);
lean_dec_ref(v_target_1189_);
v___x_1199_ = ((lean_object*)(lp_M202_M143_system___closed__4));
v___x_1200_ = lean_unsigned_to_nat(1u);
v___x_1201_ = lean_mk_empty_array_with_capacity(v___x_1200_);
v___x_1202_ = lean_array_push(v___x_1201_, v_body_1198_);
v___x_1203_ = l_Lean_Meta_mkAppM(v___x_1199_, v___x_1202_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_);
if (lean_obj_tag(v___x_1203_) == 0)
{
lean_object* v_a_1204_; lean_object* v_nums_1205_; lean_object* v_nil_1206_; lean_object* v___x_1207_; lean_object* v_cons_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v_a_1204_ = lean_ctor_get(v___x_1203_, 0);
lean_inc(v_a_1204_);
lean_dec_ref_known(v___x_1203_, 1);
v_nums_1205_ = lean_ctor_get(v_known_1190_, 0);
lean_inc_ref(v_nums_1205_);
lean_dec_ref(v_known_1190_);
v_nil_1206_ = lean_obj_once(&lp_M202_M143_verdict___closed__8, &lp_M202_M143_verdict___closed__8_once, _init_lp_M202_M143_verdict___closed__8);
v___x_1207_ = ((lean_object*)(lp_M202_M143_verdict___closed__11));
v_cons_1208_ = lean_obj_once(&lp_M202_M143_verdict___closed__15, &lp_M202_M143_verdict___closed__15_once, _init_lp_M202_M143_verdict___closed__15);
v___x_1209_ = lp_KicsLean___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Cleap_Meta_PairGen_Predicted_originOf_spec__0(v_nil_1206_, v_cons_1208_, v_us_1197_);
v___x_1210_ = lean_unsigned_to_nat(3u);
v___x_1211_ = lean_mk_empty_array_with_capacity(v___x_1210_);
v___x_1212_ = lean_array_push(v___x_1211_, v___x_1209_);
v___x_1213_ = lean_array_push(v___x_1212_, v_nums_1205_);
v___x_1214_ = lean_array_push(v___x_1213_, v_a_1204_);
v___x_1215_ = l_Lean_Meta_mkAppM(v___x_1207_, v___x_1214_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_);
if (lean_obj_tag(v___x_1215_) == 0)
{
lean_object* v_a_1216_; lean_object* v___x_1217_; 
v_a_1216_ = lean_ctor_get(v___x_1215_, 0);
lean_inc(v_a_1216_);
lean_dec_ref_known(v___x_1215_, 1);
v___x_1217_ = lp_KicsLean_Cleap_Bridge_NegFind_read_x3f___at___00Cleap_Bridge_NegFind_direct_spec__2(v_a_1216_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_);
if (lean_obj_tag(v___x_1217_) == 0)
{
lean_object* v_a_1218_; 
v_a_1218_ = lean_ctor_get(v___x_1217_, 0);
lean_inc(v_a_1218_);
lean_dec_ref_known(v___x_1217_, 1);
if (lean_obj_tag(v_a_1218_) == 0)
{
lean_object* v___x_1219_; 
v___x_1219_ = lean_box(0);
v___y_1185_ = v_v_1192_;
v_r_1186_ = v___x_1219_;
goto v___jp_1184_;
}
else
{
lean_object* v_val_1220_; 
v_val_1220_ = lean_ctor_get(v_a_1218_, 0);
lean_inc(v_val_1220_);
lean_dec_ref_known(v_a_1218_, 1);
v___y_1185_ = v_v_1192_;
v_r_1186_ = v_val_1220_;
goto v___jp_1184_;
}
}
else
{
lean_object* v_a_1221_; lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1228_; 
lean_dec_ref(v_v_1192_);
v_a_1221_ = lean_ctor_get(v___x_1217_, 0);
v_isSharedCheck_1228_ = !lean_is_exclusive(v___x_1217_);
if (v_isSharedCheck_1228_ == 0)
{
v___x_1223_ = v___x_1217_;
v_isShared_1224_ = v_isSharedCheck_1228_;
goto v_resetjp_1222_;
}
else
{
lean_inc(v_a_1221_);
lean_dec(v___x_1217_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1228_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v___x_1226_; 
if (v_isShared_1224_ == 0)
{
v___x_1226_ = v___x_1223_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v_a_1221_);
v___x_1226_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
return v___x_1226_;
}
}
}
}
else
{
lean_object* v_a_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1236_; 
lean_dec_ref(v_v_1192_);
v_a_1229_ = lean_ctor_get(v___x_1215_, 0);
v_isSharedCheck_1236_ = !lean_is_exclusive(v___x_1215_);
if (v_isSharedCheck_1236_ == 0)
{
v___x_1231_ = v___x_1215_;
v_isShared_1232_ = v_isSharedCheck_1236_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_a_1229_);
lean_dec(v___x_1215_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1236_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v___x_1234_; 
if (v_isShared_1232_ == 0)
{
v___x_1234_ = v___x_1231_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v_a_1229_);
v___x_1234_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
return v___x_1234_;
}
}
}
}
else
{
lean_object* v_a_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1244_; 
lean_dec(v_us_1197_);
lean_dec_ref(v_v_1192_);
lean_dec_ref(v_known_1190_);
v_a_1237_ = lean_ctor_get(v___x_1203_, 0);
v_isSharedCheck_1244_ = !lean_is_exclusive(v___x_1203_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1239_ = v___x_1203_;
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_a_1237_);
lean_dec(v___x_1203_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
lean_object* v___x_1242_; 
if (v_isShared_1240_ == 0)
{
v___x_1242_ = v___x_1239_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v_a_1237_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
}
}
else
{
lean_object* v___x_1245_; 
lean_dec_ref_known(v_d_1178_, 4);
lean_dec_ref(v_known_1190_);
lean_dec_ref(v_target_1189_);
v___x_1245_ = lean_box(0);
v___y_1185_ = v_v_1192_;
v_r_1186_ = v___x_1245_;
goto v___jp_1184_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_verdict___boxed(lean_object* v_s_1273_, lean_object* v_d_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_){
_start:
{
lean_object* v_res_1280_; 
v_res_1280_ = lp_M202_M143_verdict(v_s_1273_, v_d_1274_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_);
lean_dec(v_a_1278_);
lean_dec_ref(v_a_1277_);
lean_dec(v_a_1276_);
lean_dec_ref(v_a_1275_);
return v_res_1280_;
}
}
static lean_object* _init_lp_M202_M143_changed___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; 
v___x_1281_ = lean_unsigned_to_nat(1u);
v___x_1282_ = lean_nat_to_int(v___x_1281_);
return v___x_1282_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143_changed___lam__0(lean_object* v_l_1283_){
_start:
{
lean_object* v_how_1284_; 
v_how_1284_ = lean_ctor_get(v_l_1283_, 0);
lean_inc_ref(v_how_1284_);
if (lean_obj_tag(v_how_1284_) == 0)
{
lean_object* v_parts_1285_; lean_object* v___x_1287_; uint8_t v_isShared_1288_; uint8_t v_isSharedCheck_1322_; 
v_parts_1285_ = lean_ctor_get(v_how_1284_, 0);
v_isSharedCheck_1322_ = !lean_is_exclusive(v_how_1284_);
if (v_isSharedCheck_1322_ == 0)
{
v___x_1287_ = v_how_1284_;
v_isShared_1288_ = v_isSharedCheck_1322_;
goto v_resetjp_1286_;
}
else
{
lean_inc(v_parts_1285_);
lean_dec(v_how_1284_);
v___x_1287_ = lean_box(0);
v_isShared_1288_ = v_isSharedCheck_1322_;
goto v_resetjp_1286_;
}
v_resetjp_1286_:
{
if (lean_obj_tag(v_parts_1285_) == 0)
{
lean_del_object(v___x_1287_);
return v_l_1283_;
}
else
{
lean_object* v_head_1289_; lean_object* v_says_1290_; lean_object* v___x_1292_; uint8_t v_isShared_1293_; uint8_t v_isSharedCheck_1320_; 
v_head_1289_ = lean_ctor_get(v_parts_1285_, 0);
lean_inc(v_head_1289_);
v_says_1290_ = lean_ctor_get(v_l_1283_, 1);
v_isSharedCheck_1320_ = !lean_is_exclusive(v_l_1283_);
if (v_isSharedCheck_1320_ == 0)
{
lean_object* v_unused_1321_; 
v_unused_1321_ = lean_ctor_get(v_l_1283_, 0);
lean_dec(v_unused_1321_);
v___x_1292_ = v_l_1283_;
v_isShared_1293_ = v_isSharedCheck_1320_;
goto v_resetjp_1291_;
}
else
{
lean_inc(v_says_1290_);
lean_dec(v_l_1283_);
v___x_1292_ = lean_box(0);
v_isShared_1293_ = v_isSharedCheck_1320_;
goto v_resetjp_1291_;
}
v_resetjp_1291_:
{
lean_object* v_tail_1294_; lean_object* v___x_1296_; uint8_t v_isShared_1297_; uint8_t v_isSharedCheck_1318_; 
v_tail_1294_ = lean_ctor_get(v_parts_1285_, 1);
v_isSharedCheck_1318_ = !lean_is_exclusive(v_parts_1285_);
if (v_isSharedCheck_1318_ == 0)
{
lean_object* v_unused_1319_; 
v_unused_1319_ = lean_ctor_get(v_parts_1285_, 0);
lean_dec(v_unused_1319_);
v___x_1296_ = v_parts_1285_;
v_isShared_1297_ = v_isSharedCheck_1318_;
goto v_resetjp_1295_;
}
else
{
lean_inc(v_tail_1294_);
lean_dec(v_parts_1285_);
v___x_1296_ = lean_box(0);
v_isShared_1297_ = v_isSharedCheck_1318_;
goto v_resetjp_1295_;
}
v_resetjp_1295_:
{
lean_object* v_fst_1298_; lean_object* v_snd_1299_; lean_object* v___x_1301_; uint8_t v_isShared_1302_; uint8_t v_isSharedCheck_1317_; 
v_fst_1298_ = lean_ctor_get(v_head_1289_, 0);
v_snd_1299_ = lean_ctor_get(v_head_1289_, 1);
v_isSharedCheck_1317_ = !lean_is_exclusive(v_head_1289_);
if (v_isSharedCheck_1317_ == 0)
{
v___x_1301_ = v_head_1289_;
v_isShared_1302_ = v_isSharedCheck_1317_;
goto v_resetjp_1300_;
}
else
{
lean_inc(v_snd_1299_);
lean_inc(v_fst_1298_);
lean_dec(v_head_1289_);
v___x_1301_ = lean_box(0);
v_isShared_1302_ = v_isSharedCheck_1317_;
goto v_resetjp_1300_;
}
v_resetjp_1300_:
{
lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1306_; 
v___x_1303_ = lean_obj_once(&lp_M202_M143_changed___lam__0___closed__0, &lp_M202_M143_changed___lam__0___closed__0_once, _init_lp_M202_M143_changed___lam__0___closed__0);
v___x_1304_ = lean_int_add(v_fst_1298_, v___x_1303_);
lean_dec(v_fst_1298_);
if (v_isShared_1302_ == 0)
{
lean_ctor_set(v___x_1301_, 0, v___x_1304_);
v___x_1306_ = v___x_1301_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v___x_1304_);
lean_ctor_set(v_reuseFailAlloc_1316_, 1, v_snd_1299_);
v___x_1306_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
lean_object* v___x_1308_; 
if (v_isShared_1297_ == 0)
{
lean_ctor_set(v___x_1296_, 0, v___x_1306_);
v___x_1308_ = v___x_1296_;
goto v_reusejp_1307_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v___x_1306_);
lean_ctor_set(v_reuseFailAlloc_1315_, 1, v_tail_1294_);
v___x_1308_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1307_;
}
v_reusejp_1307_:
{
lean_object* v___x_1310_; 
if (v_isShared_1288_ == 0)
{
lean_ctor_set(v___x_1287_, 0, v___x_1308_);
v___x_1310_ = v___x_1287_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v___x_1308_);
v___x_1310_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
lean_object* v___x_1312_; 
if (v_isShared_1293_ == 0)
{
lean_ctor_set(v___x_1292_, 0, v___x_1310_);
v___x_1312_ = v___x_1292_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v___x_1310_);
lean_ctor_set(v_reuseFailAlloc_1313_, 1, v_says_1290_);
v___x_1312_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
return v___x_1312_;
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v_says_1323_; lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1341_; 
v_says_1323_ = lean_ctor_get(v_l_1283_, 1);
v_isSharedCheck_1341_ = !lean_is_exclusive(v_l_1283_);
if (v_isSharedCheck_1341_ == 0)
{
lean_object* v_unused_1342_; 
v_unused_1342_ = lean_ctor_get(v_l_1283_, 0);
lean_dec(v_unused_1342_);
v___x_1325_ = v_l_1283_;
v_isShared_1326_ = v_isSharedCheck_1341_;
goto v_resetjp_1324_;
}
else
{
lean_inc(v_says_1323_);
lean_dec(v_l_1283_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1341_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v_d_1327_; lean_object* v_of_1328_; lean_object* v___x_1330_; uint8_t v_isShared_1331_; uint8_t v_isSharedCheck_1340_; 
v_d_1327_ = lean_ctor_get(v_how_1284_, 0);
v_of_1328_ = lean_ctor_get(v_how_1284_, 1);
v_isSharedCheck_1340_ = !lean_is_exclusive(v_how_1284_);
if (v_isSharedCheck_1340_ == 0)
{
v___x_1330_ = v_how_1284_;
v_isShared_1331_ = v_isSharedCheck_1340_;
goto v_resetjp_1329_;
}
else
{
lean_inc(v_of_1328_);
lean_inc(v_d_1327_);
lean_dec(v_how_1284_);
v___x_1330_ = lean_box(0);
v_isShared_1331_ = v_isSharedCheck_1340_;
goto v_resetjp_1329_;
}
v_resetjp_1329_:
{
lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1335_; 
v___x_1332_ = lean_unsigned_to_nat(1u);
v___x_1333_ = lean_nat_add(v_d_1327_, v___x_1332_);
lean_dec(v_d_1327_);
if (v_isShared_1331_ == 0)
{
lean_ctor_set(v___x_1330_, 0, v___x_1333_);
v___x_1335_ = v___x_1330_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v___x_1333_);
lean_ctor_set(v_reuseFailAlloc_1339_, 1, v_of_1328_);
v___x_1335_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
lean_object* v___x_1337_; 
if (v_isShared_1326_ == 0)
{
lean_ctor_set(v___x_1325_, 0, v___x_1335_);
v___x_1337_ = v___x_1325_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1338_; 
v_reuseFailAlloc_1338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1338_, 0, v___x_1335_);
lean_ctor_set(v_reuseFailAlloc_1338_, 1, v_says_1323_);
v___x_1337_ = v_reuseFailAlloc_1338_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
return v___x_1337_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_changed___lam__1(lean_object* v_l_1343_){
_start:
{
lean_object* v_how_1344_; 
v_how_1344_ = lean_ctor_get(v_l_1343_, 0);
lean_inc_ref(v_how_1344_);
if (lean_obj_tag(v_how_1344_) == 0)
{
lean_object* v_parts_1345_; lean_object* v___x_1347_; uint8_t v_isShared_1348_; uint8_t v_isSharedCheck_1381_; 
v_parts_1345_ = lean_ctor_get(v_how_1344_, 0);
v_isSharedCheck_1381_ = !lean_is_exclusive(v_how_1344_);
if (v_isSharedCheck_1381_ == 0)
{
v___x_1347_ = v_how_1344_;
v_isShared_1348_ = v_isSharedCheck_1381_;
goto v_resetjp_1346_;
}
else
{
lean_inc(v_parts_1345_);
lean_dec(v_how_1344_);
v___x_1347_ = lean_box(0);
v_isShared_1348_ = v_isSharedCheck_1381_;
goto v_resetjp_1346_;
}
v_resetjp_1346_:
{
if (lean_obj_tag(v_parts_1345_) == 0)
{
lean_del_object(v___x_1347_);
return v_l_1343_;
}
else
{
lean_object* v_head_1349_; lean_object* v_says_1350_; lean_object* v___x_1352_; uint8_t v_isShared_1353_; uint8_t v_isSharedCheck_1379_; 
v_head_1349_ = lean_ctor_get(v_parts_1345_, 0);
lean_inc(v_head_1349_);
v_says_1350_ = lean_ctor_get(v_l_1343_, 1);
v_isSharedCheck_1379_ = !lean_is_exclusive(v_l_1343_);
if (v_isSharedCheck_1379_ == 0)
{
lean_object* v_unused_1380_; 
v_unused_1380_ = lean_ctor_get(v_l_1343_, 0);
lean_dec(v_unused_1380_);
v___x_1352_ = v_l_1343_;
v_isShared_1353_ = v_isSharedCheck_1379_;
goto v_resetjp_1351_;
}
else
{
lean_inc(v_says_1350_);
lean_dec(v_l_1343_);
v___x_1352_ = lean_box(0);
v_isShared_1353_ = v_isSharedCheck_1379_;
goto v_resetjp_1351_;
}
v_resetjp_1351_:
{
lean_object* v_tail_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1377_; 
v_tail_1354_ = lean_ctor_get(v_parts_1345_, 1);
v_isSharedCheck_1377_ = !lean_is_exclusive(v_parts_1345_);
if (v_isSharedCheck_1377_ == 0)
{
lean_object* v_unused_1378_; 
v_unused_1378_ = lean_ctor_get(v_parts_1345_, 0);
lean_dec(v_unused_1378_);
v___x_1356_ = v_parts_1345_;
v_isShared_1357_ = v_isSharedCheck_1377_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_tail_1354_);
lean_dec(v_parts_1345_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1377_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
lean_object* v_fst_1358_; lean_object* v_snd_1359_; lean_object* v___x_1361_; uint8_t v_isShared_1362_; uint8_t v_isSharedCheck_1376_; 
v_fst_1358_ = lean_ctor_get(v_head_1349_, 0);
v_snd_1359_ = lean_ctor_get(v_head_1349_, 1);
v_isSharedCheck_1376_ = !lean_is_exclusive(v_head_1349_);
if (v_isSharedCheck_1376_ == 0)
{
v___x_1361_ = v_head_1349_;
v_isShared_1362_ = v_isSharedCheck_1376_;
goto v_resetjp_1360_;
}
else
{
lean_inc(v_snd_1359_);
lean_inc(v_fst_1358_);
lean_dec(v_head_1349_);
v___x_1361_ = lean_box(0);
v_isShared_1362_ = v_isSharedCheck_1376_;
goto v_resetjp_1360_;
}
v_resetjp_1360_:
{
lean_object* v___x_1363_; lean_object* v___x_1365_; 
v___x_1363_ = lean_int_neg(v_fst_1358_);
lean_dec(v_fst_1358_);
if (v_isShared_1362_ == 0)
{
lean_ctor_set(v___x_1361_, 0, v___x_1363_);
v___x_1365_ = v___x_1361_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v___x_1363_);
lean_ctor_set(v_reuseFailAlloc_1375_, 1, v_snd_1359_);
v___x_1365_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
lean_object* v___x_1367_; 
if (v_isShared_1357_ == 0)
{
lean_ctor_set(v___x_1356_, 0, v___x_1365_);
v___x_1367_ = v___x_1356_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v___x_1365_);
lean_ctor_set(v_reuseFailAlloc_1374_, 1, v_tail_1354_);
v___x_1367_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
lean_object* v___x_1369_; 
if (v_isShared_1348_ == 0)
{
lean_ctor_set(v___x_1347_, 0, v___x_1367_);
v___x_1369_ = v___x_1347_;
goto v_reusejp_1368_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v___x_1367_);
v___x_1369_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1368_;
}
v_reusejp_1368_:
{
lean_object* v___x_1371_; 
if (v_isShared_1353_ == 0)
{
lean_ctor_set(v___x_1352_, 0, v___x_1369_);
v___x_1371_ = v___x_1352_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v___x_1369_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v_says_1350_);
v___x_1371_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
return v___x_1371_;
}
}
}
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_how_1344_, 2);
return v_l_1343_;
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_changed___lam__2(lean_object* v_l_1382_){
_start:
{
lean_object* v_says_1383_; lean_object* v_how_1384_; lean_object* v___x_1386_; uint8_t v_isShared_1387_; uint8_t v_isSharedCheck_1402_; 
v_says_1383_ = lean_ctor_get(v_l_1382_, 1);
v_how_1384_ = lean_ctor_get(v_l_1382_, 0);
v_isSharedCheck_1402_ = !lean_is_exclusive(v_l_1382_);
if (v_isSharedCheck_1402_ == 0)
{
v___x_1386_ = v_l_1382_;
v_isShared_1387_ = v_isSharedCheck_1402_;
goto v_resetjp_1385_;
}
else
{
lean_inc(v_says_1383_);
lean_inc(v_how_1384_);
lean_dec(v_l_1382_);
v___x_1386_ = lean_box(0);
v_isShared_1387_ = v_isSharedCheck_1402_;
goto v_resetjp_1385_;
}
v_resetjp_1385_:
{
lean_object* v_fst_1388_; lean_object* v_snd_1389_; lean_object* v___x_1391_; uint8_t v_isShared_1392_; uint8_t v_isSharedCheck_1401_; 
v_fst_1388_ = lean_ctor_get(v_says_1383_, 0);
v_snd_1389_ = lean_ctor_get(v_says_1383_, 1);
v_isSharedCheck_1401_ = !lean_is_exclusive(v_says_1383_);
if (v_isSharedCheck_1401_ == 0)
{
v___x_1391_ = v_says_1383_;
v_isShared_1392_ = v_isSharedCheck_1401_;
goto v_resetjp_1390_;
}
else
{
lean_inc(v_snd_1389_);
lean_inc(v_fst_1388_);
lean_dec(v_says_1383_);
v___x_1391_ = lean_box(0);
v_isShared_1392_ = v_isSharedCheck_1401_;
goto v_resetjp_1390_;
}
v_resetjp_1390_:
{
lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1396_; 
v___x_1393_ = lean_obj_once(&lp_M202_M143_changed___lam__0___closed__0, &lp_M202_M143_changed___lam__0___closed__0_once, _init_lp_M202_M143_changed___lam__0___closed__0);
v___x_1394_ = lean_int_add(v_snd_1389_, v___x_1393_);
lean_dec(v_snd_1389_);
if (v_isShared_1392_ == 0)
{
lean_ctor_set(v___x_1391_, 1, v___x_1394_);
v___x_1396_ = v___x_1391_;
goto v_reusejp_1395_;
}
else
{
lean_object* v_reuseFailAlloc_1400_; 
v_reuseFailAlloc_1400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1400_, 0, v_fst_1388_);
lean_ctor_set(v_reuseFailAlloc_1400_, 1, v___x_1394_);
v___x_1396_ = v_reuseFailAlloc_1400_;
goto v_reusejp_1395_;
}
v_reusejp_1395_:
{
lean_object* v___x_1398_; 
if (v_isShared_1387_ == 0)
{
lean_ctor_set(v___x_1386_, 1, v___x_1396_);
v___x_1398_ = v___x_1386_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v_how_1384_);
lean_ctor_set(v_reuseFailAlloc_1399_, 1, v___x_1396_);
v___x_1398_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
return v___x_1398_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_List_mapTR_loop___at___00M143_changed_spec__2(lean_object* v_f_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_){
_start:
{
if (lean_obj_tag(v_a_1404_) == 0)
{
lean_object* v___x_1406_; 
lean_dec_ref(v_f_1403_);
v___x_1406_ = l_List_reverse___redArg(v_a_1405_);
return v___x_1406_;
}
else
{
lean_object* v_head_1407_; lean_object* v_tail_1408_; lean_object* v___x_1410_; uint8_t v_isShared_1411_; uint8_t v_isSharedCheck_1417_; 
v_head_1407_ = lean_ctor_get(v_a_1404_, 0);
v_tail_1408_ = lean_ctor_get(v_a_1404_, 1);
v_isSharedCheck_1417_ = !lean_is_exclusive(v_a_1404_);
if (v_isSharedCheck_1417_ == 0)
{
v___x_1410_ = v_a_1404_;
v_isShared_1411_ = v_isSharedCheck_1417_;
goto v_resetjp_1409_;
}
else
{
lean_inc(v_tail_1408_);
lean_inc(v_head_1407_);
lean_dec(v_a_1404_);
v___x_1410_ = lean_box(0);
v_isShared_1411_ = v_isSharedCheck_1417_;
goto v_resetjp_1409_;
}
v_resetjp_1409_:
{
lean_object* v___x_1412_; lean_object* v___x_1414_; 
lean_inc_ref(v_f_1403_);
v___x_1412_ = lean_apply_1(v_f_1403_, v_head_1407_);
if (v_isShared_1411_ == 0)
{
lean_ctor_set(v___x_1410_, 1, v_a_1405_);
lean_ctor_set(v___x_1410_, 0, v___x_1412_);
v___x_1414_ = v___x_1410_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v___x_1412_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v_a_1405_);
v___x_1414_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
v_a_1404_ = v_tail_1408_;
v_a_1405_ = v___x_1414_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_changed___lam__3(lean_object* v_lines_1418_, lean_object* v_last_1419_, lean_object* v_f_1420_){
_start:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; 
v___x_1421_ = lean_box(0);
v___x_1422_ = lp_M202_List_mapTR_loop___at___00M143_changed_spec__2(v_f_1420_, v_lines_1418_, v___x_1421_);
v___x_1423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1422_);
lean_ctor_set(v___x_1423_, 1, v_last_1419_);
return v___x_1423_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_mapTR_loop___at___00M143_changed_spec__1(lean_object* v_a_1424_, lean_object* v_a_1425_){
_start:
{
if (lean_obj_tag(v_a_1424_) == 0)
{
lean_object* v___x_1426_; 
v___x_1426_ = l_List_reverse___redArg(v_a_1425_);
return v___x_1426_;
}
else
{
lean_object* v_tail_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1436_; 
v_tail_1427_ = lean_ctor_get(v_a_1424_, 1);
v_isSharedCheck_1436_ = !lean_is_exclusive(v_a_1424_);
if (v_isSharedCheck_1436_ == 0)
{
lean_object* v_unused_1437_; 
v_unused_1437_ = lean_ctor_get(v_a_1424_, 0);
lean_dec(v_unused_1437_);
v___x_1429_ = v_a_1424_;
v_isShared_1430_ = v_isSharedCheck_1436_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_tail_1427_);
lean_dec(v_a_1424_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1436_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v___x_1431_; lean_object* v___x_1433_; 
v___x_1431_ = lean_unsigned_to_nat(0u);
if (v_isShared_1430_ == 0)
{
lean_ctor_set(v___x_1429_, 1, v_a_1425_);
lean_ctor_set(v___x_1429_, 0, v___x_1431_);
v___x_1433_ = v___x_1429_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v___x_1431_);
lean_ctor_set(v_reuseFailAlloc_1435_, 1, v_a_1425_);
v___x_1433_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
v_a_1424_ = v_tail_1427_;
v_a_1425_ = v___x_1433_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_List_mapTR_loop___at___00M143_changed_spec__0(lean_object* v_a_1438_, lean_object* v_a_1439_){
_start:
{
if (lean_obj_tag(v_a_1438_) == 0)
{
lean_object* v___x_1440_; 
v___x_1440_ = l_List_reverse___redArg(v_a_1439_);
return v___x_1440_;
}
else
{
lean_object* v_head_1441_; lean_object* v_tail_1442_; lean_object* v___x_1444_; uint8_t v_isShared_1445_; uint8_t v_isSharedCheck_1452_; 
v_head_1441_ = lean_ctor_get(v_a_1438_, 0);
v_tail_1442_ = lean_ctor_get(v_a_1438_, 1);
v_isSharedCheck_1452_ = !lean_is_exclusive(v_a_1438_);
if (v_isSharedCheck_1452_ == 0)
{
v___x_1444_ = v_a_1438_;
v_isShared_1445_ = v_isSharedCheck_1452_;
goto v_resetjp_1443_;
}
else
{
lean_inc(v_tail_1442_);
lean_inc(v_head_1441_);
lean_dec(v_a_1438_);
v___x_1444_ = lean_box(0);
v_isShared_1445_ = v_isSharedCheck_1452_;
goto v_resetjp_1443_;
}
v_resetjp_1443_:
{
lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1449_; 
v___x_1446_ = lean_unsigned_to_nat(1u);
v___x_1447_ = lean_nat_add(v_head_1441_, v___x_1446_);
lean_dec(v_head_1441_);
if (v_isShared_1445_ == 0)
{
lean_ctor_set(v___x_1444_, 1, v_a_1439_);
lean_ctor_set(v___x_1444_, 0, v___x_1447_);
v___x_1449_ = v___x_1444_;
goto v_reusejp_1448_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v___x_1447_);
lean_ctor_set(v_reuseFailAlloc_1451_, 1, v_a_1439_);
v___x_1449_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1448_;
}
v_reusejp_1448_:
{
v_a_1438_ = v_tail_1442_;
v_a_1439_ = v___x_1449_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143_changed(lean_object* v_x_1471_){
_start:
{
if (lean_obj_tag(v_x_1471_) == 0)
{
lean_object* v_names_1472_; lean_object* v_us_1473_; lean_object* v_m_1474_; lean_object* v___x_1476_; uint8_t v_isShared_1477_; uint8_t v_isSharedCheck_1522_; 
v_names_1472_ = lean_ctor_get(v_x_1471_, 0);
v_us_1473_ = lean_ctor_get(v_x_1471_, 1);
v_m_1474_ = lean_ctor_get(v_x_1471_, 2);
v_isSharedCheck_1522_ = !lean_is_exclusive(v_x_1471_);
if (v_isSharedCheck_1522_ == 0)
{
v___x_1476_ = v_x_1471_;
v_isShared_1477_ = v_isSharedCheck_1522_;
goto v_resetjp_1475_;
}
else
{
lean_inc(v_m_1474_);
lean_inc(v_us_1473_);
lean_inc(v_names_1472_);
lean_dec(v_x_1471_);
v___x_1476_ = lean_box(0);
v_isShared_1477_ = v_isSharedCheck_1522_;
goto v_resetjp_1475_;
}
v_resetjp_1475_:
{
lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1482_; 
v___x_1478_ = ((lean_object*)(lp_M202_M143_changed___closed__0));
v___x_1479_ = lean_unsigned_to_nat(1u);
v___x_1480_ = lean_nat_add(v_m_1474_, v___x_1479_);
lean_inc(v_us_1473_);
lean_inc(v_names_1472_);
if (v_isShared_1477_ == 0)
{
lean_ctor_set(v___x_1476_, 2, v___x_1480_);
v___x_1482_ = v___x_1476_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1521_; 
v_reuseFailAlloc_1521_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1521_, 0, v_names_1472_);
lean_ctor_set(v_reuseFailAlloc_1521_, 1, v_us_1473_);
lean_ctor_set(v_reuseFailAlloc_1521_, 2, v___x_1480_);
v___x_1482_ = v_reuseFailAlloc_1521_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___y_1490_; lean_object* v___y_1491_; lean_object* v___y_1492_; lean_object* v___y_1493_; lean_object* v___x_1506_; lean_object* v___y_1508_; 
v___x_1483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1478_);
lean_ctor_set(v___x_1483_, 1, v___x_1482_);
v___x_1484_ = ((lean_object*)(lp_M202_M143_changed___closed__1));
v___x_1485_ = lean_box(0);
lean_inc(v_us_1473_);
v___x_1486_ = lp_M202_List_mapTR_loop___at___00M143_changed_spec__0(v_us_1473_, v___x_1485_);
lean_inc(v_m_1474_);
lean_inc(v_names_1472_);
v___x_1487_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1487_, 0, v_names_1472_);
lean_ctor_set(v___x_1487_, 1, v___x_1486_);
lean_ctor_set(v___x_1487_, 2, v_m_1474_);
v___x_1488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1488_, 0, v___x_1484_);
lean_ctor_set(v___x_1488_, 1, v___x_1487_);
v___x_1506_ = ((lean_object*)(lp_M202_M143_changed___closed__3));
if (lean_obj_tag(v_us_1473_) == 0)
{
v___y_1508_ = v_us_1473_;
goto v___jp_1507_;
}
else
{
lean_object* v_head_1517_; lean_object* v_tail_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; 
v_head_1517_ = lean_ctor_get(v_us_1473_, 0);
v_tail_1518_ = lean_ctor_get(v_us_1473_, 1);
v___x_1519_ = lean_nat_add(v_head_1517_, v___x_1479_);
lean_inc(v_tail_1518_);
v___x_1520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1520_, 0, v___x_1519_);
lean_ctor_set(v___x_1520_, 1, v_tail_1518_);
v___y_1508_ = v___x_1520_;
goto v___jp_1507_;
}
v___jp_1489_:
{
lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
lean_inc(v_m_1474_);
lean_inc(v_names_1472_);
v___x_1494_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1494_, 0, v_names_1472_);
lean_ctor_set(v___x_1494_, 1, v___y_1493_);
lean_ctor_set(v___x_1494_, 2, v_m_1474_);
lean_inc_ref(v___y_1491_);
v___x_1495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1495_, 0, v___y_1491_);
lean_ctor_set(v___x_1495_, 1, v___x_1494_);
v___x_1496_ = ((lean_object*)(lp_M202_M143_changed___closed__2));
v___x_1497_ = lp_M202_List_mapTR_loop___at___00M143_changed_spec__1(v_us_1473_, v___x_1485_);
v___x_1498_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1498_, 0, v_names_1472_);
lean_ctor_set(v___x_1498_, 1, v___x_1497_);
lean_ctor_set(v___x_1498_, 2, v_m_1474_);
v___x_1499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1499_, 0, v___x_1496_);
lean_ctor_set(v___x_1499_, 1, v___x_1498_);
v___x_1500_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1500_, 0, v___x_1499_);
lean_ctor_set(v___x_1500_, 1, v___x_1485_);
v___x_1501_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1501_, 0, v___x_1495_);
lean_ctor_set(v___x_1501_, 1, v___x_1500_);
v___x_1502_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1502_, 0, v___y_1490_);
lean_ctor_set(v___x_1502_, 1, v___x_1501_);
v___x_1503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1503_, 0, v___y_1492_);
lean_ctor_set(v___x_1503_, 1, v___x_1502_);
v___x_1504_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1488_);
lean_ctor_set(v___x_1504_, 1, v___x_1503_);
v___x_1505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1505_, 0, v___x_1483_);
lean_ctor_set(v___x_1505_, 1, v___x_1504_);
return v___x_1505_;
}
v___jp_1507_:
{
lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
lean_inc_n(v_m_1474_, 2);
lean_inc_n(v_names_1472_, 2);
v___x_1509_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1509_, 0, v_names_1472_);
lean_ctor_set(v___x_1509_, 1, v___y_1508_);
lean_ctor_set(v___x_1509_, 2, v_m_1474_);
v___x_1510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1510_, 0, v___x_1506_);
lean_ctor_set(v___x_1510_, 1, v___x_1509_);
v___x_1511_ = ((lean_object*)(lp_M202_M143_changed___closed__4));
lean_inc(v_us_1473_);
v___x_1512_ = l_List_reverse___redArg(v_us_1473_);
v___x_1513_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1513_, 0, v_names_1472_);
lean_ctor_set(v___x_1513_, 1, v___x_1512_);
lean_ctor_set(v___x_1513_, 2, v_m_1474_);
v___x_1514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1514_, 0, v___x_1511_);
lean_ctor_set(v___x_1514_, 1, v___x_1513_);
v___x_1515_ = ((lean_object*)(lp_M202_M143_changed___closed__5));
if (lean_obj_tag(v_us_1473_) == 0)
{
v___y_1490_ = v___x_1514_;
v___y_1491_ = v___x_1515_;
v___y_1492_ = v___x_1510_;
v___y_1493_ = v_us_1473_;
goto v___jp_1489_;
}
else
{
lean_object* v_tail_1516_; 
v_tail_1516_ = lean_ctor_get(v_us_1473_, 1);
lean_inc(v_tail_1516_);
v___y_1490_ = v___x_1514_;
v___y_1491_ = v___x_1515_;
v___y_1492_ = v___x_1510_;
v___y_1493_ = v_tail_1516_;
goto v___jp_1489_;
}
}
}
}
}
else
{
lean_object* v_D_1523_; lean_object* v_names_1524_; lean_object* v_gs_1525_; lean_object* v_m_1526_; lean_object* v___x_1528_; uint8_t v_isShared_1529_; uint8_t v_isSharedCheck_1620_; 
v_D_1523_ = lean_ctor_get(v_x_1471_, 3);
v_names_1524_ = lean_ctor_get(v_x_1471_, 0);
v_gs_1525_ = lean_ctor_get(v_x_1471_, 1);
v_m_1526_ = lean_ctor_get(v_x_1471_, 2);
v_isSharedCheck_1620_ = !lean_is_exclusive(v_x_1471_);
if (v_isSharedCheck_1620_ == 0)
{
v___x_1528_ = v_x_1471_;
v_isShared_1529_ = v_isSharedCheck_1620_;
goto v_resetjp_1527_;
}
else
{
lean_inc(v_D_1523_);
lean_inc(v_m_1526_);
lean_inc(v_gs_1525_);
lean_inc(v_names_1524_);
lean_dec(v_x_1471_);
v___x_1528_ = lean_box(0);
v_isShared_1529_ = v_isSharedCheck_1620_;
goto v_resetjp_1527_;
}
v_resetjp_1527_:
{
lean_object* v_lines_1530_; lean_object* v_last_1531_; lean_object* v___f_1532_; lean_object* v___f_1533_; lean_object* v___f_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1541_; 
v_lines_1530_ = lean_ctor_get(v_D_1523_, 0);
lean_inc_n(v_lines_1530_, 2);
v_last_1531_ = lean_ctor_get(v_D_1523_, 1);
v___f_1532_ = ((lean_object*)(lp_M202_M143_changed___closed__6));
v___f_1533_ = ((lean_object*)(lp_M202_M143_changed___closed__7));
v___f_1534_ = ((lean_object*)(lp_M202_M143_changed___closed__8));
v___x_1535_ = ((lean_object*)(lp_M202_M143_changed___closed__9));
v___x_1536_ = lean_array_mk(v_lines_1530_);
v___x_1537_ = lean_array_pop(v___x_1536_);
v___x_1538_ = lean_array_to_list(v___x_1537_);
lean_inc_ref(v_last_1531_);
v___x_1539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1539_, 0, v___x_1538_);
lean_ctor_set(v___x_1539_, 1, v_last_1531_);
lean_inc(v_m_1526_);
lean_inc(v_gs_1525_);
lean_inc(v_names_1524_);
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 3, v___x_1539_);
v___x_1541_ = v___x_1528_;
goto v_reusejp_1540_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v_names_1524_);
lean_ctor_set(v_reuseFailAlloc_1619_, 1, v_gs_1525_);
lean_ctor_set(v_reuseFailAlloc_1619_, 2, v_m_1526_);
lean_ctor_set(v_reuseFailAlloc_1619_, 3, v___x_1539_);
v___x_1541_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1540_;
}
v_reusejp_1540_:
{
lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1558_; lean_object* v___y_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; lean_object* v___y_1580_; lean_object* v___y_1581_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___x_1590_; lean_object* v___y_1592_; 
v___x_1542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1542_, 0, v___x_1535_);
lean_ctor_set(v___x_1542_, 1, v___x_1541_);
v___x_1543_ = ((lean_object*)(lp_M202_M143_changed___closed__10));
lean_inc_ref_n(v_last_1531_, 3);
lean_inc_n(v_lines_1530_, 3);
v___x_1544_ = lp_M202_M143_changed___lam__3(v_lines_1530_, v_last_1531_, v___f_1532_);
lean_inc_n(v_m_1526_, 3);
lean_inc_n(v_gs_1525_, 3);
lean_inc_n(v_names_1524_, 3);
v___x_1545_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1545_, 0, v_names_1524_);
lean_ctor_set(v___x_1545_, 1, v_gs_1525_);
lean_ctor_set(v___x_1545_, 2, v_m_1526_);
lean_ctor_set(v___x_1545_, 3, v___x_1544_);
v___x_1546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1546_, 0, v___x_1543_);
lean_ctor_set(v___x_1546_, 1, v___x_1545_);
v___x_1547_ = ((lean_object*)(lp_M202_M143_changed___closed__11));
v___x_1548_ = lp_M202_M143_changed___lam__3(v_lines_1530_, v_last_1531_, v___f_1533_);
v___x_1549_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1549_, 0, v_names_1524_);
lean_ctor_set(v___x_1549_, 1, v_gs_1525_);
lean_ctor_set(v___x_1549_, 2, v_m_1526_);
lean_ctor_set(v___x_1549_, 3, v___x_1548_);
v___x_1550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1550_, 0, v___x_1547_);
lean_ctor_set(v___x_1550_, 1, v___x_1549_);
v___x_1551_ = ((lean_object*)(lp_M202_M143_changed___closed__12));
v___x_1552_ = lp_M202_M143_changed___lam__3(v_lines_1530_, v_last_1531_, v___f_1534_);
v___x_1553_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1553_, 0, v_names_1524_);
lean_ctor_set(v___x_1553_, 1, v_gs_1525_);
lean_ctor_set(v___x_1553_, 2, v_m_1526_);
lean_ctor_set(v___x_1553_, 3, v___x_1552_);
v___x_1554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1554_, 0, v___x_1551_);
lean_ctor_set(v___x_1554_, 1, v___x_1553_);
v___x_1590_ = ((lean_object*)(lp_M202_M143_changed___closed__15));
if (lean_obj_tag(v_gs_1525_) == 0)
{
v___y_1592_ = v_gs_1525_;
goto v___jp_1591_;
}
else
{
lean_object* v_head_1604_; lean_object* v_tail_1605_; lean_object* v_guard_1606_; lean_object* v_cs_1607_; lean_object* v_k_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1618_; 
v_head_1604_ = lean_ctor_get(v_gs_1525_, 0);
lean_inc(v_head_1604_);
v_tail_1605_ = lean_ctor_get(v_gs_1525_, 1);
v_guard_1606_ = lean_ctor_get(v_head_1604_, 0);
v_cs_1607_ = lean_ctor_get(v_head_1604_, 1);
v_k_1608_ = lean_ctor_get(v_head_1604_, 2);
v_isSharedCheck_1618_ = !lean_is_exclusive(v_head_1604_);
if (v_isSharedCheck_1618_ == 0)
{
v___x_1610_ = v_head_1604_;
v_isShared_1611_ = v_isSharedCheck_1618_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_k_1608_);
lean_inc(v_cs_1607_);
lean_inc(v_guard_1606_);
lean_dec(v_head_1604_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1618_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1615_; 
v___x_1612_ = lean_obj_once(&lp_M202_M143_changed___lam__0___closed__0, &lp_M202_M143_changed___lam__0___closed__0_once, _init_lp_M202_M143_changed___lam__0___closed__0);
v___x_1613_ = lean_int_sub(v_k_1608_, v___x_1612_);
lean_dec(v_k_1608_);
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 2, v___x_1613_);
v___x_1615_ = v___x_1610_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v_guard_1606_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v_cs_1607_);
lean_ctor_set(v_reuseFailAlloc_1617_, 2, v___x_1613_);
v___x_1615_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
lean_object* v___x_1616_; 
lean_inc(v_tail_1605_);
v___x_1616_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1616_, 0, v___x_1615_);
lean_ctor_set(v___x_1616_, 1, v_tail_1605_);
v___y_1592_ = v___x_1616_;
goto v___jp_1591_;
}
}
}
v___jp_1555_:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
lean_inc(v_m_1526_);
lean_inc(v_gs_1525_);
v___x_1562_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1562_, 0, v___y_1561_);
lean_ctor_set(v___x_1562_, 1, v_gs_1525_);
lean_ctor_set(v___x_1562_, 2, v_m_1526_);
lean_ctor_set(v___x_1562_, 3, v_D_1523_);
lean_inc_ref(v___y_1556_);
v___x_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___y_1556_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
v___x_1564_ = ((lean_object*)(lp_M202_M143_changed___closed__13));
v___x_1565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1565_, 0, v___y_1559_);
v___x_1566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1566_, 0, v_lines_1530_);
lean_ctor_set(v___x_1566_, 1, v___x_1565_);
v___x_1567_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1567_, 0, v_names_1524_);
lean_ctor_set(v___x_1567_, 1, v_gs_1525_);
lean_ctor_set(v___x_1567_, 2, v_m_1526_);
lean_ctor_set(v___x_1567_, 3, v___x_1566_);
v___x_1568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1568_, 0, v___x_1564_);
lean_ctor_set(v___x_1568_, 1, v___x_1567_);
v___x_1569_ = lean_box(0);
v___x_1570_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1570_, 0, v___x_1568_);
lean_ctor_set(v___x_1570_, 1, v___x_1569_);
v___x_1571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1571_, 0, v___x_1563_);
lean_ctor_set(v___x_1571_, 1, v___x_1570_);
v___x_1572_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1572_, 0, v___y_1560_);
lean_ctor_set(v___x_1572_, 1, v___x_1571_);
v___x_1573_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1573_, 0, v___y_1558_);
lean_ctor_set(v___x_1573_, 1, v___x_1572_);
v___x_1574_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1574_, 0, v___y_1557_);
lean_ctor_set(v___x_1574_, 1, v___x_1573_);
v___x_1575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1554_);
lean_ctor_set(v___x_1575_, 1, v___x_1574_);
v___x_1576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1576_, 0, v___x_1550_);
lean_ctor_set(v___x_1576_, 1, v___x_1575_);
v___x_1577_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1577_, 0, v___x_1546_);
lean_ctor_set(v___x_1577_, 1, v___x_1576_);
v___x_1578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1542_);
lean_ctor_set(v___x_1578_, 1, v___x_1577_);
return v___x_1578_;
}
v___jp_1579_:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1585_, 0, v___y_1584_);
lean_inc_ref(v_D_1523_);
lean_inc(v_gs_1525_);
lean_inc(v_names_1524_);
v___x_1586_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1586_, 0, v_names_1524_);
lean_ctor_set(v___x_1586_, 1, v_gs_1525_);
lean_ctor_set(v___x_1586_, 2, v___x_1585_);
lean_ctor_set(v___x_1586_, 3, v_D_1523_);
lean_inc_ref(v___y_1582_);
v___x_1587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1587_, 0, v___y_1582_);
lean_ctor_set(v___x_1587_, 1, v___x_1586_);
v___x_1588_ = ((lean_object*)(lp_M202_M143_changed___closed__14));
if (lean_obj_tag(v_names_1524_) == 0)
{
v___y_1556_ = v___x_1588_;
v___y_1557_ = v___y_1580_;
v___y_1558_ = v___y_1581_;
v___y_1559_ = v___y_1583_;
v___y_1560_ = v___x_1587_;
v___y_1561_ = v_names_1524_;
goto v___jp_1555_;
}
else
{
lean_object* v_tail_1589_; 
v_tail_1589_ = lean_ctor_get(v_names_1524_, 1);
lean_inc(v_tail_1589_);
v___y_1556_ = v___x_1588_;
v___y_1557_ = v___y_1580_;
v___y_1558_ = v___y_1581_;
v___y_1559_ = v___y_1583_;
v___y_1560_ = v___x_1587_;
v___y_1561_ = v_tail_1589_;
goto v___jp_1555_;
}
}
v___jp_1591_:
{
lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; 
lean_inc_ref_n(v_D_1523_, 2);
lean_inc_n(v_m_1526_, 2);
lean_inc_n(v_names_1524_, 2);
v___x_1593_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1593_, 0, v_names_1524_);
lean_ctor_set(v___x_1593_, 1, v___y_1592_);
lean_ctor_set(v___x_1593_, 2, v_m_1526_);
lean_ctor_set(v___x_1593_, 3, v_D_1523_);
v___x_1594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1590_);
lean_ctor_set(v___x_1594_, 1, v___x_1593_);
v___x_1595_ = ((lean_object*)(lp_M202_M143_changed___closed__16));
lean_inc(v_gs_1525_);
v___x_1596_ = l_List_reverse___redArg(v_gs_1525_);
v___x_1597_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1597_, 0, v_names_1524_);
lean_ctor_set(v___x_1597_, 1, v___x_1596_);
lean_ctor_set(v___x_1597_, 2, v_m_1526_);
lean_ctor_set(v___x_1597_, 3, v_D_1523_);
v___x_1598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1598_, 0, v___x_1595_);
lean_ctor_set(v___x_1598_, 1, v___x_1597_);
v___x_1599_ = ((lean_object*)(lp_M202_M143_changed___closed__17));
v___x_1600_ = lean_unsigned_to_nat(0u);
if (lean_obj_tag(v_m_1526_) == 0)
{
v___y_1580_ = v___x_1594_;
v___y_1581_ = v___x_1598_;
v___y_1582_ = v___x_1599_;
v___y_1583_ = v___x_1600_;
v___y_1584_ = v___x_1600_;
goto v___jp_1579_;
}
else
{
lean_object* v_val_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; 
v_val_1601_ = lean_ctor_get(v_m_1526_, 0);
v___x_1602_ = lean_unsigned_to_nat(1u);
v___x_1603_ = lean_nat_add(v_val_1601_, v___x_1602_);
v___y_1580_ = v___x_1594_;
v___y_1581_ = v___x_1598_;
v___y_1582_ = v___x_1599_;
v___y_1583_ = v___x_1600_;
v___y_1584_ = v___x_1603_;
goto v___jp_1579_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg(lean_object* v_a_1669_, lean_object* v___x_1670_, lean_object* v___x_1671_, lean_object* v_as_x27_1672_, lean_object* v_b_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_){
_start:
{
if (lean_obj_tag(v_as_x27_1672_) == 0)
{
lean_object* v___x_1679_; 
lean_dec_ref(v___x_1671_);
lean_dec_ref(v___x_1670_);
lean_dec_ref(v_a_1669_);
v___x_1679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1679_, 0, v_b_1673_);
return v___x_1679_;
}
else
{
lean_object* v_head_1680_; lean_object* v_tail_1681_; lean_object* v_fst_1682_; lean_object* v_snd_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; 
v_head_1680_ = lean_ctor_get(v_as_x27_1672_, 0);
v_tail_1681_ = lean_ctor_get(v_as_x27_1672_, 1);
v_fst_1682_ = lean_ctor_get(v_head_1680_, 0);
v_snd_1683_ = lean_ctor_get(v_head_1680_, 1);
v___x_1684_ = lean_unsigned_to_nat(1u);
v___x_1685_ = lean_box(0);
v___x_1686_ = lean_box(0);
lean_inc(v_snd_1683_);
lean_inc_ref(v_a_1669_);
v___x_1687_ = lean_alloc_closure((void*)(lp_M202_M143_verdict___boxed), 7, 2);
lean_closure_set(v___x_1687_, 0, v_a_1669_);
lean_closure_set(v___x_1687_, 1, v_snd_1683_);
v___x_1688_ = lp_M202_M143_fresh___redArg(v___x_1684_, v___x_1687_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_);
if (lean_obj_tag(v___x_1688_) == 0)
{
lean_object* v_a_1689_; lean_object* v_fst_1690_; lean_object* v_snd_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1731_; 
v_a_1689_ = lean_ctor_get(v___x_1688_, 0);
lean_inc(v_a_1689_);
lean_dec_ref_known(v___x_1688_, 1);
v_fst_1690_ = lean_ctor_get(v_a_1689_, 0);
v_snd_1691_ = lean_ctor_get(v_a_1689_, 1);
v_isSharedCheck_1731_ = !lean_is_exclusive(v_a_1689_);
if (v_isSharedCheck_1731_ == 0)
{
v___x_1693_ = v_a_1689_;
v_isShared_1694_ = v_isSharedCheck_1731_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_snd_1691_);
lean_inc(v_fst_1690_);
lean_dec(v_a_1689_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1731_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
lean_object* v_ref_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1700_; 
v_ref_1695_ = lean_ctor_get(v___y_1676_, 2);
v___x_1696_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__0));
v___x_1697_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__1));
lean_inc(v_fst_1682_);
v___x_1698_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1698_, 0, v_fst_1682_);
if (v_isShared_1694_ == 0)
{
lean_ctor_set(v___x_1693_, 1, v___x_1698_);
lean_ctor_set(v___x_1693_, 0, v___x_1697_);
v___x_1700_ = v___x_1693_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v___x_1697_);
lean_ctor_set(v_reuseFailAlloc_1730_, 1, v___x_1698_);
v___x_1700_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1701_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__2));
lean_inc(v_snd_1683_);
v___x_1702_ = lp_M202_M143_direct(v_snd_1683_);
v___x_1703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1701_);
lean_ctor_set(v___x_1703_, 1, v___x_1702_);
v___x_1704_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__3));
v___x_1705_ = l_Lean_Option_toJson___at___00Lean_Json_toStructured_x3f___at___00Lean_Server_FileWorker_sendServerRequest___at___00Lean_Server_FileWorker_runRefreshTasks_spec__0_spec__1_spec__3(v_snd_1691_);
v___x_1706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1706_, 0, v___x_1704_);
lean_ctor_set(v___x_1706_, 1, v___x_1705_);
v___x_1707_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___closed__4));
v___x_1708_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1708_, 0, v_fst_1690_);
v___x_1709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1709_, 0, v___x_1707_);
lean_ctor_set(v___x_1709_, 1, v___x_1708_);
v___x_1710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1709_);
lean_ctor_set(v___x_1710_, 1, v___x_1685_);
v___x_1711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1711_, 0, v___x_1706_);
lean_ctor_set(v___x_1711_, 1, v___x_1710_);
v___x_1712_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1712_, 0, v___x_1703_);
lean_ctor_set(v___x_1712_, 1, v___x_1711_);
v___x_1713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1700_);
lean_ctor_set(v___x_1713_, 1, v___x_1712_);
lean_inc_ref(v___x_1670_);
v___x_1714_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1714_, 0, v___x_1670_);
lean_ctor_set(v___x_1714_, 1, v___x_1713_);
lean_inc_ref(v___x_1671_);
v___x_1715_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1671_);
lean_ctor_set(v___x_1715_, 1, v___x_1714_);
v___x_1716_ = lp_M202_M143_line(v___x_1696_, v___x_1715_);
lean_dec_ref_known(v___x_1715_, 2);
if (lean_obj_tag(v___x_1716_) == 0)
{
lean_dec_ref_known(v___x_1716_, 1);
v_as_x27_1672_ = v_tail_1681_;
v_b_1673_ = v___x_1686_;
goto _start;
}
else
{
lean_object* v_a_1718_; lean_object* v___x_1720_; uint8_t v_isShared_1721_; uint8_t v_isSharedCheck_1729_; 
lean_dec_ref(v___x_1671_);
lean_dec_ref(v___x_1670_);
lean_dec_ref(v_a_1669_);
v_a_1718_ = lean_ctor_get(v___x_1716_, 0);
v_isSharedCheck_1729_ = !lean_is_exclusive(v___x_1716_);
if (v_isSharedCheck_1729_ == 0)
{
v___x_1720_ = v___x_1716_;
v_isShared_1721_ = v_isSharedCheck_1729_;
goto v_resetjp_1719_;
}
else
{
lean_inc(v_a_1718_);
lean_dec(v___x_1716_);
v___x_1720_ = lean_box(0);
v_isShared_1721_ = v_isSharedCheck_1729_;
goto v_resetjp_1719_;
}
v_resetjp_1719_:
{
lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1727_; 
v___x_1722_ = lean_io_error_to_string(v_a_1718_);
v___x_1723_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1723_, 0, v___x_1722_);
v___x_1724_ = l_Lean_MessageData_ofFormat(v___x_1723_);
lean_inc(v_ref_1695_);
v___x_1725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1725_, 0, v_ref_1695_);
lean_ctor_set(v___x_1725_, 1, v___x_1724_);
if (v_isShared_1721_ == 0)
{
lean_ctor_set(v___x_1720_, 0, v___x_1725_);
v___x_1727_ = v___x_1720_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v___x_1725_);
v___x_1727_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
return v___x_1727_;
}
}
}
}
}
}
else
{
lean_object* v_a_1732_; lean_object* v___x_1734_; uint8_t v_isShared_1735_; uint8_t v_isSharedCheck_1739_; 
lean_dec_ref(v___x_1671_);
lean_dec_ref(v___x_1670_);
lean_dec_ref(v_a_1669_);
v_a_1732_ = lean_ctor_get(v___x_1688_, 0);
v_isSharedCheck_1739_ = !lean_is_exclusive(v___x_1688_);
if (v_isSharedCheck_1739_ == 0)
{
v___x_1734_ = v___x_1688_;
v_isShared_1735_ = v_isSharedCheck_1739_;
goto v_resetjp_1733_;
}
else
{
lean_inc(v_a_1732_);
lean_dec(v___x_1688_);
v___x_1734_ = lean_box(0);
v_isShared_1735_ = v_isSharedCheck_1739_;
goto v_resetjp_1733_;
}
v_resetjp_1733_:
{
lean_object* v___x_1737_; 
if (v_isShared_1735_ == 0)
{
v___x_1737_ = v___x_1734_;
goto v_reusejp_1736_;
}
else
{
lean_object* v_reuseFailAlloc_1738_; 
v_reuseFailAlloc_1738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1738_, 0, v_a_1732_);
v___x_1737_ = v_reuseFailAlloc_1738_;
goto v_reusejp_1736_;
}
v_reusejp_1736_:
{
return v___x_1737_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg___boxed(lean_object* v_a_1740_, lean_object* v___x_1741_, lean_object* v___x_1742_, lean_object* v_as_x27_1743_, lean_object* v_b_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
lean_object* v_res_1750_; 
v_res_1750_ = lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg(v_a_1740_, v___x_1741_, v___x_1742_, v_as_x27_1743_, v_b_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_);
lean_dec(v___y_1748_);
lean_dec_ref(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1745_);
lean_dec(v_as_x27_1743_);
return v_res_1750_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_filterMapTR_go___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__1(lean_object* v___x_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_){
_start:
{
if (lean_obj_tag(v_a_1753_) == 0)
{
lean_object* v___x_1755_; 
v___x_1755_ = lean_array_to_list(v_a_1754_);
return v___x_1755_;
}
else
{
lean_object* v_head_1756_; lean_object* v_tail_1757_; lean_object* v_fst_1758_; lean_object* v_snd_1759_; lean_object* v___x_1761_; uint8_t v_isShared_1762_; uint8_t v_isSharedCheck_1774_; 
v_head_1756_ = lean_ctor_get(v_a_1753_, 0);
lean_inc(v_head_1756_);
v_tail_1757_ = lean_ctor_get(v_a_1753_, 1);
lean_inc(v_tail_1757_);
lean_dec_ref_known(v_a_1753_, 2);
v_fst_1758_ = lean_ctor_get(v_head_1756_, 0);
v_snd_1759_ = lean_ctor_get(v_head_1756_, 1);
v_isSharedCheck_1774_ = !lean_is_exclusive(v_head_1756_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1761_ = v_head_1756_;
v_isShared_1762_ = v_isSharedCheck_1774_;
goto v_resetjp_1760_;
}
else
{
lean_inc(v_snd_1759_);
lean_inc(v_fst_1758_);
lean_dec(v_head_1756_);
v___x_1761_ = lean_box(0);
v_isShared_1762_ = v_isSharedCheck_1774_;
goto v_resetjp_1760_;
}
v_resetjp_1760_:
{
uint8_t v___x_1763_; 
v___x_1763_ = lean_nat_dec_eq(v___x_1752_, v_snd_1759_);
if (v___x_1763_ == 0)
{
lean_object* v_found_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1769_; 
v_found_1764_ = lean_ctor_get(v_fst_1758_, 5);
lean_inc_ref(v_found_1764_);
lean_dec(v_fst_1758_);
v___x_1765_ = ((lean_object*)(lp_M202_List_filterMapTR_go___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__1___closed__0));
v___x_1766_ = l_Nat_reprFast(v_snd_1759_);
v___x_1767_ = lean_string_append(v___x_1765_, v___x_1766_);
lean_dec_ref(v___x_1766_);
if (v_isShared_1762_ == 0)
{
lean_ctor_set(v___x_1761_, 1, v_found_1764_);
lean_ctor_set(v___x_1761_, 0, v___x_1767_);
v___x_1769_ = v___x_1761_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v___x_1767_);
lean_ctor_set(v_reuseFailAlloc_1772_, 1, v_found_1764_);
v___x_1769_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
lean_object* v___x_1770_; 
v___x_1770_ = lean_array_push(v_a_1754_, v___x_1769_);
v_a_1753_ = v_tail_1757_;
v_a_1754_ = v___x_1770_;
goto _start;
}
}
else
{
lean_del_object(v___x_1761_);
lean_dec(v_snd_1759_);
lean_dec(v_fst_1758_);
v_a_1753_ = v_tail_1757_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_List_filterMapTR_go___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__1___boxed(lean_object* v___x_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_){
_start:
{
lean_object* v_res_1778_; 
v_res_1778_ = lp_M202_List_filterMapTR_go___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__1(v___x_1775_, v_a_1776_, v_a_1777_);
lean_dec(v___x_1775_);
return v_res_1778_;
}
}
LEAN_EXPORT lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3(lean_object* v_key_1785_, lean_object* v_a_1786_, lean_object* v_as_1787_, size_t v_sz_1788_, size_t v_i_1789_, lean_object* v_b_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_){
_start:
{
uint8_t v___x_1798_; 
v___x_1798_ = lean_usize_dec_lt(v_i_1789_, v_sz_1788_);
if (v___x_1798_ == 0)
{
lean_object* v___x_1799_; 
lean_dec_ref(v_a_1786_);
v___x_1799_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1799_, 0, v_b_1790_);
return v___x_1799_;
}
else
{
lean_object* v_start_1800_; lean_object* v_stop_1801_; lean_object* v_step_1802_; uint8_t v___x_1803_; 
v_start_1800_ = lean_ctor_get(v_b_1790_, 0);
v_stop_1801_ = lean_ctor_get(v_b_1790_, 1);
v_step_1802_ = lean_ctor_get(v_b_1790_, 2);
v___x_1803_ = lean_nat_dec_lt(v_start_1800_, v_stop_1801_);
if (v___x_1803_ == 0)
{
lean_object* v___x_1804_; 
lean_dec_ref(v_a_1786_);
v___x_1804_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1804_, 0, v_b_1790_);
return v___x_1804_;
}
else
{
lean_object* v___x_1806_; uint8_t v_isShared_1807_; uint8_t v_isSharedCheck_1881_; 
lean_inc(v_step_1802_);
lean_inc(v_stop_1801_);
lean_inc(v_start_1800_);
v_isSharedCheck_1881_ = !lean_is_exclusive(v_b_1790_);
if (v_isSharedCheck_1881_ == 0)
{
lean_object* v_unused_1882_; lean_object* v_unused_1883_; lean_object* v_unused_1884_; 
v_unused_1882_ = lean_ctor_get(v_b_1790_, 2);
lean_dec(v_unused_1882_);
v_unused_1883_ = lean_ctor_get(v_b_1790_, 1);
lean_dec(v_unused_1883_);
v_unused_1884_ = lean_ctor_get(v_b_1790_, 0);
lean_dec(v_unused_1884_);
v___x_1806_ = v_b_1790_;
v_isShared_1807_ = v_isSharedCheck_1881_;
goto v_resetjp_1805_;
}
else
{
lean_dec(v_b_1790_);
v___x_1806_ = lean_box(0);
v_isShared_1807_ = v_isSharedCheck_1881_;
goto v_resetjp_1805_;
}
v_resetjp_1805_:
{
lean_object* v_a_1808_; lean_object* v_unknowns_1809_; lean_object* v_rows_1810_; lean_object* v_value_1811_; lean_object* v_found_1812_; lean_object* v_ref_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1817_; 
v_a_1808_ = lean_array_uget_borrowed(v_as_1787_, v_i_1789_);
v_unknowns_1809_ = lean_ctor_get(v_a_1808_, 2);
v_rows_1810_ = lean_ctor_get(v_a_1808_, 3);
v_value_1811_ = lean_ctor_get(v_a_1808_, 4);
v_found_1812_ = lean_ctor_get(v_a_1808_, 5);
v_ref_1813_ = lean_ctor_get(v___y_1795_, 2);
v___x_1814_ = lean_nat_add(v_start_1800_, v_step_1802_);
v___x_1815_ = lean_unsigned_to_nat(0u);
if (v_isShared_1807_ == 0)
{
lean_ctor_set(v___x_1806_, 0, v___x_1814_);
v___x_1817_ = v___x_1806_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1880_; 
v_reuseFailAlloc_1880_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1880_, 0, v___x_1814_);
lean_ctor_set(v_reuseFailAlloc_1880_, 1, v_stop_1801_);
lean_ctor_set(v_reuseFailAlloc_1880_, 2, v_step_1802_);
v___x_1817_ = v_reuseFailAlloc_1880_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; 
v___x_1818_ = ((lean_object*)(lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__0));
v___x_1819_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__1));
v___x_1820_ = l_Lean_TSyntax_getString(v_key_1785_);
v___x_1821_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1821_, 0, v___x_1820_);
v___x_1822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1822_, 0, v___x_1819_);
lean_ctor_set(v___x_1822_, 1, v___x_1821_);
v___x_1823_ = ((lean_object*)(lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__1));
lean_inc(v_start_1800_);
v___x_1824_ = l_Lean_JsonNumber_fromNat(v_start_1800_);
v___x_1825_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1825_, 0, v___x_1824_);
v___x_1826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1826_, 0, v___x_1823_);
lean_ctor_set(v___x_1826_, 1, v___x_1825_);
v___x_1827_ = ((lean_object*)(lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__2));
lean_inc(v_unknowns_1809_);
v___x_1828_ = l_Lean_JsonNumber_fromNat(v_unknowns_1809_);
v___x_1829_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1829_, 0, v___x_1828_);
v___x_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1830_, 0, v___x_1827_);
lean_ctor_set(v___x_1830_, 1, v___x_1829_);
v___x_1831_ = ((lean_object*)(lp_M202_M143_direct___closed__10));
v___x_1832_ = lean_box(0);
lean_inc(v_rows_1810_);
v___x_1833_ = lp_M202_List_mapTR_loop___at___00M143_direct_spec__2(v_rows_1810_, v___x_1832_);
v___x_1834_ = lean_array_mk(v___x_1833_);
v___x_1835_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1835_, 0, v___x_1834_);
v___x_1836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1836_, 0, v___x_1831_);
lean_ctor_set(v___x_1836_, 1, v___x_1835_);
v___x_1837_ = ((lean_object*)(lp_M202_M143_direct___closed__11));
lean_inc(v_value_1811_);
v___x_1838_ = l_Lean_Option_toJson___at___00Lean_Json_toStructured_x3f___at___00Lean_Server_FileWorker_sendServerRequest___at___00Lean_Server_FileWorker_runRefreshTasks_spec__0_spec__1_spec__3(v_value_1811_);
v___x_1839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1839_, 0, v___x_1837_);
lean_ctor_set(v___x_1839_, 1, v___x_1838_);
v___x_1840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1840_, 0, v___x_1839_);
lean_ctor_set(v___x_1840_, 1, v___x_1832_);
v___x_1841_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1841_, 0, v___x_1836_);
lean_ctor_set(v___x_1841_, 1, v___x_1840_);
v___x_1842_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1842_, 0, v___x_1830_);
lean_ctor_set(v___x_1842_, 1, v___x_1841_);
lean_inc_ref(v___x_1826_);
v___x_1843_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1843_, 0, v___x_1826_);
lean_ctor_set(v___x_1843_, 1, v___x_1842_);
lean_inc_ref(v___x_1822_);
v___x_1844_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1822_);
lean_ctor_set(v___x_1844_, 1, v___x_1843_);
v___x_1845_ = lp_M202_M143_line(v___x_1818_, v___x_1844_);
lean_dec_ref_known(v___x_1844_, 2);
if (lean_obj_tag(v___x_1845_) == 0)
{
lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; 
lean_dec_ref_known(v___x_1845_, 1);
v___x_1846_ = ((lean_object*)(lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__3));
lean_inc_ref_n(v_found_1812_, 2);
v___x_1847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1846_);
lean_ctor_set(v___x_1847_, 1, v_found_1812_);
v___x_1848_ = lp_M202_M143_changed(v_found_1812_);
v___x_1849_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1849_, 0, v___x_1847_);
lean_ctor_set(v___x_1849_, 1, v___x_1848_);
lean_inc_ref(v_a_1786_);
v___x_1850_ = lean_array_to_list(v_a_1786_);
v___x_1851_ = l_List_zipIdxTR___redArg(v___x_1850_, v___x_1815_);
v___x_1852_ = ((lean_object*)(lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___closed__4));
v___x_1853_ = lp_M202_List_filterMapTR_go___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__1(v_start_1800_, v___x_1851_, v___x_1852_);
lean_dec(v_start_1800_);
v___x_1854_ = l_List_appendTR___redArg(v___x_1849_, v___x_1853_);
v___x_1855_ = lean_box(0);
lean_inc(v_a_1808_);
v___x_1856_ = lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg(v_a_1808_, v___x_1826_, v___x_1822_, v___x_1854_, v___x_1855_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_);
lean_dec(v___x_1854_);
if (lean_obj_tag(v___x_1856_) == 0)
{
size_t v___x_1857_; size_t v___x_1858_; 
lean_dec_ref_known(v___x_1856_, 1);
v___x_1857_ = ((size_t)1ULL);
v___x_1858_ = lean_usize_add(v_i_1789_, v___x_1857_);
v_i_1789_ = v___x_1858_;
v_b_1790_ = v___x_1817_;
goto _start;
}
else
{
lean_object* v_a_1860_; lean_object* v___x_1862_; uint8_t v_isShared_1863_; uint8_t v_isSharedCheck_1867_; 
lean_dec_ref(v___x_1817_);
lean_dec_ref(v_a_1786_);
v_a_1860_ = lean_ctor_get(v___x_1856_, 0);
v_isSharedCheck_1867_ = !lean_is_exclusive(v___x_1856_);
if (v_isSharedCheck_1867_ == 0)
{
v___x_1862_ = v___x_1856_;
v_isShared_1863_ = v_isSharedCheck_1867_;
goto v_resetjp_1861_;
}
else
{
lean_inc(v_a_1860_);
lean_dec(v___x_1856_);
v___x_1862_ = lean_box(0);
v_isShared_1863_ = v_isSharedCheck_1867_;
goto v_resetjp_1861_;
}
v_resetjp_1861_:
{
lean_object* v___x_1865_; 
if (v_isShared_1863_ == 0)
{
v___x_1865_ = v___x_1862_;
goto v_reusejp_1864_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v_a_1860_);
v___x_1865_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1864_;
}
v_reusejp_1864_:
{
return v___x_1865_;
}
}
}
}
else
{
lean_object* v_a_1868_; lean_object* v___x_1870_; uint8_t v_isShared_1871_; uint8_t v_isSharedCheck_1879_; 
lean_dec_ref_known(v___x_1826_, 2);
lean_dec_ref_known(v___x_1822_, 2);
lean_dec_ref(v___x_1817_);
lean_dec(v_start_1800_);
lean_dec_ref(v_a_1786_);
v_a_1868_ = lean_ctor_get(v___x_1845_, 0);
v_isSharedCheck_1879_ = !lean_is_exclusive(v___x_1845_);
if (v_isSharedCheck_1879_ == 0)
{
v___x_1870_ = v___x_1845_;
v_isShared_1871_ = v_isSharedCheck_1879_;
goto v_resetjp_1869_;
}
else
{
lean_inc(v_a_1868_);
lean_dec(v___x_1845_);
v___x_1870_ = lean_box(0);
v_isShared_1871_ = v_isSharedCheck_1879_;
goto v_resetjp_1869_;
}
v_resetjp_1869_:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1877_; 
v___x_1872_ = lean_io_error_to_string(v_a_1868_);
v___x_1873_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1872_);
v___x_1874_ = l_Lean_MessageData_ofFormat(v___x_1873_);
lean_inc(v_ref_1813_);
v___x_1875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1875_, 0, v_ref_1813_);
lean_ctor_set(v___x_1875_, 1, v___x_1874_);
if (v_isShared_1871_ == 0)
{
lean_ctor_set(v___x_1870_, 0, v___x_1875_);
v___x_1877_ = v___x_1870_;
goto v_reusejp_1876_;
}
else
{
lean_object* v_reuseFailAlloc_1878_; 
v_reuseFailAlloc_1878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1878_, 0, v___x_1875_);
v___x_1877_ = v_reuseFailAlloc_1878_;
goto v_reusejp_1876_;
}
v_reusejp_1876_:
{
return v___x_1877_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3___boxed(lean_object* v_key_1885_, lean_object* v_a_1886_, lean_object* v_as_1887_, lean_object* v_sz_1888_, lean_object* v_i_1889_, lean_object* v_b_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_){
_start:
{
size_t v_sz_boxed_1898_; size_t v_i_boxed_1899_; lean_object* v_res_1900_; 
v_sz_boxed_1898_ = lean_unbox_usize(v_sz_1888_);
lean_dec(v_sz_1888_);
v_i_boxed_1899_ = lean_unbox_usize(v_i_1889_);
lean_dec(v_i_1889_);
v_res_1900_ = lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3(v_key_1885_, v_a_1886_, v_as_1887_, v_sz_boxed_1898_, v_i_boxed_1899_, v_b_1890_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_, v___y_1895_, v___y_1896_);
lean_dec(v___y_1896_);
lean_dec_ref(v___y_1895_);
lean_dec(v___y_1894_);
lean_dec_ref(v___y_1893_);
lean_dec(v___y_1892_);
lean_dec_ref(v___y_1891_);
lean_dec_ref(v_as_1887_);
lean_dec(v_key_1885_);
return v_res_1900_;
}
}
static lean_object* _init_lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1904_; lean_object* v___x_1905_; 
v___x_1904_ = ((lean_object*)(lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__1));
v___x_1905_ = l_Lean_stringToMessageData(v___x_1904_);
return v___x_1905_;
}
}
LEAN_EXPORT lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0(lean_object* v_as_1906_, size_t v_sz_1907_, size_t v_i_1908_, lean_object* v_b_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_){
_start:
{
lean_object* v_a_1918_; uint8_t v___x_1922_; 
v___x_1922_ = lean_usize_dec_lt(v_i_1908_, v_sz_1907_);
if (v___x_1922_ == 0)
{
lean_object* v___x_1923_; 
v___x_1923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1923_, 0, v_b_1909_);
return v___x_1923_;
}
else
{
lean_object* v___x_1924_; lean_object* v_a_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; 
v___x_1924_ = lean_unsigned_to_nat(1u);
v_a_1925_ = lean_array_uget_borrowed(v_as_1906_, v_i_1908_);
v___x_1926_ = lp_KicsLean_Cleap_Bridge_NegTableGen_showCmd;
lean_inc(v_a_1925_);
v___x_1927_ = lp_KicsLean_Cleap_Bridge_NegShow_ask(v_a_1925_, v___x_1926_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_);
if (lean_obj_tag(v___x_1927_) == 0)
{
lean_object* v_a_1928_; lean_object* v___x_1929_; 
v_a_1928_ = lean_ctor_get(v___x_1927_, 0);
lean_inc_n(v_a_1928_, 2);
lean_dec_ref_known(v___x_1927_, 1);
v___x_1929_ = lp_KicsLean_Cleap_Bridge_NegFind_Target_of(v_a_1928_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_);
if (lean_obj_tag(v___x_1929_) == 0)
{
lean_object* v_a_1930_; lean_object* v___x_1931_; 
v_a_1930_ = lean_ctor_get(v___x_1929_, 0);
lean_inc_n(v_a_1930_, 2);
lean_dec_ref_known(v___x_1929_, 1);
v___x_1931_ = lp_KicsLean_Cleap_Bridge_NegFind_Target_known(v_a_1930_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_);
if (lean_obj_tag(v___x_1931_) == 0)
{
lean_object* v_a_1932_; lean_object* v___x_1933_; 
v_a_1932_ = lean_ctor_get(v___x_1931_, 0);
lean_inc_n(v_a_1932_, 2);
lean_dec_ref_known(v___x_1931_, 1);
lean_inc(v_a_1930_);
v___x_1933_ = lp_M202_M143_system(v_a_1930_, v_a_1932_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_);
if (lean_obj_tag(v___x_1933_) == 0)
{
lean_object* v_a_1934_; lean_object* v_snd_1935_; lean_object* v_fst_1936_; lean_object* v_fst_1937_; lean_object* v_snd_1938_; lean_object* v___x_1940_; uint8_t v_isShared_1941_; uint8_t v_isSharedCheck_1972_; 
v_a_1934_ = lean_ctor_get(v___x_1933_, 0);
lean_inc(v_a_1934_);
lean_dec_ref_known(v___x_1933_, 1);
v_snd_1935_ = lean_ctor_get(v_a_1934_, 1);
lean_inc(v_snd_1935_);
v_fst_1936_ = lean_ctor_get(v_a_1934_, 0);
lean_inc(v_fst_1936_);
lean_dec(v_a_1934_);
v_fst_1937_ = lean_ctor_get(v_snd_1935_, 0);
v_snd_1938_ = lean_ctor_get(v_snd_1935_, 1);
v_isSharedCheck_1972_ = !lean_is_exclusive(v_snd_1935_);
if (v_isSharedCheck_1972_ == 0)
{
v___x_1940_ = v_snd_1935_;
v_isShared_1941_ = v_isSharedCheck_1972_;
goto v_resetjp_1939_;
}
else
{
lean_inc(v_snd_1938_);
lean_inc(v_fst_1937_);
lean_dec(v_snd_1935_);
v___x_1940_ = lean_box(0);
v_isShared_1941_ = v_isSharedCheck_1972_;
goto v_resetjp_1939_;
}
v_resetjp_1939_:
{
lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; 
v___x_1942_ = ((lean_object*)(lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__0));
v___x_1943_ = lp_KicsLean_Cleap_Bridge_NegFind_limits;
v___x_1944_ = lean_alloc_closure((void*)(lp_KicsLean_Cleap_Bridge_M143Sums_sum___boxed), 8, 3);
lean_closure_set(v___x_1944_, 0, v_a_1928_);
lean_closure_set(v___x_1944_, 1, v___x_1942_);
lean_closure_set(v___x_1944_, 2, v___x_1943_);
v___x_1945_ = lp_M202_M143_fresh___redArg(v___x_1924_, v___x_1944_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_);
if (lean_obj_tag(v___x_1945_) == 0)
{
lean_object* v_a_1946_; 
v_a_1946_ = lean_ctor_get(v___x_1945_, 0);
lean_inc(v_a_1946_);
lean_dec_ref_known(v___x_1945_, 1);
if (lean_obj_tag(v_a_1946_) == 0)
{
lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1950_; 
lean_dec_ref_known(v_a_1946_, 1);
lean_dec(v_snd_1938_);
lean_dec(v_fst_1937_);
lean_dec(v_fst_1936_);
lean_dec(v_a_1932_);
lean_dec(v_a_1930_);
v___x_1947_ = lean_obj_once(&lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__2, &lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__2_once, _init_lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___closed__2);
lean_inc(v_a_1925_);
v___x_1948_ = l_Lean_MessageData_ofSyntax(v_a_1925_);
if (v_isShared_1941_ == 0)
{
lean_ctor_set_tag(v___x_1940_, 7);
lean_ctor_set(v___x_1940_, 1, v___x_1948_);
lean_ctor_set(v___x_1940_, 0, v___x_1947_);
v___x_1950_ = v___x_1940_;
goto v_reusejp_1949_;
}
else
{
lean_object* v_reuseFailAlloc_1960_; 
v_reuseFailAlloc_1960_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1960_, 0, v___x_1947_);
lean_ctor_set(v_reuseFailAlloc_1960_, 1, v___x_1948_);
v___x_1950_ = v_reuseFailAlloc_1960_;
goto v_reusejp_1949_;
}
v_reusejp_1949_:
{
lean_object* v___x_1951_; 
v___x_1951_ = l_Lean_throwError___at___00Lean_Widget_elabShowPanelWidgetsCmd_spec__6___redArg(v___x_1950_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_);
if (lean_obj_tag(v___x_1951_) == 0)
{
lean_dec_ref_known(v___x_1951_, 1);
v_a_1918_ = v_b_1909_;
goto v___jp_1917_;
}
else
{
lean_object* v_a_1952_; lean_object* v___x_1954_; uint8_t v_isShared_1955_; uint8_t v_isSharedCheck_1959_; 
lean_dec_ref(v_b_1909_);
v_a_1952_ = lean_ctor_get(v___x_1951_, 0);
v_isSharedCheck_1959_ = !lean_is_exclusive(v___x_1951_);
if (v_isSharedCheck_1959_ == 0)
{
v___x_1954_ = v___x_1951_;
v_isShared_1955_ = v_isSharedCheck_1959_;
goto v_resetjp_1953_;
}
else
{
lean_inc(v_a_1952_);
lean_dec(v___x_1951_);
v___x_1954_ = lean_box(0);
v_isShared_1955_ = v_isSharedCheck_1959_;
goto v_resetjp_1953_;
}
v_resetjp_1953_:
{
lean_object* v___x_1957_; 
if (v_isShared_1955_ == 0)
{
v___x_1957_ = v___x_1954_;
goto v_reusejp_1956_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v_a_1952_);
v___x_1957_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1956_;
}
v_reusejp_1956_:
{
return v___x_1957_;
}
}
}
}
}
else
{
lean_object* v_a_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; 
lean_del_object(v___x_1940_);
v_a_1961_ = lean_ctor_get(v_a_1946_, 0);
lean_inc(v_a_1961_);
lean_dec_ref_known(v_a_1946_, 1);
v___x_1962_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1962_, 0, v_a_1930_);
lean_ctor_set(v___x_1962_, 1, v_a_1932_);
lean_ctor_set(v___x_1962_, 2, v_fst_1936_);
lean_ctor_set(v___x_1962_, 3, v_fst_1937_);
lean_ctor_set(v___x_1962_, 4, v_snd_1938_);
lean_ctor_set(v___x_1962_, 5, v_a_1961_);
v___x_1963_ = lean_array_push(v_b_1909_, v___x_1962_);
v_a_1918_ = v___x_1963_;
goto v___jp_1917_;
}
}
else
{
lean_object* v_a_1964_; lean_object* v___x_1966_; uint8_t v_isShared_1967_; uint8_t v_isSharedCheck_1971_; 
lean_del_object(v___x_1940_);
lean_dec(v_snd_1938_);
lean_dec(v_fst_1937_);
lean_dec(v_fst_1936_);
lean_dec(v_a_1932_);
lean_dec(v_a_1930_);
lean_dec_ref(v_b_1909_);
v_a_1964_ = lean_ctor_get(v___x_1945_, 0);
v_isSharedCheck_1971_ = !lean_is_exclusive(v___x_1945_);
if (v_isSharedCheck_1971_ == 0)
{
v___x_1966_ = v___x_1945_;
v_isShared_1967_ = v_isSharedCheck_1971_;
goto v_resetjp_1965_;
}
else
{
lean_inc(v_a_1964_);
lean_dec(v___x_1945_);
v___x_1966_ = lean_box(0);
v_isShared_1967_ = v_isSharedCheck_1971_;
goto v_resetjp_1965_;
}
v_resetjp_1965_:
{
lean_object* v___x_1969_; 
if (v_isShared_1967_ == 0)
{
v___x_1969_ = v___x_1966_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v_a_1964_);
v___x_1969_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
return v___x_1969_;
}
}
}
}
}
else
{
lean_object* v_a_1973_; lean_object* v___x_1975_; uint8_t v_isShared_1976_; uint8_t v_isSharedCheck_1980_; 
lean_dec(v_a_1932_);
lean_dec(v_a_1930_);
lean_dec(v_a_1928_);
lean_dec_ref(v_b_1909_);
v_a_1973_ = lean_ctor_get(v___x_1933_, 0);
v_isSharedCheck_1980_ = !lean_is_exclusive(v___x_1933_);
if (v_isSharedCheck_1980_ == 0)
{
v___x_1975_ = v___x_1933_;
v_isShared_1976_ = v_isSharedCheck_1980_;
goto v_resetjp_1974_;
}
else
{
lean_inc(v_a_1973_);
lean_dec(v___x_1933_);
v___x_1975_ = lean_box(0);
v_isShared_1976_ = v_isSharedCheck_1980_;
goto v_resetjp_1974_;
}
v_resetjp_1974_:
{
lean_object* v___x_1978_; 
if (v_isShared_1976_ == 0)
{
v___x_1978_ = v___x_1975_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1979_; 
v_reuseFailAlloc_1979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1979_, 0, v_a_1973_);
v___x_1978_ = v_reuseFailAlloc_1979_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
return v___x_1978_;
}
}
}
}
else
{
lean_object* v_a_1981_; lean_object* v___x_1983_; uint8_t v_isShared_1984_; uint8_t v_isSharedCheck_1988_; 
lean_dec(v_a_1930_);
lean_dec(v_a_1928_);
lean_dec_ref(v_b_1909_);
v_a_1981_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_1988_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_1988_ == 0)
{
v___x_1983_ = v___x_1931_;
v_isShared_1984_ = v_isSharedCheck_1988_;
goto v_resetjp_1982_;
}
else
{
lean_inc(v_a_1981_);
lean_dec(v___x_1931_);
v___x_1983_ = lean_box(0);
v_isShared_1984_ = v_isSharedCheck_1988_;
goto v_resetjp_1982_;
}
v_resetjp_1982_:
{
lean_object* v___x_1986_; 
if (v_isShared_1984_ == 0)
{
v___x_1986_ = v___x_1983_;
goto v_reusejp_1985_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v_a_1981_);
v___x_1986_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1985_;
}
v_reusejp_1985_:
{
return v___x_1986_;
}
}
}
}
else
{
lean_object* v_a_1989_; lean_object* v___x_1991_; uint8_t v_isShared_1992_; uint8_t v_isSharedCheck_1996_; 
lean_dec(v_a_1928_);
lean_dec_ref(v_b_1909_);
v_a_1989_ = lean_ctor_get(v___x_1929_, 0);
v_isSharedCheck_1996_ = !lean_is_exclusive(v___x_1929_);
if (v_isSharedCheck_1996_ == 0)
{
v___x_1991_ = v___x_1929_;
v_isShared_1992_ = v_isSharedCheck_1996_;
goto v_resetjp_1990_;
}
else
{
lean_inc(v_a_1989_);
lean_dec(v___x_1929_);
v___x_1991_ = lean_box(0);
v_isShared_1992_ = v_isSharedCheck_1996_;
goto v_resetjp_1990_;
}
v_resetjp_1990_:
{
lean_object* v___x_1994_; 
if (v_isShared_1992_ == 0)
{
v___x_1994_ = v___x_1991_;
goto v_reusejp_1993_;
}
else
{
lean_object* v_reuseFailAlloc_1995_; 
v_reuseFailAlloc_1995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1995_, 0, v_a_1989_);
v___x_1994_ = v_reuseFailAlloc_1995_;
goto v_reusejp_1993_;
}
v_reusejp_1993_:
{
return v___x_1994_;
}
}
}
}
else
{
lean_object* v_a_1997_; lean_object* v___x_1999_; uint8_t v_isShared_2000_; uint8_t v_isSharedCheck_2004_; 
lean_dec_ref(v_b_1909_);
v_a_1997_ = lean_ctor_get(v___x_1927_, 0);
v_isSharedCheck_2004_ = !lean_is_exclusive(v___x_1927_);
if (v_isSharedCheck_2004_ == 0)
{
v___x_1999_ = v___x_1927_;
v_isShared_2000_ = v_isSharedCheck_2004_;
goto v_resetjp_1998_;
}
else
{
lean_inc(v_a_1997_);
lean_dec(v___x_1927_);
v___x_1999_ = lean_box(0);
v_isShared_2000_ = v_isSharedCheck_2004_;
goto v_resetjp_1998_;
}
v_resetjp_1998_:
{
lean_object* v___x_2002_; 
if (v_isShared_2000_ == 0)
{
v___x_2002_ = v___x_1999_;
goto v_reusejp_2001_;
}
else
{
lean_object* v_reuseFailAlloc_2003_; 
v_reuseFailAlloc_2003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2003_, 0, v_a_1997_);
v___x_2002_ = v_reuseFailAlloc_2003_;
goto v_reusejp_2001_;
}
v_reusejp_2001_:
{
return v___x_2002_;
}
}
}
}
v___jp_1917_:
{
size_t v___x_1919_; size_t v___x_1920_; 
v___x_1919_ = ((size_t)1ULL);
v___x_1920_ = lean_usize_add(v_i_1908_, v___x_1919_);
v_i_1908_ = v___x_1920_;
v_b_1909_ = v_a_1918_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0___boxed(lean_object* v_as_2005_, lean_object* v_sz_2006_, lean_object* v_i_2007_, lean_object* v_b_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_){
_start:
{
size_t v_sz_boxed_2016_; size_t v_i_boxed_2017_; lean_object* v_res_2018_; 
v_sz_boxed_2016_ = lean_unbox_usize(v_sz_2006_);
lean_dec(v_sz_2006_);
v_i_boxed_2017_ = lean_unbox_usize(v_i_2007_);
lean_dec(v_i_2007_);
v_res_2018_ = lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0(v_as_2005_, v_sz_boxed_2016_, v_i_boxed_2017_, v_b_2008_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_, v___y_2013_, v___y_2014_);
lean_dec(v___y_2014_);
lean_dec_ref(v___y_2013_);
lean_dec(v___y_2012_);
lean_dec_ref(v___y_2011_);
lean_dec(v___y_2010_);
lean_dec_ref(v___y_2009_);
lean_dec_ref(v_as_2005_);
return v_res_2018_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___lam__0(lean_object* v___x_2019_, size_t v_sz_2020_, size_t v___x_2021_, lean_object* v_subjects_2022_, lean_object* v___x_2023_, lean_object* v___x_2024_, lean_object* v_key_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_){
_start:
{
lean_object* v___x_2033_; 
v___x_2033_ = lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__0(v___x_2019_, v_sz_2020_, v___x_2021_, v_subjects_2022_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_);
if (lean_obj_tag(v___x_2033_) == 0)
{
lean_object* v_a_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; size_t v_sz_2037_; lean_object* v___x_2038_; 
v_a_2034_ = lean_ctor_get(v___x_2033_, 0);
lean_inc_n(v_a_2034_, 2);
lean_dec_ref_known(v___x_2033_, 1);
v___x_2035_ = lean_array_get_size(v_a_2034_);
v___x_2036_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2036_, 0, v___x_2023_);
lean_ctor_set(v___x_2036_, 1, v___x_2035_);
lean_ctor_set(v___x_2036_, 2, v___x_2024_);
v_sz_2037_ = lean_array_size(v_a_2034_);
v___x_2038_ = lp_M202___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__3(v_key_2025_, v_a_2034_, v_a_2034_, v_sz_2037_, v___x_2021_, v___x_2036_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_);
lean_dec(v_a_2034_);
if (lean_obj_tag(v___x_2038_) == 0)
{
lean_object* v___x_2040_; uint8_t v_isShared_2041_; uint8_t v_isSharedCheck_2046_; 
v_isSharedCheck_2046_ = !lean_is_exclusive(v___x_2038_);
if (v_isSharedCheck_2046_ == 0)
{
lean_object* v_unused_2047_; 
v_unused_2047_ = lean_ctor_get(v___x_2038_, 0);
lean_dec(v_unused_2047_);
v___x_2040_ = v___x_2038_;
v_isShared_2041_ = v_isSharedCheck_2046_;
goto v_resetjp_2039_;
}
else
{
lean_dec(v___x_2038_);
v___x_2040_ = lean_box(0);
v_isShared_2041_ = v_isSharedCheck_2046_;
goto v_resetjp_2039_;
}
v_resetjp_2039_:
{
lean_object* v___x_2042_; lean_object* v___x_2044_; 
v___x_2042_ = lean_box(0);
if (v_isShared_2041_ == 0)
{
lean_ctor_set(v___x_2040_, 0, v___x_2042_);
v___x_2044_ = v___x_2040_;
goto v_reusejp_2043_;
}
else
{
lean_object* v_reuseFailAlloc_2045_; 
v_reuseFailAlloc_2045_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2045_, 0, v___x_2042_);
v___x_2044_ = v_reuseFailAlloc_2045_;
goto v_reusejp_2043_;
}
v_reusejp_2043_:
{
return v___x_2044_;
}
}
}
else
{
lean_object* v_a_2048_; lean_object* v___x_2050_; uint8_t v_isShared_2051_; uint8_t v_isSharedCheck_2055_; 
v_a_2048_ = lean_ctor_get(v___x_2038_, 0);
v_isSharedCheck_2055_ = !lean_is_exclusive(v___x_2038_);
if (v_isSharedCheck_2055_ == 0)
{
v___x_2050_ = v___x_2038_;
v_isShared_2051_ = v_isSharedCheck_2055_;
goto v_resetjp_2049_;
}
else
{
lean_inc(v_a_2048_);
lean_dec(v___x_2038_);
v___x_2050_ = lean_box(0);
v_isShared_2051_ = v_isSharedCheck_2055_;
goto v_resetjp_2049_;
}
v_resetjp_2049_:
{
lean_object* v___x_2053_; 
if (v_isShared_2051_ == 0)
{
v___x_2053_ = v___x_2050_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2054_; 
v_reuseFailAlloc_2054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2054_, 0, v_a_2048_);
v___x_2053_ = v_reuseFailAlloc_2054_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
return v___x_2053_;
}
}
}
}
else
{
lean_object* v_a_2056_; lean_object* v___x_2058_; uint8_t v_isShared_2059_; uint8_t v_isSharedCheck_2063_; 
lean_dec(v___x_2024_);
lean_dec(v___x_2023_);
v_a_2056_ = lean_ctor_get(v___x_2033_, 0);
v_isSharedCheck_2063_ = !lean_is_exclusive(v___x_2033_);
if (v_isSharedCheck_2063_ == 0)
{
v___x_2058_ = v___x_2033_;
v_isShared_2059_ = v_isSharedCheck_2063_;
goto v_resetjp_2057_;
}
else
{
lean_inc(v_a_2056_);
lean_dec(v___x_2033_);
v___x_2058_ = lean_box(0);
v_isShared_2059_ = v_isSharedCheck_2063_;
goto v_resetjp_2057_;
}
v_resetjp_2057_:
{
lean_object* v___x_2061_; 
if (v_isShared_2059_ == 0)
{
v___x_2061_ = v___x_2058_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v_a_2056_);
v___x_2061_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
return v___x_2061_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___lam__0___boxed(lean_object* v___x_2064_, lean_object* v_sz_2065_, lean_object* v___x_2066_, lean_object* v_subjects_2067_, lean_object* v___x_2068_, lean_object* v___x_2069_, lean_object* v_key_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_){
_start:
{
size_t v_sz_boxed_2078_; size_t v___x_7390__boxed_2079_; lean_object* v_res_2080_; 
v_sz_boxed_2078_ = lean_unbox_usize(v_sz_2065_);
lean_dec(v_sz_2065_);
v___x_7390__boxed_2079_ = lean_unbox_usize(v___x_2066_);
lean_dec(v___x_2066_);
v_res_2080_ = lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___lam__0(v___x_2064_, v_sz_boxed_2078_, v___x_7390__boxed_2079_, v_subjects_2067_, v___x_2068_, v___x_2069_, v_key_2070_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_);
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2075_);
lean_dec(v___y_2074_);
lean_dec_ref(v___y_2073_);
lean_dec(v___y_2072_);
lean_dec_ref(v___y_2071_);
lean_dec(v_key_2070_);
lean_dec_ref(v___x_2064_);
return v_res_2080_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1(lean_object* v_x_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_){
_start:
{
lean_object* v___x_2089_; uint8_t v___x_2090_; 
v___x_2089_ = ((lean_object*)(lp_M202_M143_commandM143__judge___x5b___x2c_x2c_x5d___closed__1));
lean_inc(v_x_2085_);
v___x_2090_ = l_Lean_Syntax_isOfKind(v_x_2085_, v___x_2089_);
if (v___x_2090_ == 0)
{
lean_object* v___x_2091_; 
lean_dec(v_x_2085_);
v___x_2091_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabStoreTraceAs_spec__0___redArg();
return v___x_2091_;
}
else
{
lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v_key_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v_es_2097_; lean_object* v_subjects_2098_; lean_object* v___x_2099_; size_t v_sz_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___f_2103_; lean_object* v___x_2104_; 
v___x_2092_ = lean_unsigned_to_nat(0u);
v___x_2093_ = lean_unsigned_to_nat(1u);
v_key_2094_ = l_Lean_Syntax_getArg(v_x_2085_, v___x_2093_);
v___x_2095_ = lean_unsigned_to_nat(3u);
v___x_2096_ = l_Lean_Syntax_getArg(v_x_2085_, v___x_2095_);
lean_dec(v_x_2085_);
v_es_2097_ = l_Lean_Syntax_getArgs(v___x_2096_);
lean_dec(v___x_2096_);
v_subjects_2098_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___closed__0));
v___x_2099_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_es_2097_);
lean_dec_ref(v_es_2097_);
v_sz_2100_ = lean_array_size(v___x_2099_);
v___x_2101_ = lean_box_usize(v_sz_2100_);
v___x_2102_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___boxed__const__1));
v___f_2103_ = lean_alloc_closure((void*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___lam__0___boxed), 14, 7);
lean_closure_set(v___f_2103_, 0, v___x_2099_);
lean_closure_set(v___f_2103_, 1, v___x_2101_);
lean_closure_set(v___f_2103_, 2, v___x_2102_);
lean_closure_set(v___f_2103_, 3, v_subjects_2098_);
lean_closure_set(v___f_2103_, 4, v___x_2092_);
lean_closure_set(v___f_2103_, 5, v___x_2093_);
lean_closure_set(v___f_2103_, 6, v_key_2094_);
v___x_2104_ = lp_M202_M143_asCommand(v___f_2103_, v_a_2086_, v_a_2087_);
return v___x_2104_;
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1___boxed(lean_object* v_x_2105_, lean_object* v_a_2106_, lean_object* v_a_2107_, lean_object* v_a_2108_){
_start:
{
lean_object* v_res_2109_; 
v_res_2109_ = lp_M202_M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1(v_x_2105_, v_a_2106_, v_a_2107_);
lean_dec(v_a_2107_);
lean_dec_ref(v_a_2106_);
return v_res_2109_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2(lean_object* v_a_2110_, lean_object* v___x_2111_, lean_object* v___x_2112_, lean_object* v_as_2113_, lean_object* v_as_x27_2114_, lean_object* v_b_2115_, lean_object* v_a_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_){
_start:
{
lean_object* v___x_2124_; 
v___x_2124_ = lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___redArg(v_a_2110_, v___x_2111_, v___x_2112_, v_as_x27_2114_, v_b_2115_, v___y_2119_, v___y_2120_, v___y_2121_, v___y_2122_);
return v___x_2124_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2___boxed(lean_object* v_a_2125_, lean_object* v___x_2126_, lean_object* v___x_2127_, lean_object* v_as_2128_, lean_object* v_as_x27_2129_, lean_object* v_b_2130_, lean_object* v_a_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_){
_start:
{
lean_object* v_res_2139_; 
v_res_2139_ = lp_M202_List_forIn_x27_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__judge___x5b___x2c_x2c_x5d__1_spec__2(v_a_2125_, v___x_2126_, v___x_2127_, v_as_2128_, v_as_x27_2129_, v_b_2130_, v_a_2131_, v___y_2132_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_, v___y_2137_);
lean_dec(v___y_2137_);
lean_dec_ref(v___y_2136_);
lean_dec(v___y_2135_);
lean_dec_ref(v___y_2134_);
lean_dec(v___y_2133_);
lean_dec_ref(v___y_2132_);
lean_dec(v_as_x27_2129_);
lean_dec(v_as_2128_);
return v_res_2139_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___redArg(uint8_t v___x_2167_, lean_object* v_x_2168_, lean_object* v_x_2169_){
_start:
{
if (lean_obj_tag(v_x_2168_) == 0)
{
lean_object* v___x_2171_; lean_object* v___x_2172_; 
v___x_2171_ = l_List_reverse___redArg(v_x_2169_);
v___x_2172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2172_, 0, v___x_2171_);
return v___x_2172_;
}
else
{
lean_object* v_head_2173_; lean_object* v_tail_2174_; lean_object* v___x_2176_; uint8_t v_isShared_2177_; uint8_t v_isSharedCheck_2198_; 
v_head_2173_ = lean_ctor_get(v_x_2168_, 0);
v_tail_2174_ = lean_ctor_get(v_x_2168_, 1);
v_isSharedCheck_2198_ = !lean_is_exclusive(v_x_2168_);
if (v_isSharedCheck_2198_ == 0)
{
v___x_2176_ = v_x_2168_;
v_isShared_2177_ = v_isSharedCheck_2198_;
goto v_resetjp_2175_;
}
else
{
lean_inc(v_tail_2174_);
lean_inc(v_head_2173_);
lean_dec(v_x_2168_);
v___x_2176_ = lean_box(0);
v_isShared_2177_ = v_isSharedCheck_2198_;
goto v_resetjp_2175_;
}
v_resetjp_2175_:
{
uint8_t v_severity_2178_; lean_object* v_data_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; uint8_t v___y_2184_; 
v_severity_2178_ = lean_ctor_get_uint8(v_head_2173_, sizeof(void*)*5 + 1);
v_data_2179_ = lean_ctor_get(v_head_2173_, 4);
lean_inc(v_data_2179_);
lean_dec(v_head_2173_);
v___x_2180_ = l_Lean_MessageData_toString(v_data_2179_);
v___x_2181_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2181_, 0, v___x_2180_);
v___x_2182_ = ((lean_object*)(lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___redArg___closed__0));
if (v_severity_2178_ == 2)
{
v___y_2184_ = v___x_2167_;
goto v___jp_2183_;
}
else
{
uint8_t v___x_2197_; 
v___x_2197_ = 0;
v___y_2184_ = v___x_2197_;
goto v___jp_2183_;
}
v___jp_2183_:
{
lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2191_; 
v___x_2185_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2185_, 0, v___y_2184_);
v___x_2186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2186_, 0, v___x_2182_);
lean_ctor_set(v___x_2186_, 1, v___x_2185_);
v___x_2187_ = ((lean_object*)(lp_M202_M143_replied___closed__5));
v___x_2188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2188_, 0, v___x_2187_);
lean_ctor_set(v___x_2188_, 1, v___x_2181_);
v___x_2189_ = lean_box(0);
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 1, v___x_2189_);
lean_ctor_set(v___x_2176_, 0, v___x_2188_);
v___x_2191_ = v___x_2176_;
goto v_reusejp_2190_;
}
else
{
lean_object* v_reuseFailAlloc_2196_; 
v_reuseFailAlloc_2196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2196_, 0, v___x_2188_);
lean_ctor_set(v_reuseFailAlloc_2196_, 1, v___x_2189_);
v___x_2191_ = v_reuseFailAlloc_2196_;
goto v_reusejp_2190_;
}
v_reusejp_2190_:
{
lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; 
v___x_2192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2192_, 0, v___x_2186_);
lean_ctor_set(v___x_2192_, 1, v___x_2191_);
v___x_2193_ = l_Lean_Json_mkObj(v___x_2192_);
lean_dec_ref_known(v___x_2192_, 2);
v___x_2194_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2194_, 0, v___x_2193_);
lean_ctor_set(v___x_2194_, 1, v_x_2169_);
v_x_2168_ = v_tail_2174_;
v_x_2169_ = v___x_2194_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___redArg___boxed(lean_object* v___x_2199_, lean_object* v_x_2200_, lean_object* v_x_2201_, lean_object* v___y_2202_){
_start:
{
uint8_t v___x_4422__boxed_2203_; lean_object* v_res_2204_; 
v___x_4422__boxed_2203_ = lean_unbox(v___x_2199_);
v_res_2204_ = lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___redArg(v___x_4422__boxed_2203_, v_x_2200_, v_x_2201_);
return v_res_2204_;
}
}
static lean_object* _init_lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__0(void){
_start:
{
lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; 
v___x_2205_ = lean_unsigned_to_nat(32u);
v___x_2206_ = lean_mk_empty_array_with_capacity(v___x_2205_);
v___x_2207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2207_, 0, v___x_2206_);
return v___x_2207_;
}
}
static lean_object* _init_lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__1(void){
_start:
{
size_t v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; 
v___x_2208_ = ((size_t)5ULL);
v___x_2209_ = lean_unsigned_to_nat(0u);
v___x_2210_ = lean_unsigned_to_nat(32u);
v___x_2211_ = lean_mk_empty_array_with_capacity(v___x_2210_);
v___x_2212_ = lean_obj_once(&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__0, &lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__0_once, _init_lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__0);
v___x_2213_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2213_, 0, v___x_2212_);
lean_ctor_set(v___x_2213_, 1, v___x_2211_);
lean_ctor_set(v___x_2213_, 2, v___x_2209_);
lean_ctor_set(v___x_2213_, 3, v___x_2209_);
lean_ctor_set_usize(v___x_2213_, 4, v___x_2208_);
return v___x_2213_;
}
}
static lean_object* _init_lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__2(void){
_start:
{
lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2214_ = lean_box(1);
v___x_2215_ = lean_obj_once(&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__1, &lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__1_once, _init_lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__1);
v___x_2216_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2215_);
lean_ctor_set(v___x_2216_, 1, v___x_2215_);
lean_ctor_set(v___x_2216_, 2, v___x_2214_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1(lean_object* v_x_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_){
_start:
{
lean_object* v___x_2224_; uint8_t v___x_2225_; 
v___x_2224_ = ((lean_object*)(lp_M202_M143_commandM143__time_____00__closed__1));
lean_inc(v_x_2220_);
v___x_2225_ = l_Lean_Syntax_isOfKind(v_x_2220_, v___x_2224_);
if (v___x_2225_ == 0)
{
lean_object* v___x_2226_; 
lean_dec(v_x_2220_);
v___x_2226_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabStoreTraceAs_spec__0___redArg();
return v___x_2226_;
}
else
{
lean_object* v___x_2227_; lean_object* v_key_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v_messages_2232_; lean_object* v___x_2233_; lean_object* v_env_2234_; lean_object* v_scopes_2235_; lean_object* v_usedQuotCtxts_2236_; lean_object* v_nextMacroScope_2237_; lean_object* v_maxRecDepth_2238_; lean_object* v_ngen_2239_; lean_object* v_auxDeclNGen_2240_; lean_object* v_infoState_2241_; lean_object* v_traceState_2242_; lean_object* v_snapshotTasks_2243_; lean_object* v_prevLinterStates_2244_; lean_object* v_codeQualityEntryTasks_2245_; lean_object* v___x_2247_; uint8_t v_isShared_2248_; uint8_t v_isSharedCheck_2348_; 
v___x_2227_ = lean_unsigned_to_nat(1u);
v_key_2228_ = l_Lean_Syntax_getArg(v_x_2220_, v___x_2227_);
v___x_2229_ = lean_unsigned_to_nat(2u);
v___x_2230_ = l_Lean_Syntax_getArg(v_x_2220_, v___x_2229_);
lean_dec(v_x_2220_);
v___x_2231_ = lean_st_ref_get(v_a_2222_);
v_messages_2232_ = lean_ctor_get(v___x_2231_, 1);
lean_inc_ref(v_messages_2232_);
lean_dec(v___x_2231_);
v___x_2233_ = lean_st_ref_take(v_a_2222_);
v_env_2234_ = lean_ctor_get(v___x_2233_, 0);
v_scopes_2235_ = lean_ctor_get(v___x_2233_, 2);
v_usedQuotCtxts_2236_ = lean_ctor_get(v___x_2233_, 3);
v_nextMacroScope_2237_ = lean_ctor_get(v___x_2233_, 4);
v_maxRecDepth_2238_ = lean_ctor_get(v___x_2233_, 5);
v_ngen_2239_ = lean_ctor_get(v___x_2233_, 6);
v_auxDeclNGen_2240_ = lean_ctor_get(v___x_2233_, 7);
v_infoState_2241_ = lean_ctor_get(v___x_2233_, 8);
v_traceState_2242_ = lean_ctor_get(v___x_2233_, 9);
v_snapshotTasks_2243_ = lean_ctor_get(v___x_2233_, 10);
v_prevLinterStates_2244_ = lean_ctor_get(v___x_2233_, 11);
v_codeQualityEntryTasks_2245_ = lean_ctor_get(v___x_2233_, 12);
v_isSharedCheck_2348_ = !lean_is_exclusive(v___x_2233_);
if (v_isSharedCheck_2348_ == 0)
{
lean_object* v_unused_2349_; 
v_unused_2349_ = lean_ctor_get(v___x_2233_, 1);
lean_dec(v_unused_2349_);
v___x_2247_ = v___x_2233_;
v_isShared_2248_ = v_isSharedCheck_2348_;
goto v_resetjp_2246_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2245_);
lean_inc(v_prevLinterStates_2244_);
lean_inc(v_snapshotTasks_2243_);
lean_inc(v_traceState_2242_);
lean_inc(v_infoState_2241_);
lean_inc(v_auxDeclNGen_2240_);
lean_inc(v_ngen_2239_);
lean_inc(v_maxRecDepth_2238_);
lean_inc(v_nextMacroScope_2237_);
lean_inc(v_usedQuotCtxts_2236_);
lean_inc(v_scopes_2235_);
lean_inc(v_env_2234_);
lean_dec(v___x_2233_);
v___x_2247_ = lean_box(0);
v_isShared_2248_ = v_isSharedCheck_2348_;
goto v_resetjp_2246_;
}
v_resetjp_2246_:
{
lean_object* v___x_2249_; lean_object* v___x_2251_; 
v___x_2249_ = lean_obj_once(&lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__2, &lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__2_once, _init_lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__2);
if (v_isShared_2248_ == 0)
{
lean_ctor_set(v___x_2247_, 1, v___x_2249_);
v___x_2251_ = v___x_2247_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2347_; 
v_reuseFailAlloc_2347_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2347_, 0, v_env_2234_);
lean_ctor_set(v_reuseFailAlloc_2347_, 1, v___x_2249_);
lean_ctor_set(v_reuseFailAlloc_2347_, 2, v_scopes_2235_);
lean_ctor_set(v_reuseFailAlloc_2347_, 3, v_usedQuotCtxts_2236_);
lean_ctor_set(v_reuseFailAlloc_2347_, 4, v_nextMacroScope_2237_);
lean_ctor_set(v_reuseFailAlloc_2347_, 5, v_maxRecDepth_2238_);
lean_ctor_set(v_reuseFailAlloc_2347_, 6, v_ngen_2239_);
lean_ctor_set(v_reuseFailAlloc_2347_, 7, v_auxDeclNGen_2240_);
lean_ctor_set(v_reuseFailAlloc_2347_, 8, v_infoState_2241_);
lean_ctor_set(v_reuseFailAlloc_2347_, 9, v_traceState_2242_);
lean_ctor_set(v_reuseFailAlloc_2347_, 10, v_snapshotTasks_2243_);
lean_ctor_set(v_reuseFailAlloc_2347_, 11, v_prevLinterStates_2244_);
lean_ctor_set(v_reuseFailAlloc_2347_, 12, v_codeQualityEntryTasks_2245_);
v___x_2251_ = v_reuseFailAlloc_2347_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
v___x_2252_ = lean_st_ref_put(v_a_2222_, v___x_2251_);
v___x_2253_ = lean_io_mono_nanos_now();
v___x_2254_ = lean_io_get_num_heartbeats();
v___x_2255_ = l_Lean_Elab_Command_elabCommand(v___x_2230_, v_a_2221_, v_a_2222_);
if (lean_obj_tag(v___x_2255_) == 0)
{
lean_object* v___x_2257_; uint8_t v_isShared_2258_; uint8_t v_isSharedCheck_2345_; 
v_isSharedCheck_2345_ = !lean_is_exclusive(v___x_2255_);
if (v_isSharedCheck_2345_ == 0)
{
lean_object* v_unused_2346_; 
v_unused_2346_ = lean_ctor_get(v___x_2255_, 0);
lean_dec(v_unused_2346_);
v___x_2257_ = v___x_2255_;
v_isShared_2258_ = v_isSharedCheck_2345_;
goto v_resetjp_2256_;
}
else
{
lean_dec(v___x_2255_);
v___x_2257_ = lean_box(0);
v_isShared_2258_ = v_isSharedCheck_2345_;
goto v_resetjp_2256_;
}
v_resetjp_2256_:
{
lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v_messages_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v_a_2266_; lean_object* v___x_2268_; uint8_t v_isShared_2269_; uint8_t v_isSharedCheck_2344_; 
v___x_2259_ = lean_io_mono_nanos_now();
v___x_2260_ = lean_io_get_num_heartbeats();
v___x_2261_ = lean_st_ref_get(v_a_2222_);
v_messages_2262_ = lean_ctor_get(v___x_2261_, 1);
lean_inc_ref(v_messages_2262_);
lean_dec(v___x_2261_);
v___x_2263_ = l_Lean_MessageLog_toList(v_messages_2262_);
lean_dec_ref(v_messages_2262_);
v___x_2264_ = lean_box(0);
v___x_2265_ = lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___redArg(v___x_2225_, v___x_2263_, v___x_2264_);
v_a_2266_ = lean_ctor_get(v___x_2265_, 0);
v_isSharedCheck_2344_ = !lean_is_exclusive(v___x_2265_);
if (v_isSharedCheck_2344_ == 0)
{
v___x_2268_ = v___x_2265_;
v_isShared_2269_ = v_isSharedCheck_2344_;
goto v_resetjp_2267_;
}
else
{
lean_inc(v_a_2266_);
lean_dec(v___x_2265_);
v___x_2268_ = lean_box(0);
v_isShared_2269_ = v_isSharedCheck_2344_;
goto v_resetjp_2267_;
}
v_resetjp_2267_:
{
lean_object* v___x_2270_; lean_object* v_env_2271_; lean_object* v_scopes_2272_; lean_object* v_usedQuotCtxts_2273_; lean_object* v_nextMacroScope_2274_; lean_object* v_maxRecDepth_2275_; lean_object* v_ngen_2276_; lean_object* v_auxDeclNGen_2277_; lean_object* v_infoState_2278_; lean_object* v_traceState_2279_; lean_object* v_snapshotTasks_2280_; lean_object* v_prevLinterStates_2281_; lean_object* v_codeQualityEntryTasks_2282_; lean_object* v___x_2284_; uint8_t v_isShared_2285_; uint8_t v_isSharedCheck_2342_; 
v___x_2270_ = lean_st_ref_take(v_a_2222_);
v_env_2271_ = lean_ctor_get(v___x_2270_, 0);
v_scopes_2272_ = lean_ctor_get(v___x_2270_, 2);
v_usedQuotCtxts_2273_ = lean_ctor_get(v___x_2270_, 3);
v_nextMacroScope_2274_ = lean_ctor_get(v___x_2270_, 4);
v_maxRecDepth_2275_ = lean_ctor_get(v___x_2270_, 5);
v_ngen_2276_ = lean_ctor_get(v___x_2270_, 6);
v_auxDeclNGen_2277_ = lean_ctor_get(v___x_2270_, 7);
v_infoState_2278_ = lean_ctor_get(v___x_2270_, 8);
v_traceState_2279_ = lean_ctor_get(v___x_2270_, 9);
v_snapshotTasks_2280_ = lean_ctor_get(v___x_2270_, 10);
v_prevLinterStates_2281_ = lean_ctor_get(v___x_2270_, 11);
v_codeQualityEntryTasks_2282_ = lean_ctor_get(v___x_2270_, 12);
v_isSharedCheck_2342_ = !lean_is_exclusive(v___x_2270_);
if (v_isSharedCheck_2342_ == 0)
{
lean_object* v_unused_2343_; 
v_unused_2343_ = lean_ctor_get(v___x_2270_, 1);
lean_dec(v_unused_2343_);
v___x_2284_ = v___x_2270_;
v_isShared_2285_ = v_isSharedCheck_2342_;
goto v_resetjp_2283_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2282_);
lean_inc(v_prevLinterStates_2281_);
lean_inc(v_snapshotTasks_2280_);
lean_inc(v_traceState_2279_);
lean_inc(v_infoState_2278_);
lean_inc(v_auxDeclNGen_2277_);
lean_inc(v_ngen_2276_);
lean_inc(v_maxRecDepth_2275_);
lean_inc(v_nextMacroScope_2274_);
lean_inc(v_usedQuotCtxts_2273_);
lean_inc(v_scopes_2272_);
lean_inc(v_env_2271_);
lean_dec(v___x_2270_);
v___x_2284_ = lean_box(0);
v_isShared_2285_ = v_isSharedCheck_2342_;
goto v_resetjp_2283_;
}
v_resetjp_2283_:
{
lean_object* v___x_2287_; 
if (v_isShared_2285_ == 0)
{
lean_ctor_set(v___x_2284_, 1, v_messages_2232_);
v___x_2287_ = v___x_2284_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2341_; 
v_reuseFailAlloc_2341_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2341_, 0, v_env_2271_);
lean_ctor_set(v_reuseFailAlloc_2341_, 1, v_messages_2232_);
lean_ctor_set(v_reuseFailAlloc_2341_, 2, v_scopes_2272_);
lean_ctor_set(v_reuseFailAlloc_2341_, 3, v_usedQuotCtxts_2273_);
lean_ctor_set(v_reuseFailAlloc_2341_, 4, v_nextMacroScope_2274_);
lean_ctor_set(v_reuseFailAlloc_2341_, 5, v_maxRecDepth_2275_);
lean_ctor_set(v_reuseFailAlloc_2341_, 6, v_ngen_2276_);
lean_ctor_set(v_reuseFailAlloc_2341_, 7, v_auxDeclNGen_2277_);
lean_ctor_set(v_reuseFailAlloc_2341_, 8, v_infoState_2278_);
lean_ctor_set(v_reuseFailAlloc_2341_, 9, v_traceState_2279_);
lean_ctor_set(v_reuseFailAlloc_2341_, 10, v_snapshotTasks_2280_);
lean_ctor_set(v_reuseFailAlloc_2341_, 11, v_prevLinterStates_2281_);
lean_ctor_set(v_reuseFailAlloc_2341_, 12, v_codeQualityEntryTasks_2282_);
v___x_2287_ = v_reuseFailAlloc_2341_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2293_; 
v___x_2288_ = lean_st_ref_put(v_a_2222_, v___x_2287_);
v___x_2289_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__3));
v___x_2290_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__typed______1___lam__0___closed__1));
v___x_2291_ = l_Lean_TSyntax_getString(v_key_2228_);
lean_dec(v_key_2228_);
if (v_isShared_2269_ == 0)
{
lean_ctor_set_tag(v___x_2268_, 3);
lean_ctor_set(v___x_2268_, 0, v___x_2291_);
v___x_2293_ = v___x_2268_;
goto v_reusejp_2292_;
}
else
{
lean_object* v_reuseFailAlloc_2340_; 
v_reuseFailAlloc_2340_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2340_, 0, v___x_2291_);
v___x_2293_ = v_reuseFailAlloc_2340_;
goto v_reusejp_2292_;
}
v_reusejp_2292_:
{
lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2301_; 
v___x_2294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2294_, 0, v___x_2290_);
lean_ctor_set(v___x_2294_, 1, v___x_2293_);
v___x_2295_ = ((lean_object*)(lp_M202_M143_direct___closed__5));
v___x_2296_ = lean_nat_sub(v___x_2259_, v___x_2253_);
lean_dec(v___x_2253_);
lean_dec(v___x_2259_);
v___x_2297_ = lean_unsigned_to_nat(1000u);
v___x_2298_ = lean_nat_div(v___x_2296_, v___x_2297_);
lean_dec(v___x_2296_);
v___x_2299_ = l_Lean_JsonNumber_fromNat(v___x_2298_);
if (v_isShared_2258_ == 0)
{
lean_ctor_set_tag(v___x_2257_, 2);
lean_ctor_set(v___x_2257_, 0, v___x_2299_);
v___x_2301_ = v___x_2257_;
goto v_reusejp_2300_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v___x_2299_);
v___x_2301_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2300_;
}
v_reusejp_2300_:
{
lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2302_, 0, v___x_2295_);
lean_ctor_set(v___x_2302_, 1, v___x_2301_);
v___x_2303_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__4));
v___x_2304_ = lean_nat_sub(v___x_2260_, v___x_2254_);
lean_dec(v___x_2254_);
lean_dec(v___x_2260_);
v___x_2305_ = lean_nat_div(v___x_2304_, v___x_2297_);
lean_dec(v___x_2304_);
v___x_2306_ = l_Lean_JsonNumber_fromNat(v___x_2305_);
v___x_2307_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2307_, 0, v___x_2306_);
v___x_2308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2308_, 0, v___x_2303_);
lean_ctor_set(v___x_2308_, 1, v___x_2307_);
v___x_2309_ = ((lean_object*)(lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___closed__5));
v___x_2310_ = lean_array_mk(v_a_2266_);
v___x_2311_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2311_, 0, v___x_2310_);
v___x_2312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2312_, 0, v___x_2309_);
lean_ctor_set(v___x_2312_, 1, v___x_2311_);
v___x_2313_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2313_, 0, v___x_2312_);
lean_ctor_set(v___x_2313_, 1, v___x_2264_);
v___x_2314_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2314_, 0, v___x_2308_);
lean_ctor_set(v___x_2314_, 1, v___x_2313_);
v___x_2315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2302_);
lean_ctor_set(v___x_2315_, 1, v___x_2314_);
v___x_2316_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2316_, 0, v___x_2294_);
lean_ctor_set(v___x_2316_, 1, v___x_2315_);
v___x_2317_ = lp_M202_M143_line(v___x_2289_, v___x_2316_);
lean_dec_ref_known(v___x_2316_, 2);
if (lean_obj_tag(v___x_2317_) == 0)
{
lean_object* v_a_2318_; lean_object* v___x_2320_; uint8_t v_isShared_2321_; uint8_t v_isSharedCheck_2325_; 
v_a_2318_ = lean_ctor_get(v___x_2317_, 0);
v_isSharedCheck_2325_ = !lean_is_exclusive(v___x_2317_);
if (v_isSharedCheck_2325_ == 0)
{
v___x_2320_ = v___x_2317_;
v_isShared_2321_ = v_isSharedCheck_2325_;
goto v_resetjp_2319_;
}
else
{
lean_inc(v_a_2318_);
lean_dec(v___x_2317_);
v___x_2320_ = lean_box(0);
v_isShared_2321_ = v_isSharedCheck_2325_;
goto v_resetjp_2319_;
}
v_resetjp_2319_:
{
lean_object* v___x_2323_; 
if (v_isShared_2321_ == 0)
{
v___x_2323_ = v___x_2320_;
goto v_reusejp_2322_;
}
else
{
lean_object* v_reuseFailAlloc_2324_; 
v_reuseFailAlloc_2324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2324_, 0, v_a_2318_);
v___x_2323_ = v_reuseFailAlloc_2324_;
goto v_reusejp_2322_;
}
v_reusejp_2322_:
{
return v___x_2323_;
}
}
}
else
{
lean_object* v_a_2326_; lean_object* v___x_2328_; uint8_t v_isShared_2329_; uint8_t v_isSharedCheck_2338_; 
v_a_2326_ = lean_ctor_get(v___x_2317_, 0);
v_isSharedCheck_2338_ = !lean_is_exclusive(v___x_2317_);
if (v_isSharedCheck_2338_ == 0)
{
v___x_2328_ = v___x_2317_;
v_isShared_2329_ = v_isSharedCheck_2338_;
goto v_resetjp_2327_;
}
else
{
lean_inc(v_a_2326_);
lean_dec(v___x_2317_);
v___x_2328_ = lean_box(0);
v_isShared_2329_ = v_isSharedCheck_2338_;
goto v_resetjp_2327_;
}
v_resetjp_2327_:
{
lean_object* v_ref_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2336_; 
v_ref_2330_ = lean_ctor_get(v_a_2221_, 7);
v___x_2331_ = lean_io_error_to_string(v_a_2326_);
v___x_2332_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2332_, 0, v___x_2331_);
v___x_2333_ = l_Lean_MessageData_ofFormat(v___x_2332_);
lean_inc(v_ref_2330_);
v___x_2334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2334_, 0, v_ref_2330_);
lean_ctor_set(v___x_2334_, 1, v___x_2333_);
if (v_isShared_2329_ == 0)
{
lean_ctor_set(v___x_2328_, 0, v___x_2334_);
v___x_2336_ = v___x_2328_;
goto v_reusejp_2335_;
}
else
{
lean_object* v_reuseFailAlloc_2337_; 
v_reuseFailAlloc_2337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2337_, 0, v___x_2334_);
v___x_2336_ = v_reuseFailAlloc_2337_;
goto v_reusejp_2335_;
}
v_reusejp_2335_:
{
return v___x_2336_;
}
}
}
}
}
}
}
}
}
}
else
{
lean_dec(v___x_2254_);
lean_dec(v___x_2253_);
lean_dec_ref(v_messages_2232_);
lean_dec(v_key_2228_);
return v___x_2255_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1___boxed(lean_object* v_x_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_){
_start:
{
lean_object* v_res_2354_; 
v_res_2354_ = lp_M202_M143___aux__Sums______elabRules__M143__commandM143__time______1(v_x_2350_, v_a_2351_, v_a_2352_);
lean_dec(v_a_2352_);
lean_dec_ref(v_a_2351_);
return v_res_2354_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0(uint8_t v___x_2355_, lean_object* v_x_2356_, lean_object* v_x_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_){
_start:
{
lean_object* v___x_2361_; 
v___x_2361_ = lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___redArg(v___x_2355_, v_x_2356_, v_x_2357_);
return v___x_2361_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0___boxed(lean_object* v___x_2362_, lean_object* v_x_2363_, lean_object* v_x_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_){
_start:
{
uint8_t v___x_4748__boxed_2368_; lean_object* v_res_2369_; 
v___x_4748__boxed_2368_ = lean_unbox(v___x_2362_);
v_res_2369_ = lp_M202_List_mapM_loop___at___00M143___aux__Sums______elabRules__M143__commandM143__time______1_spec__0(v___x_4748__boxed_2368_, v_x_2363_, v_x_2364_, v___y_2365_, v___y_2366_);
lean_dec(v___y_2366_);
lean_dec_ref(v___y_2365_);
return v_res_2369_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_KicsLean_Cleap_Bridge_M143Sums(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_M202_Sums(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_KicsLean_Cleap_Bridge_M143Sums(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
