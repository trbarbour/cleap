// Lean compiler output
// Module: Amounts
// Imports: public import Init public meta import Init public import Cleap.Bridge.M157Reached public import Cleap.Bridge.NegFind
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
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object*);
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
lean_object* l_List_lookup___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegShow_Decode_Int(lean_object*, lean_object*);
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_lookup___at___00Lean_findOLean_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegShow_normal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_importedRelevantConstants_spec__0_spec__0_spec__1_spec__10_spec__12_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_ppExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Lean_instToExprInt_mkNat(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedTypeHint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Cleap_Meta_PairGen_Predicted_originOf_spec__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_confirms_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_Why_text(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lp_KicsLean_Cleap_Bridge_M157Reached_Bound_empty(lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_read_x3f___at___00Cleap_Bridge_NegFind_direct_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* lp_KicsLean_Cleap_Bridge_NegFind_limits;
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_search(lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_direct___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_limited___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_toString___at___00Lean_Elab_Tactic_Omega_omegaImpl_spec__6(lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_io_mono_ms_now();
lean_object* lp_KicsLean_Cleap_Bridge_NegShow_Asked_env(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegShow_Asked_body(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegFind_instToExprDerivation_toExpr(lean_object*);
lean_object* l_List_range(lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Cleap_Bridge_AbsCases_CertX_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* l_Lean_JsonNumber_fromInt(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Server_Test_Runner_Client_instToJsonSubexprInfo_toJson_spec__1(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getString(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
extern lean_object* lp_KicsLean_Cleap_Bridge_NegFind_findCmd;
lean_object* lp_KicsLean_Cleap_Bridge_NegShow_ask(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_liftTermElabM___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
lean_object* lp_KicsLean_Cleap_Bridge_NegShow_options(lean_object*);
extern lean_object* l_Lean_maxHeartbeats;
lean_object* l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__2(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabStoreTraceAs_spec__0___redArg();
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_withScope___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object lp_M157Amounts_M157_equal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(1024) << 1) | 1))}};
static const lean_object* lp_M157Amounts_M157_equal___closed__0 = (const lean_object*)&lp_M157Amounts_M157_equal___closed__0_value;
static const lean_ctor_object lp_M157Amounts_M157_equal___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_equal___closed__0_value),((lean_object*)(((size_t)(1024) << 1) | 1))}};
static const lean_object* lp_M157Amounts_M157_equal___closed__1 = (const lean_object*)&lp_M157Amounts_M157_equal___closed__1_value;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_equal;
static const lean_string_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Cleap"};
static const lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value;
static const lean_string_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Bridge"};
static const lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1 = (const lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value;
static const lean_string_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "M98Source"};
static const lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__2 = (const lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__2_value;
static const lean_string_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Side"};
static const lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__3 = (const lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__3_value;
static const lean_string_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "atMost"};
static const lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__4 = (const lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__4_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(124, 45, 246, 172, 99, 127, 215, 217)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(91, 202, 217, 101, 237, 67, 61, 149)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5_value_aux_3),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__4_value),LEAN_SCALAR_PTR_LITERAL(38, 24, 135, 41, 48, 150, 96, 183)}};
static const lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5 = (const lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__6;
static const lean_string_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "atLeast"};
static const lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__7 = (const lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__7_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(124, 45, 246, 172, 99, 127, 215, 217)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(91, 202, 217, 101, 237, 67, 61, 149)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8_value_aux_3),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__7_value),LEAN_SCALAR_PTR_LITERAL(50, 247, 9, 181, 83, 192, 187, 254)}};
static const lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8 = (const lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__9;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr(uint8_t);
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr___boxed(lean_object*);
static const lean_closure_object lp_M157Amounts_M157_instToExprSide__amounts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_M157Amounts_M157_instToExprSide__amounts_toExpr___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_M157Amounts_M157_instToExprSide__amounts___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts___closed__0_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts___closed__1_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts___closed__1_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(124, 45, 246, 172, 99, 127, 215, 217)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprSide__amounts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts___closed__1_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(91, 202, 217, 101, 237, 67, 61, 149)}};
static const lean_object* lp_M157Amounts_M157_instToExprSide__amounts___closed__1 = (const lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts___closed__1_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprSide__amounts___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprSide__amounts___closed__2;
static lean_once_cell_t lp_M157Amounts_M157_instToExprSide__amounts___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprSide__amounts___closed__3;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprSide__amounts;
static const lean_string_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "M148Short"};
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__0_value;
static const lean_string_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Bound"};
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__1 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__1_value;
static const lean_string_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__2 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__2_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 9, 242, 47, 240, 180, 205, 77)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(112, 134, 30, 222, 82, 14, 173, 12)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3_value_aux_3),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(136, 129, 147, 241, 198, 132, 217, 196)}};
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__4;
static lean_once_cell_t lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__5;
static const lean_string_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__6 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__6_value;
static const lean_string_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__7 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__7_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__6_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__8_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__7_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__8 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__8_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__9;
static lean_once_cell_t lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__10;
static lean_once_cell_t lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__11;
static const lean_string_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__12 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__12_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__12_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__13 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__13_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__14;
static const lean_string_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__15 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__15_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__12_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__16_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__15_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__16 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__16_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__17;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr(lean_object*);
static const lean_closure_object lp_M157Amounts_M157_instToExprBound__amounts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_M157Amounts_M157_instToExprBound__amounts_toExpr, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts___closed__0_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts___closed__1_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts___closed__1_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 9, 242, 47, 240, 180, 205, 77)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprBound__amounts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts___closed__1_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(112, 134, 30, 222, 82, 14, 173, 12)}};
static const lean_object* lp_M157Amounts_M157_instToExprBound__amounts___closed__1 = (const lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts___closed__1_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprBound__amounts___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprBound__amounts___closed__2;
static lean_once_cell_t lp_M157Amounts_M157_instToExprBound__amounts___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprBound__amounts___closed__3;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprBound__amounts;
static const lean_string_object lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Shortfall"};
static const lean_object* lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__0_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 9, 242, 47, 240, 180, 205, 77)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(226, 83, 74, 56, 219, 211, 91, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1_value_aux_3),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(130, 7, 45, 100, 237, 216, 8, 154)}};
static const lean_object* lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1 = (const lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__2;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr(lean_object*);
static const lean_closure_object lp_M157Amounts_M157_instToExprShortfall__amounts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_M157Amounts_M157_instToExprShortfall__amounts___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts___closed__0_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprShortfall__amounts___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprShortfall__amounts___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts___closed__1_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprShortfall__amounts___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts___closed__1_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 9, 242, 47, 240, 180, 205, 77)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprShortfall__amounts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts___closed__1_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(226, 83, 74, 56, 219, 211, 91, 45)}};
static const lean_object* lp_M157Amounts_M157_instToExprShortfall__amounts___closed__1 = (const lean_object*)&lp_M157Amounts_M157_instToExprShortfall__amounts___closed__1_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprShortfall__amounts___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprShortfall__amounts___closed__2;
static lean_once_cell_t lp_M157Amounts_M157_instToExprShortfall__amounts___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprShortfall__amounts___closed__3;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprShortfall__amounts;
LEAN_EXPORT lean_object* lp_M157Amounts___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00M157_instToExprAmount__amounts_toExpr_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00M157_instToExprAmount__amounts_toExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "M157Reached"};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__0_value;
static const lean_string_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Amount"};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__1 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__1_value;
static const lean_string_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "exactly"};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__2 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__2_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__3_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__3_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 253, 162, 25, 139, 163, 108, 1)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__3_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(183, 7, 101, 109, 223, 64, 108, 118)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__3_value_aux_3),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(212, 243, 94, 249, 22, 120, 242, 186)}};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__3 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__3_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__4;
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__5_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__5_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 253, 162, 25, 139, 163, 108, 1)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__5_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(183, 7, 101, 109, 223, 64, 108, 118)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__5_value_aux_3),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__7_value),LEAN_SCALAR_PTR_LITERAL(126, 149, 72, 189, 17, 218, 149, 27)}};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__5 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__5_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__6;
static const lean_string_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__7 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__7_value;
static const lean_string_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__8 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__8_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__7_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__9_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__8_value),LEAN_SCALAR_PTR_LITERAL(90, 150, 134, 113, 145, 38, 173, 251)}};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__9 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__9_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__10 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__10_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__11;
static lean_once_cell_t lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__12;
static const lean_string_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cons"};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__13 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__13_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__7_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__14_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__13_value),LEAN_SCALAR_PTR_LITERAL(98, 170, 59, 223, 79, 132, 139, 119)}};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__14 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__14_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__15;
static lean_once_cell_t lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__16;
static const lean_string_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "never"};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__17 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__17_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__18_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__18_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 253, 162, 25, 139, 163, 108, 1)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__18_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__18_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(183, 7, 101, 109, 223, 64, 108, 118)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__18_value_aux_3),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__17_value),LEAN_SCALAR_PTR_LITERAL(190, 152, 184, 126, 255, 22, 184, 71)}};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__18 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__18_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__19;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr(lean_object*);
static const lean_closure_object lp_M157Amounts_M157_instToExprAmount__amounts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_M157Amounts_M157_instToExprAmount__amounts_toExpr, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts___closed__0_value;
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts___closed__1_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts___closed__1_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 253, 162, 25, 139, 163, 108, 1)}};
static const lean_ctor_object lp_M157Amounts_M157_instToExprAmount__amounts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts___closed__1_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(183, 7, 101, 109, 223, 64, 108, 118)}};
static const lean_object* lp_M157Amounts_M157_instToExprAmount__amounts___closed__1 = (const lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts___closed__1_value;
static lean_once_cell_t lp_M157Amounts_M157_instToExprAmount__amounts___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprAmount__amounts___closed__2;
static lean_once_cell_t lp_M157Amounts_M157_instToExprAmount__amounts___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instToExprAmount__amounts___closed__3;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprAmount__amounts;
static const lean_ctor_object lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__0_value;
static const lean_ctor_object lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__1 = (const lean_object*)&lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__1_value;
static const lean_ctor_object lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__2 = (const lean_object*)&lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__2_value;
static const lean_ctor_object lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__0_value),((lean_object*)&lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__2_value)}};
static const lean_object* lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__3 = (const lean_object*)&lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__3_value;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprSide__amounts___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object lp_M157Amounts_M157_instFromExprSide__amounts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_M157Amounts_M157_instFromExprSide__amounts___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instFromExprSide__amounts___closed__0_value;
static const lean_closure_object lp_M157Amounts_M157_instFromExprSide__amounts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_M157Amounts_M157_instFromExprSide__amounts___closed__0_value)} };
static const lean_object* lp_M157Amounts_M157_instFromExprSide__amounts___closed__1 = (const lean_object*)&lp_M157Amounts_M157_instFromExprSide__amounts___closed__1_value;
LEAN_EXPORT const lean_object* lp_M157Amounts_M157_instFromExprSide__amounts = (const lean_object*)&lp_M157Amounts_M157_instFromExprSide__amounts___closed__1_value;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprBound__amounts___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprBound__amounts___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_M157Amounts_M157_instFromExprBound__amounts___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instFromExprBound__amounts___closed__0;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprBound__amounts;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprShortfall__amounts___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprShortfall__amounts___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_M157Amounts_M157_instFromExprShortfall__amounts___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_instFromExprShortfall__amounts___closed__0;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprShortfall__amounts;
LEAN_EXPORT lean_object* lp_M157Amounts_Lean_List_toJson___at___00M157_instToJsonEnding_toJson_spec__0(lean_object*);
static const lean_string_object lp_M157Amounts_M157_instToJsonEnding_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "input"};
static const lean_object* lp_M157Amounts_M157_instToJsonEnding_toJson___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instToJsonEnding_toJson___closed__0_value;
static const lean_string_object lp_M157Amounts_M157_instToJsonEnding_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "how"};
static const lean_object* lp_M157Amounts_M157_instToJsonEnding_toJson___closed__1 = (const lean_object*)&lp_M157Amounts_M157_instToJsonEnding_toJson___closed__1_value;
static const lean_string_object lp_M157Amounts_M157_instToJsonEnding_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "number"};
static const lean_object* lp_M157Amounts_M157_instToJsonEnding_toJson___closed__2 = (const lean_object*)&lp_M157Amounts_M157_instToJsonEnding_toJson___closed__2_value;
static const lean_string_object lp_M157Amounts_M157_instToJsonEnding_toJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "amount"};
static const lean_object* lp_M157Amounts_M157_instToJsonEnding_toJson___closed__3 = (const lean_object*)&lp_M157Amounts_M157_instToJsonEnding_toJson___closed__3_value;
static const lean_string_object lp_M157Amounts_M157_instToJsonEnding_toJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "assumed"};
static const lean_object* lp_M157Amounts_M157_instToJsonEnding_toJson___closed__4 = (const lean_object*)&lp_M157Amounts_M157_instToJsonEnding_toJson___closed__4_value;
static const lean_array_object lp_M157Amounts_M157_instToJsonEnding_toJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_M157Amounts_M157_instToJsonEnding_toJson___closed__5 = (const lean_object*)&lp_M157Amounts_M157_instToJsonEnding_toJson___closed__5_value;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToJsonEnding_toJson(lean_object*);
static const lean_closure_object lp_M157Amounts_M157_instToJsonEnding___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_M157Amounts_M157_instToJsonEnding_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_M157Amounts_M157_instToJsonEnding___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instToJsonEnding___closed__0_value;
LEAN_EXPORT const lean_object* lp_M157Amounts_M157_instToJsonEnding = (const lean_object*)&lp_M157Amounts_M157_instToJsonEnding___closed__0_value;
LEAN_EXPORT lean_object* lp_M157Amounts___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00M157_instToJsonReply_toJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00M157_instToJsonReply_toJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Lean_Array_toJson___at___00Lean_List_toJson___at___00M157_instToJsonReply_toJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Lean_List_toJson___at___00M157_instToJsonReply_toJson_spec__0(lean_object*);
static const lean_string_object lp_M157Amounts_M157_instToJsonReply_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "said"};
static const lean_object* lp_M157Amounts_M157_instToJsonReply_toJson___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instToJsonReply_toJson___closed__0_value;
static const lean_string_object lp_M157Amounts_M157_instToJsonReply_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "value"};
static const lean_object* lp_M157Amounts_M157_instToJsonReply_toJson___closed__1 = (const lean_object*)&lp_M157Amounts_M157_instToJsonReply_toJson___closed__1_value;
static const lean_string_object lp_M157Amounts_M157_instToJsonReply_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "inputs"};
static const lean_object* lp_M157Amounts_M157_instToJsonReply_toJson___closed__2 = (const lean_object*)&lp_M157Amounts_M157_instToJsonReply_toJson___closed__2_value;
static const lean_string_object lp_M157Amounts_M157_instToJsonReply_toJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "derivation"};
static const lean_object* lp_M157Amounts_M157_instToJsonReply_toJson___closed__3 = (const lean_object*)&lp_M157Amounts_M157_instToJsonReply_toJson___closed__3_value;
static const lean_string_object lp_M157Amounts_M157_instToJsonReply_toJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "divides"};
static const lean_object* lp_M157Amounts_M157_instToJsonReply_toJson___closed__4 = (const lean_object*)&lp_M157Amounts_M157_instToJsonReply_toJson___closed__4_value;
static const lean_string_object lp_M157Amounts_M157_instToJsonReply_toJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "weighted"};
static const lean_object* lp_M157Amounts_M157_instToJsonReply_toJson___closed__5 = (const lean_object*)&lp_M157Amounts_M157_instToJsonReply_toJson___closed__5_value;
static const lean_string_object lp_M157Amounts_M157_instToJsonReply_toJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "endings"};
static const lean_object* lp_M157Amounts_M157_instToJsonReply_toJson___closed__6 = (const lean_object*)&lp_M157Amounts_M157_instToJsonReply_toJson___closed__6_value;
static const lean_string_object lp_M157Amounts_M157_instToJsonReply_toJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ms"};
static const lean_object* lp_M157Amounts_M157_instToJsonReply_toJson___closed__7 = (const lean_object*)&lp_M157Amounts_M157_instToJsonReply_toJson___closed__7_value;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToJsonReply_toJson(lean_object*);
static const lean_closure_object lp_M157Amounts_M157_instToJsonReply___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_M157Amounts_M157_instToJsonReply_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_M157Amounts_M157_instToJsonReply___closed__0 = (const lean_object*)&lp_M157Amounts_M157_instToJsonReply___closed__0_value;
LEAN_EXPORT const lean_object* lp_M157Amounts_M157_instToJsonReply = (const lean_object*)&lp_M157Amounts_M157_instToJsonReply___closed__0_value;
static const lean_string_object lp_M157Amounts_M157_srcText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "r"};
static const lean_object* lp_M157Amounts_M157_srcText___closed__0 = (const lean_object*)&lp_M157Amounts_M157_srcText___closed__0_value;
static const lean_string_object lp_M157Amounts_M157_srcText___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "l"};
static const lean_object* lp_M157Amounts_M157_srcText___closed__1 = (const lean_object*)&lp_M157Amounts_M157_srcText___closed__1_value;
static const lean_string_object lp_M157Amounts_M157_srcText___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* lp_M157Amounts_M157_srcText___closed__2 = (const lean_object*)&lp_M157Amounts_M157_srcText___closed__2_value;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_srcText(lean_object*);
static const lean_string_object lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__0___closed__0 = (const lean_object*)&lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__0___closed__0_value;
LEAN_EXPORT lean_object* lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__0(lean_object*, lean_object*);
static const lean_string_object lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1___closed__0 = (const lean_object*)&lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1___closed__0_value;
static const lean_string_object lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " + "};
static const lean_object* lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1___closed__1 = (const lean_object*)&lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1___closed__1_value;
static const lean_string_object lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " / "};
static const lean_object* lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1___closed__2 = (const lean_object*)&lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1___closed__2_value;
LEAN_EXPORT lean_object* lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1(lean_object*, lean_object*);
static const lean_string_object lp_M157Amounts_M157_text___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "; "};
static const lean_object* lp_M157Amounts_M157_text___closed__0 = (const lean_object*)&lp_M157Amounts_M157_text___closed__0_value;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_text(lean_object*);
static const lean_string_object lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___closed__0 = (const lean_object*)&lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___closed__0_value;
static const lean_ctor_object lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___closed__1 = (const lean_object*)&lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_List_foldl___at___00M157_shown_spec__1(lean_object*, lean_object*);
static const lean_string_object lp_M157Amounts_M157_shown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Cleap.Bridge.M148Short."};
static const lean_object* lp_M157Amounts_M157_shown___closed__0 = (const lean_object*)&lp_M157Amounts_M157_shown___closed__0_value;
static const lean_string_object lp_M157Amounts_M157_shown___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Cleap.Bridge.M23Round."};
static const lean_object* lp_M157Amounts_M157_shown___closed__1 = (const lean_object*)&lp_M157Amounts_M157_shown___closed__1_value;
static const lean_string_object lp_M157Amounts_M157_shown___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Except.error "};
static const lean_object* lp_M157Amounts_M157_shown___closed__2 = (const lean_object*)&lp_M157Amounts_M157_shown___closed__2_value;
static const lean_string_object lp_M157Amounts_M157_shown___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Withheld."};
static const lean_object* lp_M157Amounts_M157_shown___closed__3 = (const lean_object*)&lp_M157Amounts_M157_shown___closed__3_value;
static const lean_string_object lp_M157Amounts_M157_shown___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Int.ofNat "};
static const lean_object* lp_M157Amounts_M157_shown___closed__4 = (const lean_object*)&lp_M157Amounts_M157_shown___closed__4_value;
static const lean_ctor_object lp_M157Amounts_M157_shown___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_shown___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M157Amounts_M157_shown___closed__5 = (const lean_object*)&lp_M157Amounts_M157_shown___closed__5_value;
static const lean_ctor_object lp_M157Amounts_M157_shown___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_shown___closed__3_value),((lean_object*)&lp_M157Amounts_M157_shown___closed__5_value)}};
static const lean_object* lp_M157Amounts_M157_shown___closed__6 = (const lean_object*)&lp_M157Amounts_M157_shown___closed__6_value;
static const lean_ctor_object lp_M157Amounts_M157_shown___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_shown___closed__2_value),((lean_object*)&lp_M157Amounts_M157_shown___closed__6_value)}};
static const lean_object* lp_M157Amounts_M157_shown___closed__7 = (const lean_object*)&lp_M157Amounts_M157_shown___closed__7_value;
static const lean_ctor_object lp_M157Amounts_M157_shown___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_shown___closed__1_value),((lean_object*)&lp_M157Amounts_M157_shown___closed__7_value)}};
static const lean_object* lp_M157Amounts_M157_shown___closed__8 = (const lean_object*)&lp_M157Amounts_M157_shown___closed__8_value;
static const lean_ctor_object lp_M157Amounts_M157_shown___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_shown___closed__0_value),((lean_object*)&lp_M157Amounts_M157_shown___closed__8_value)}};
static const lean_object* lp_M157Amounts_M157_shown___closed__9 = (const lean_object*)&lp_M157Amounts_M157_shown___closed__9_value;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_shown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_M157_shown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M157Amounts_M157_atBound___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "target"};
static const lean_object* lp_M157Amounts_M157_atBound___closed__0 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__0_value;
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_atBound___closed__1_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_atBound___closed__1_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 253, 162, 25, 139, 163, 108, 1)}};
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_atBound___closed__1_value_aux_2),((lean_object*)&lp_M157Amounts_M157_atBound___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 88, 233, 241, 207, 52, 240, 64)}};
static const lean_object* lp_M157Amounts_M157_atBound___closed__1 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__1_value;
static const lean_string_object lp_M157Amounts_M157_atBound___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "M50Numbers"};
static const lean_object* lp_M157Amounts_M157_atBound___closed__2 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__2_value;
static const lean_string_object lp_M157Amounts_M157_atBound___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "read"};
static const lean_object* lp_M157Amounts_M157_atBound___closed__3 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__3_value;
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_atBound___closed__4_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_atBound___closed__4_value_aux_1),((lean_object*)&lp_M157Amounts_M157_atBound___closed__2_value),LEAN_SCALAR_PTR_LITERAL(117, 221, 51, 11, 247, 148, 201, 77)}};
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_atBound___closed__4_value_aux_2),((lean_object*)&lp_M157Amounts_M157_atBound___closed__3_value),LEAN_SCALAR_PTR_LITERAL(40, 156, 123, 198, 25, 139, 227, 231)}};
static const lean_object* lp_M157Amounts_M157_atBound___closed__4 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__4_value;
static const lean_string_object lp_M157Amounts_M157_atBound___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Option"};
static const lean_object* lp_M157Amounts_M157_atBound___closed__5 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__5_value;
static const lean_string_object lp_M157Amounts_M157_atBound___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* lp_M157Amounts_M157_atBound___closed__6 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__6_value;
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_atBound___closed__5_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_atBound___closed__7_value_aux_0),((lean_object*)&lp_M157Amounts_M157_atBound___closed__6_value),LEAN_SCALAR_PTR_LITERAL(149, 114, 34, 228, 75, 195, 143, 131)}};
static const lean_object* lp_M157Amounts_M157_atBound___closed__7 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__7_value;
static const lean_string_object lp_M157Amounts_M157_atBound___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* lp_M157Amounts_M157_atBound___closed__8 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__8_value;
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_atBound___closed__8_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* lp_M157Amounts_M157_atBound___closed__9 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__9_value;
static lean_once_cell_t lp_M157Amounts_M157_atBound___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_atBound___closed__10;
static lean_once_cell_t lp_M157Amounts_M157_atBound___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_atBound___closed__11;
static lean_once_cell_t lp_M157Amounts_M157_atBound___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_atBound___closed__12;
static const lean_string_object lp_M157Amounts_M157_atBound___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NegFind"};
static const lean_object* lp_M157Amounts_M157_atBound___closed__13 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__13_value;
static const lean_string_object lp_M157Amounts_M157_atBound___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "rows"};
static const lean_object* lp_M157Amounts_M157_atBound___closed__14 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__14_value;
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_atBound___closed__15_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_atBound___closed__15_value_aux_1),((lean_object*)&lp_M157Amounts_M157_atBound___closed__13_value),LEAN_SCALAR_PTR_LITERAL(187, 192, 190, 0, 81, 236, 183, 210)}};
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_atBound___closed__15_value_aux_2),((lean_object*)&lp_M157Amounts_M157_atBound___closed__14_value),LEAN_SCALAR_PTR_LITERAL(222, 119, 26, 250, 106, 177, 11, 82)}};
static const lean_object* lp_M157Amounts_M157_atBound___closed__15 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__15_value;
static const lean_string_object lp_M157Amounts_M157_atBound___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "the guards at the bound"};
static const lean_object* lp_M157Amounts_M157_atBound___closed__16 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__16_value;
static lean_once_cell_t lp_M157Amounts_M157_atBound___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_atBound___closed__17;
static const lean_string_object lp_M157Amounts_M157_atBound___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "short"};
static const lean_object* lp_M157Amounts_M157_atBound___closed__18 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__18_value;
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_atBound___closed__18_value)}};
static const lean_object* lp_M157Amounts_M157_atBound___closed__19 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__19_value;
static const lean_string_object lp_M157Amounts_M157_atBound___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "open"};
static const lean_object* lp_M157Amounts_M157_atBound___closed__20 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__20_value;
static const lean_ctor_object lp_M157Amounts_M157_atBound___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_atBound___closed__20_value)}};
static const lean_object* lp_M157Amounts_M157_atBound___closed__21 = (const lean_object*)&lp_M157Amounts_M157_atBound___closed__21_value;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_atBound(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_M157_atBound___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M157Amounts_M157_claim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "amount\?"};
static const lean_object* lp_M157Amounts_M157_claim___closed__0 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__0_value;
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__1_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__1_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 253, 162, 25, 139, 163, 108, 1)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__1_value_aux_2),((lean_object*)&lp_M157Amounts_M157_claim___closed__0_value),LEAN_SCALAR_PTR_LITERAL(236, 61, 123, 29, 166, 131, 55, 155)}};
static const lean_object* lp_M157Amounts_M157_claim___closed__1 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__1_value;
static const lean_string_object lp_M157Amounts_M157_claim___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Except"};
static const lean_object* lp_M157Amounts_M157_claim___closed__2 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__2_value;
static const lean_string_object lp_M157Amounts_M157_claim___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ok"};
static const lean_object* lp_M157Amounts_M157_claim___closed__3 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__3_value;
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_claim___closed__2_value),LEAN_SCALAR_PTR_LITERAL(238, 113, 136, 33, 237, 151, 233, 210)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__4_value_aux_0),((lean_object*)&lp_M157Amounts_M157_claim___closed__3_value),LEAN_SCALAR_PTR_LITERAL(74, 14, 41, 241, 190, 206, 243, 19)}};
static const lean_object* lp_M157Amounts_M157_claim___closed__4 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__4_value;
static const lean_string_object lp_M157Amounts_M157_claim___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Withheld"};
static const lean_object* lp_M157Amounts_M157_claim___closed__5 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__5_value;
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__6_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__6_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 9, 242, 47, 240, 180, 205, 77)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__6_value_aux_2),((lean_object*)&lp_M157Amounts_M157_claim___closed__5_value),LEAN_SCALAR_PTR_LITERAL(32, 174, 9, 92, 41, 5, 186, 173)}};
static const lean_object* lp_M157Amounts_M157_claim___closed__6 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__6_value;
static lean_once_cell_t lp_M157Amounts_M157_claim___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_claim___closed__7;
static lean_once_cell_t lp_M157Amounts_M157_claim___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_claim___closed__8;
static lean_once_cell_t lp_M157Amounts_M157_claim___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_claim___closed__9;
static lean_once_cell_t lp_M157Amounts_M157_claim___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_claim___closed__10;
static const lean_string_object lp_M157Amounts_M157_claim___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Means"};
static const lean_object* lp_M157Amounts_M157_claim___closed__11 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__11_value;
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__12_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__12_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 253, 162, 25, 139, 163, 108, 1)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__12_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__12_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(183, 7, 101, 109, 223, 64, 108, 118)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__12_value_aux_3),((lean_object*)&lp_M157Amounts_M157_claim___closed__11_value),LEAN_SCALAR_PTR_LITERAL(152, 68, 241, 126, 143, 243, 43, 140)}};
static const lean_object* lp_M157Amounts_M157_claim___closed__12 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__12_value;
static const lean_string_object lp_M157Amounts_M157_claim___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "amount_ok"};
static const lean_object* lp_M157Amounts_M157_claim___closed__13 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__13_value;
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__14_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__14_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__14_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 253, 162, 25, 139, 163, 108, 1)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__14_value_aux_2),((lean_object*)&lp_M157Amounts_M157_claim___closed__13_value),LEAN_SCALAR_PTR_LITERAL(188, 197, 82, 120, 201, 14, 251, 185)}};
static const lean_object* lp_M157Amounts_M157_claim___closed__14 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__14_value;
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__7_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_object* lp_M157Amounts_M157_claim___closed__15 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__15_value;
static lean_once_cell_t lp_M157Amounts_M157_claim___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_claim___closed__16;
static lean_once_cell_t lp_M157Amounts_M157_claim___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_claim___closed__17;
static lean_once_cell_t lp_M157Amounts_M157_claim___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_claim___closed__18;
static lean_once_cell_t lp_M157Amounts_M157_claim___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_claim___closed__19;
static const lean_string_object lp_M157Amounts_M157_claim___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "some"};
static const lean_object* lp_M157Amounts_M157_claim___closed__20 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__20_value;
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_atBound___closed__5_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object lp_M157Amounts_M157_claim___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_claim___closed__21_value_aux_0),((lean_object*)&lp_M157Amounts_M157_claim___closed__20_value),LEAN_SCALAR_PTR_LITERAL(89, 148, 40, 55, 221, 242, 231, 67)}};
static const lean_object* lp_M157Amounts_M157_claim___closed__21 = (const lean_object*)&lp_M157Amounts_M157_claim___closed__21_value;
static lean_once_cell_t lp_M157Amounts_M157_claim___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_claim___closed__22;
static lean_once_cell_t lp_M157Amounts_M157_claim___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_claim___closed__23;
static lean_once_cell_t lp_M157Amounts_M157_claim___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_claim___closed__24;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_claim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_M157_claim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_List_mapTR_loop___at___00M157_ending_spec__1(lean_object*, lean_object*);
static const lean_ctor_object lp_M157Amounts_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1_spec__3___closed__0 = (const lean_object*)&lp_M157Amounts_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1_spec__3___closed__0_value;
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Prod"};
static const lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___closed__0_value;
static const lean_ctor_object lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_ctor_object lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___closed__1_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(117, 121, 37, 123, 104, 28, 189, 89)}};
static const lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___closed__1 = (const lean_object*)&lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___closed__1_value;
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0___closed__0 = (const lean_object*)&lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M157Amounts_M157_ending___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "explain\?"};
static const lean_object* lp_M157Amounts_M157_ending___closed__0 = (const lean_object*)&lp_M157Amounts_M157_ending___closed__0_value;
static const lean_ctor_object lp_M157Amounts_M157_ending___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_ending___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_ending___closed__1_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_ending___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_ending___closed__1_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 9, 242, 47, 240, 180, 205, 77)}};
static const lean_ctor_object lp_M157Amounts_M157_ending___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_ending___closed__1_value_aux_2),((lean_object*)&lp_M157Amounts_M157_ending___closed__0_value),LEAN_SCALAR_PTR_LITERAL(58, 128, 182, 17, 207, 135, 15, 46)}};
static const lean_object* lp_M157Amounts_M157_ending___closed__1 = (const lean_object*)&lp_M157Amounts_M157_ending___closed__1_value;
static const lean_string_object lp_M157Amounts_M157_ending___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toOption"};
static const lean_object* lp_M157Amounts_M157_ending___closed__2 = (const lean_object*)&lp_M157Amounts_M157_ending___closed__2_value;
static const lean_ctor_object lp_M157Amounts_M157_ending___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_claim___closed__2_value),LEAN_SCALAR_PTR_LITERAL(238, 113, 136, 33, 237, 151, 233, 210)}};
static const lean_ctor_object lp_M157Amounts_M157_ending___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_ending___closed__3_value_aux_0),((lean_object*)&lp_M157Amounts_M157_ending___closed__2_value),LEAN_SCALAR_PTR_LITERAL(133, 31, 25, 230, 39, 218, 221, 224)}};
static const lean_object* lp_M157Amounts_M157_ending___closed__3 = (const lean_object*)&lp_M157Amounts_M157_ending___closed__3_value;
static const lean_string_object lp_M157Amounts_M157_ending___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "input "};
static const lean_object* lp_M157Amounts_M157_ending___closed__4 = (const lean_object*)&lp_M157Amounts_M157_ending___closed__4_value;
static lean_once_cell_t lp_M157Amounts_M157_ending___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_ending___closed__5;
static const lean_string_object lp_M157Amounts_M157_ending___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = " can't be read"};
static const lean_object* lp_M157Amounts_M157_ending___closed__6 = (const lean_object*)&lp_M157Amounts_M157_ending___closed__6_value;
static lean_once_cell_t lp_M157Amounts_M157_ending___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_ending___closed__7;
static const lean_string_object lp_M157Amounts_M157_ending___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "fault: "};
static const lean_object* lp_M157Amounts_M157_ending___closed__8 = (const lean_object*)&lp_M157Amounts_M157_ending___closed__8_value;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_ending(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_M157_ending___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_List_mapM_loop___at___00M157_reply_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_List_mapM_loop___at___00M157_reply_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_M157Amounts_List_any___at___00M157_reply_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_List_any___at___00M157_reply_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3_spec__4___boxed(lean_object*, lean_object*);
static const lean_ctor_object lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3___closed__0 = (const lean_object*)&lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3___closed__0_value;
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M157Amounts_M157_reply___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "yes"};
static const lean_object* lp_M157Amounts_M157_reply___closed__0 = (const lean_object*)&lp_M157Amounts_M157_reply___closed__0_value;
static const lean_string_object lp_M157Amounts_M157_reply___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "no"};
static const lean_object* lp_M157Amounts_M157_reply___closed__1 = (const lean_object*)&lp_M157Amounts_M157_reply___closed__1_value;
static const lean_ctor_object lp_M157Amounts_M157_reply___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_reply___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_reply___closed__2_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_reply___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_reply___closed__2_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 9, 242, 47, 240, 180, 205, 77)}};
static const lean_ctor_object lp_M157Amounts_M157_reply___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_reply___closed__2_value_aux_2),((lean_object*)&lp_M157Amounts_M157_instToJsonReply_toJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(173, 7, 249, 192, 65, 252, 202, 134)}};
static const lean_object* lp_M157Amounts_M157_reply___closed__2 = (const lean_object*)&lp_M157Amounts_M157_reply___closed__2_value;
static const lean_string_object lp_M157Amounts_M157_reply___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "length"};
static const lean_object* lp_M157Amounts_M157_reply___closed__3 = (const lean_object*)&lp_M157Amounts_M157_reply___closed__3_value;
static const lean_ctor_object lp_M157Amounts_M157_reply___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__7_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object lp_M157Amounts_M157_reply___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_reply___closed__4_value_aux_0),((lean_object*)&lp_M157Amounts_M157_reply___closed__3_value),LEAN_SCALAR_PTR_LITERAL(43, 95, 29, 103, 198, 8, 79, 225)}};
static const lean_object* lp_M157Amounts_M157_reply___closed__4 = (const lean_object*)&lp_M157Amounts_M157_reply___closed__4_value;
static const lean_string_object lp_M157Amounts_M157_reply___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "the number of inputs"};
static const lean_object* lp_M157Amounts_M157_reply___closed__5 = (const lean_object*)&lp_M157Amounts_M157_reply___closed__5_value;
static lean_once_cell_t lp_M157Amounts_M157_reply___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_reply___closed__6;
static const lean_string_object lp_M157Amounts_M157_reply___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "weighted\?"};
static const lean_object* lp_M157Amounts_M157_reply___closed__7 = (const lean_object*)&lp_M157Amounts_M157_reply___closed__7_value;
static const lean_ctor_object lp_M157Amounts_M157_reply___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M157Amounts_M157_reply___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_reply___closed__8_value_aux_0),((lean_object*)&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M157Amounts_M157_reply___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_reply___closed__8_value_aux_1),((lean_object*)&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 9, 242, 47, 240, 180, 205, 77)}};
static const lean_ctor_object lp_M157Amounts_M157_reply___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M157Amounts_M157_reply___closed__8_value_aux_2),((lean_object*)&lp_M157Amounts_M157_reply___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 191, 97, 143, 67, 190, 152, 73)}};
static const lean_object* lp_M157Amounts_M157_reply___closed__8 = (const lean_object*)&lp_M157Amounts_M157_reply___closed__8_value;
static const lean_string_object lp_M157Amounts_M157_reply___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "the inequality"};
static const lean_object* lp_M157Amounts_M157_reply___closed__9 = (const lean_object*)&lp_M157Amounts_M157_reply___closed__9_value;
static lean_once_cell_t lp_M157Amounts_M157_reply___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M157Amounts_M157_reply___closed__10;
LEAN_EXPORT lean_object* lp_M157Amounts_M157_reply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts_M157_reply___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M157Amounts_commandM157__ask_____00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "commandM157_ask__"};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__0 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__0_value;
static const lean_ctor_object lp_M157Amounts_commandM157__ask_____00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(159, 40, 65, 242, 25, 136, 174, 193)}};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__1 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__1_value;
static const lean_string_object lp_M157Amounts_commandM157__ask_____00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__2 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__2_value;
static const lean_ctor_object lp_M157Amounts_commandM157__ask_____00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__3 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__3_value;
static const lean_string_object lp_M157Amounts_commandM157__ask_____00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "m157_ask "};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__4 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__4_value;
static const lean_ctor_object lp_M157Amounts_commandM157__ask_____00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__4_value)}};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__5 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__5_value;
static const lean_string_object lp_M157Amounts_commandM157__ask_____00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__6 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__6_value;
static const lean_ctor_object lp_M157Amounts_commandM157__ask_____00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__6_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__7 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__7_value;
static const lean_ctor_object lp_M157Amounts_commandM157__ask_____00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__7_value)}};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__8 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__8_value;
static const lean_ctor_object lp_M157Amounts_commandM157__ask_____00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__3_value),((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__5_value),((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__8_value)}};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__9 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__9_value;
static const lean_string_object lp_M157Amounts_commandM157__ask_____00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__10 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__10_value;
static const lean_ctor_object lp_M157Amounts_commandM157__ask_____00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__10_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__11 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__11_value;
static const lean_ctor_object lp_M157Amounts_commandM157__ask_____00__closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__12 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__12_value;
static const lean_ctor_object lp_M157Amounts_commandM157__ask_____00__closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__3_value),((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__9_value),((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__12_value)}};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__13 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__13_value;
static const lean_ctor_object lp_M157Amounts_commandM157__ask_____00__closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__1_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__13_value)}};
static const lean_object* lp_M157Amounts_commandM157__ask_____00__closed__14 = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__14_value;
LEAN_EXPORT const lean_object* lp_M157Amounts_commandM157__ask____ = (const lean_object*)&lp_M157Amounts_commandM157__ask_____00__closed__14_value;
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "M157\t"};
static const lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__0 = (const lean_object*)&lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__0_value;
static const lean_string_object lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "key"};
static const lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__1 = (const lean_object*)&lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__1_value;
static const lean_string_object lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "reply"};
static const lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__2 = (const lean_object*)&lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__2_value;
static const lean_string_object lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "error: "};
static const lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__3 = (const lean_object*)&lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__3_value;
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___closed__0 = (const lean_object*)&lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___closed__0_value;
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_lp_M157Amounts_M157_equal(void){
_start:
{
lean_object* v___x_6_; lean_object* v_joined_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_6_ = lp_KicsLean_Cleap_Bridge_NegFind_limits;
v_joined_7_ = lean_ctor_get(v___x_6_, 0);
v___x_8_ = ((lean_object*)(lp_M157Amounts_M157_equal___closed__1));
lean_inc_ref(v_joined_7_);
v___x_9_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_9_, 0, v_joined_7_);
lean_ctor_set(v___x_9_, 1, v___x_8_);
return v___x_9_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__6(void){
_start:
{
lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_21_ = lean_box(0);
v___x_22_ = ((lean_object*)(lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__5));
v___x_23_ = l_Lean_Expr_const___override(v___x_22_, v___x_21_);
return v___x_23_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__9(void){
_start:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_31_ = lean_box(0);
v___x_32_ = ((lean_object*)(lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__8));
v___x_33_ = l_Lean_Expr_const___override(v___x_32_, v___x_31_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr(uint8_t v_x_34_){
_start:
{
if (v_x_34_ == 0)
{
lean_object* v___x_35_; 
v___x_35_ = lean_obj_once(&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__6, &lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__6_once, _init_lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__6);
return v___x_35_;
}
else
{
lean_object* v___x_36_; 
v___x_36_ = lean_obj_once(&lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__9, &lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__9_once, _init_lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__9);
return v___x_36_;
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprSide__amounts_toExpr___boxed(lean_object* v_x_37_){
_start:
{
uint8_t v_x_98__boxed_38_; lean_object* v_res_39_; 
v_x_98__boxed_38_ = lean_unbox(v_x_37_);
v_res_39_ = lp_M157Amounts_M157_instToExprSide__amounts_toExpr(v_x_98__boxed_38_);
return v_res_39_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprSide__amounts___closed__2(void){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_46_ = lean_box(0);
v___x_47_ = ((lean_object*)(lp_M157Amounts_M157_instToExprSide__amounts___closed__1));
v___x_48_ = l_Lean_Expr_const___override(v___x_47_, v___x_46_);
return v___x_48_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprSide__amounts___closed__3(void){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_49_ = lean_obj_once(&lp_M157Amounts_M157_instToExprSide__amounts___closed__2, &lp_M157Amounts_M157_instToExprSide__amounts___closed__2_once, _init_lp_M157Amounts_M157_instToExprSide__amounts___closed__2);
v___x_50_ = ((lean_object*)(lp_M157Amounts_M157_instToExprSide__amounts___closed__0));
v___x_51_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_51_, 0, v___x_50_);
lean_ctor_set(v___x_51_, 1, v___x_49_);
return v___x_51_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprSide__amounts(void){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = lean_obj_once(&lp_M157Amounts_M157_instToExprSide__amounts___closed__3, &lp_M157Amounts_M157_instToExprSide__amounts___closed__3_once, _init_lp_M157Amounts_M157_instToExprSide__amounts___closed__3);
return v___x_52_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__4(void){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_62_ = lean_box(0);
v___x_63_ = ((lean_object*)(lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3));
v___x_64_ = l_Lean_Expr_const___override(v___x_63_, v___x_62_);
return v___x_64_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__5(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = lean_unsigned_to_nat(0u);
v___x_66_ = lean_nat_to_int(v___x_65_);
return v___x_66_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__9(void){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = lean_unsigned_to_nat(0u);
v___x_73_ = l_Lean_Level_ofNat(v___x_72_);
return v___x_73_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__10(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_74_ = lean_box(0);
v___x_75_ = lean_obj_once(&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__9, &lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__9_once, _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__9);
v___x_76_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
lean_ctor_set(v___x_76_, 1, v___x_74_);
return v___x_76_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__11(void){
_start:
{
lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_77_ = lean_obj_once(&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__10, &lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__10_once, _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__10);
v___x_78_ = ((lean_object*)(lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__8));
v___x_79_ = l_Lean_Expr_const___override(v___x_78_, v___x_77_);
return v___x_79_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__14(void){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_83_ = lean_box(0);
v___x_84_ = ((lean_object*)(lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__13));
v___x_85_ = l_Lean_Expr_const___override(v___x_84_, v___x_83_);
return v___x_85_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__17(void){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_90_ = lean_box(0);
v___x_91_ = ((lean_object*)(lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__16));
v___x_92_ = l_Lean_Expr_const___override(v___x_91_, v___x_90_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprBound__amounts_toExpr(lean_object* v_x_93_){
_start:
{
lean_object* v_input_94_; uint8_t v_side_95_; lean_object* v_number_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; uint8_t v___x_103_; 
v_input_94_ = lean_ctor_get(v_x_93_, 0);
lean_inc(v_input_94_);
v_side_95_ = lean_ctor_get_uint8(v_x_93_, sizeof(void*)*2);
v_number_96_ = lean_ctor_get(v_x_93_, 1);
lean_inc(v_number_96_);
lean_dec_ref(v_x_93_);
v___x_97_ = lean_obj_once(&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__4, &lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__4_once, _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__4);
v___x_98_ = l_Lean_mkNatLit(v_input_94_);
v___x_99_ = l_Lean_Expr_app___override(v___x_97_, v___x_98_);
v___x_100_ = lp_M157Amounts_M157_instToExprSide__amounts_toExpr(v_side_95_);
v___x_101_ = l_Lean_Expr_app___override(v___x_99_, v___x_100_);
v___x_102_ = lean_obj_once(&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__5, &lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__5_once, _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__5);
v___x_103_ = lean_int_dec_le(v___x_102_, v_number_96_);
if (v___x_103_ == 0)
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_104_ = lean_obj_once(&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__11, &lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__11_once, _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__11);
v___x_105_ = lean_obj_once(&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__14, &lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__14_once, _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__14);
v___x_106_ = lean_obj_once(&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__17, &lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__17_once, _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__17);
v___x_107_ = lean_int_neg(v_number_96_);
lean_dec(v_number_96_);
v___x_108_ = l_Int_toNat(v___x_107_);
lean_dec(v___x_107_);
v___x_109_ = l_Lean_instToExprInt_mkNat(v___x_108_);
v___x_110_ = l_Lean_mkApp3(v___x_104_, v___x_105_, v___x_106_, v___x_109_);
v___x_111_ = l_Lean_Expr_app___override(v___x_101_, v___x_110_);
return v___x_111_;
}
else
{
lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_112_ = l_Int_toNat(v_number_96_);
lean_dec(v_number_96_);
v___x_113_ = l_Lean_instToExprInt_mkNat(v___x_112_);
v___x_114_ = l_Lean_Expr_app___override(v___x_101_, v___x_113_);
return v___x_114_;
}
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprBound__amounts___closed__2(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_121_ = lean_box(0);
v___x_122_ = ((lean_object*)(lp_M157Amounts_M157_instToExprBound__amounts___closed__1));
v___x_123_ = l_Lean_Expr_const___override(v___x_122_, v___x_121_);
return v___x_123_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprBound__amounts___closed__3(void){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_124_ = lean_obj_once(&lp_M157Amounts_M157_instToExprBound__amounts___closed__2, &lp_M157Amounts_M157_instToExprBound__amounts___closed__2_once, _init_lp_M157Amounts_M157_instToExprBound__amounts___closed__2);
v___x_125_ = ((lean_object*)(lp_M157Amounts_M157_instToExprBound__amounts___closed__0));
v___x_126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_126_, 0, v___x_125_);
lean_ctor_set(v___x_126_, 1, v___x_124_);
return v___x_126_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprBound__amounts(void){
_start:
{
lean_object* v___x_127_; 
v___x_127_ = lean_obj_once(&lp_M157Amounts_M157_instToExprBound__amounts___closed__3, &lp_M157Amounts_M157_instToExprBound__amounts___closed__3_once, _init_lp_M157Amounts_M157_instToExprBound__amounts___closed__3);
return v___x_127_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__2(void){
_start:
{
lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_135_ = lean_box(0);
v___x_136_ = ((lean_object*)(lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1));
v___x_137_ = l_Lean_Expr_const___override(v___x_136_, v___x_135_);
return v___x_137_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr(lean_object* v_x_138_){
_start:
{
lean_object* v_bound_139_; lean_object* v_amount_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v_bound_139_ = lean_ctor_get(v_x_138_, 0);
lean_inc_ref(v_bound_139_);
v_amount_140_ = lean_ctor_get(v_x_138_, 1);
lean_inc(v_amount_140_);
lean_dec_ref(v_x_138_);
v___x_141_ = lean_obj_once(&lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__2, &lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__2_once, _init_lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__2);
v___x_142_ = lp_M157Amounts_M157_instToExprBound__amounts_toExpr(v_bound_139_);
v___x_143_ = l_Lean_Expr_app___override(v___x_141_, v___x_142_);
v___x_144_ = l_Lean_mkNatLit(v_amount_140_);
v___x_145_ = l_Lean_Expr_app___override(v___x_143_, v___x_144_);
return v___x_145_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprShortfall__amounts___closed__2(void){
_start:
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_152_ = lean_box(0);
v___x_153_ = ((lean_object*)(lp_M157Amounts_M157_instToExprShortfall__amounts___closed__1));
v___x_154_ = l_Lean_Expr_const___override(v___x_153_, v___x_152_);
return v___x_154_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprShortfall__amounts___closed__3(void){
_start:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_155_ = lean_obj_once(&lp_M157Amounts_M157_instToExprShortfall__amounts___closed__2, &lp_M157Amounts_M157_instToExprShortfall__amounts___closed__2_once, _init_lp_M157Amounts_M157_instToExprShortfall__amounts___closed__2);
v___x_156_ = ((lean_object*)(lp_M157Amounts_M157_instToExprShortfall__amounts___closed__0));
v___x_157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_157_, 0, v___x_156_);
lean_ctor_set(v___x_157_, 1, v___x_155_);
return v___x_157_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprShortfall__amounts(void){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = lean_obj_once(&lp_M157Amounts_M157_instToExprShortfall__amounts___closed__3, &lp_M157Amounts_M157_instToExprShortfall__amounts___closed__3_once, _init_lp_M157Amounts_M157_instToExprShortfall__amounts___closed__3);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00M157_instToExprAmount__amounts_toExpr_spec__0(lean_object* v_nilFn_159_, lean_object* v_consFn_160_, lean_object* v_x_161_){
_start:
{
if (lean_obj_tag(v_x_161_) == 0)
{
lean_dec_ref(v_consFn_160_);
lean_inc_ref(v_nilFn_159_);
return v_nilFn_159_;
}
else
{
lean_object* v_head_162_; lean_object* v_tail_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
v_head_162_ = lean_ctor_get(v_x_161_, 0);
lean_inc(v_head_162_);
v_tail_163_ = lean_ctor_get(v_x_161_, 1);
lean_inc(v_tail_163_);
lean_dec_ref_known(v_x_161_, 2);
v___x_164_ = lp_M157Amounts_M157_instToExprBound__amounts_toExpr(v_head_162_);
lean_inc_ref(v_consFn_160_);
v___x_165_ = lp_M157Amounts___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00M157_instToExprAmount__amounts_toExpr_spec__0(v_nilFn_159_, v_consFn_160_, v_tail_163_);
v___x_166_ = l_Lean_mkAppB(v_consFn_160_, v___x_164_, v___x_165_);
return v___x_166_;
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00M157_instToExprAmount__amounts_toExpr_spec__0___boxed(lean_object* v_nilFn_167_, lean_object* v_consFn_168_, lean_object* v_x_169_){
_start:
{
lean_object* v_res_170_; 
v_res_170_ = lp_M157Amounts___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00M157_instToExprAmount__amounts_toExpr_spec__0(v_nilFn_167_, v_consFn_168_, v_x_169_);
lean_dec_ref(v_nilFn_167_);
return v_res_170_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__4(void){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_180_ = lean_box(0);
v___x_181_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__3));
v___x_182_ = l_Lean_Expr_const___override(v___x_181_, v___x_180_);
return v___x_182_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__6(void){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; 
v___x_189_ = lean_box(0);
v___x_190_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__5));
v___x_191_ = l_Lean_Expr_const___override(v___x_190_, v___x_189_);
return v___x_191_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__11(void){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_200_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__10));
v___x_201_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__9));
v___x_202_ = l_Lean_Expr_const___override(v___x_201_, v___x_200_);
return v___x_202_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__12(void){
_start:
{
lean_object* v_type_203_; lean_object* v___x_204_; lean_object* v_nil_205_; 
v_type_203_ = lean_obj_once(&lp_M157Amounts_M157_instToExprBound__amounts___closed__2, &lp_M157Amounts_M157_instToExprBound__amounts___closed__2_once, _init_lp_M157Amounts_M157_instToExprBound__amounts___closed__2);
v___x_204_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__11, &lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__11_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__11);
v_nil_205_ = l_Lean_Expr_app___override(v___x_204_, v_type_203_);
return v_nil_205_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__15(void){
_start:
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_210_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__10));
v___x_211_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__14));
v___x_212_ = l_Lean_Expr_const___override(v___x_211_, v___x_210_);
return v___x_212_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__16(void){
_start:
{
lean_object* v_type_213_; lean_object* v___x_214_; lean_object* v_cons_215_; 
v_type_213_ = lean_obj_once(&lp_M157Amounts_M157_instToExprBound__amounts___closed__2, &lp_M157Amounts_M157_instToExprBound__amounts___closed__2_once, _init_lp_M157Amounts_M157_instToExprBound__amounts___closed__2);
v___x_214_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__15, &lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__15_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__15);
v_cons_215_ = l_Lean_Expr_app___override(v___x_214_, v_type_213_);
return v_cons_215_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__19(void){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_223_ = lean_box(0);
v___x_224_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__18));
v___x_225_ = l_Lean_Expr_const___override(v___x_224_, v___x_223_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToExprAmount__amounts_toExpr(lean_object* v_x_226_){
_start:
{
switch(lean_obj_tag(v_x_226_))
{
case 0:
{
lean_object* v_s_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v_s_227_ = lean_ctor_get(v_x_226_, 0);
lean_inc_ref(v_s_227_);
lean_dec_ref_known(v_x_226_, 1);
v___x_228_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__4, &lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__4_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__4);
v___x_229_ = lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr(v_s_227_);
v___x_230_ = l_Lean_Expr_app___override(v___x_228_, v___x_229_);
return v___x_230_;
}
case 1:
{
lean_object* v_as_231_; lean_object* v_s_232_; lean_object* v___x_233_; lean_object* v_nil_234_; lean_object* v_cons_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v_as_231_ = lean_ctor_get(v_x_226_, 0);
lean_inc(v_as_231_);
v_s_232_ = lean_ctor_get(v_x_226_, 1);
lean_inc_ref(v_s_232_);
lean_dec_ref_known(v_x_226_, 2);
v___x_233_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__6, &lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__6_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__6);
v_nil_234_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__12, &lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__12_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__12);
v_cons_235_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__16, &lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__16_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__16);
v___x_236_ = lp_M157Amounts___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00M157_instToExprAmount__amounts_toExpr_spec__0(v_nil_234_, v_cons_235_, v_as_231_);
v___x_237_ = l_Lean_Expr_app___override(v___x_233_, v___x_236_);
v___x_238_ = lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr(v_s_232_);
v___x_239_ = l_Lean_Expr_app___override(v___x_237_, v___x_238_);
return v___x_239_;
}
default: 
{
lean_object* v_as_240_; lean_object* v_b_241_; lean_object* v___x_242_; lean_object* v_nil_243_; lean_object* v_cons_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v_as_240_ = lean_ctor_get(v_x_226_, 0);
lean_inc(v_as_240_);
v_b_241_ = lean_ctor_get(v_x_226_, 1);
lean_inc_ref(v_b_241_);
lean_dec_ref_known(v_x_226_, 2);
v___x_242_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__19, &lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__19_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__19);
v_nil_243_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__12, &lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__12_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__12);
v_cons_244_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__16, &lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__16_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__16);
v___x_245_ = lp_M157Amounts___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00M157_instToExprAmount__amounts_toExpr_spec__0(v_nil_243_, v_cons_244_, v_as_240_);
v___x_246_ = l_Lean_Expr_app___override(v___x_242_, v___x_245_);
v___x_247_ = lp_M157Amounts_M157_instToExprBound__amounts_toExpr(v_b_241_);
v___x_248_ = l_Lean_Expr_app___override(v___x_246_, v___x_247_);
return v___x_248_;
}
}
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprAmount__amounts___closed__2(void){
_start:
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_255_ = lean_box(0);
v___x_256_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts___closed__1));
v___x_257_ = l_Lean_Expr_const___override(v___x_256_, v___x_255_);
return v___x_257_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprAmount__amounts___closed__3(void){
_start:
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_258_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts___closed__2, &lp_M157Amounts_M157_instToExprAmount__amounts___closed__2_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts___closed__2);
v___x_259_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts___closed__0));
v___x_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
lean_ctor_set(v___x_260_, 1, v___x_258_);
return v___x_260_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instToExprAmount__amounts(void){
_start:
{
lean_object* v___x_261_; 
v___x_261_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts___closed__3, &lp_M157Amounts_M157_instToExprAmount__amounts___closed__3_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts___closed__3);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprSide__amounts___lam__0(lean_object* v___x_276_, lean_object* v_x_277_, lean_object* v_e_278_){
_start:
{
lean_object* v___y_280_; lean_object* v___x_283_; 
v___x_283_ = l_Lean_Expr_constName_x3f(v_e_278_);
if (lean_obj_tag(v___x_283_) == 0)
{
lean_object* v___x_284_; 
v___x_284_ = lean_box(0);
v___y_280_ = v___x_284_;
goto v___jp_279_;
}
else
{
lean_object* v_val_285_; 
v_val_285_ = lean_ctor_get(v___x_283_, 0);
lean_inc(v_val_285_);
lean_dec_ref_known(v___x_283_, 1);
v___y_280_ = v_val_285_;
goto v___jp_279_;
}
v___jp_279_:
{
lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_281_ = ((lean_object*)(lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__3));
v___x_282_ = l_List_lookup___redArg(v___x_276_, v___y_280_, v___x_281_);
return v___x_282_;
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___boxed(lean_object* v___x_286_, lean_object* v_x_287_, lean_object* v_e_288_){
_start:
{
lean_object* v_res_289_; 
v_res_289_ = lp_M157Amounts_M157_instFromExprSide__amounts___lam__0(v___x_286_, v_x_287_, v_e_288_);
lean_dec_ref(v_e_288_);
lean_dec(v_x_287_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprBound__amounts___lam__0(lean_object* v___x_294_, lean_object* v_k_295_, lean_object* v_e_296_){
_start:
{
lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_297_ = ((lean_object*)(lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3));
v___x_298_ = lean_unsigned_to_nat(0u);
v___x_299_ = lean_unsigned_to_nat(3u);
v___x_300_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v_e_296_, v___x_297_, v___x_298_, v___x_299_);
if (lean_obj_tag(v___x_300_) == 0)
{
lean_object* v___x_301_; 
v___x_301_ = lean_box(0);
return v___x_301_;
}
else
{
lean_object* v_val_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
v_val_302_ = lean_ctor_get(v___x_300_, 0);
lean_inc(v_val_302_);
lean_dec_ref_known(v___x_300_, 1);
v___x_303_ = lean_array_get_borrowed(v___x_294_, v_val_302_, v___x_298_);
lean_inc(v___x_303_);
v___x_304_ = l_Lean_Expr_rawNatLit_x3f(v___x_303_);
if (lean_obj_tag(v___x_304_) == 0)
{
lean_object* v___x_305_; 
lean_dec(v_val_302_);
v___x_305_ = lean_box(0);
return v___x_305_;
}
else
{
lean_object* v_val_306_; lean_object* v___x_307_; lean_object* v___y_309_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v_val_306_ = lean_ctor_get(v___x_304_, 0);
lean_inc(v_val_306_);
lean_dec_ref_known(v___x_304_, 1);
v___x_307_ = ((lean_object*)(lp_M157Amounts_M157_instFromExprSide__amounts___closed__0));
v___x_328_ = lean_unsigned_to_nat(1u);
v___x_329_ = lean_array_get_borrowed(v___x_294_, v_val_302_, v___x_328_);
v___x_330_ = l_Lean_Expr_constName_x3f(v___x_329_);
if (lean_obj_tag(v___x_330_) == 0)
{
lean_object* v___x_331_; 
v___x_331_ = lean_box(0);
v___y_309_ = v___x_331_;
goto v___jp_308_;
}
else
{
lean_object* v_val_332_; 
v_val_332_ = lean_ctor_get(v___x_330_, 0);
lean_inc(v_val_332_);
lean_dec_ref_known(v___x_330_, 1);
v___y_309_ = v_val_332_;
goto v___jp_308_;
}
v___jp_308_:
{
lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_310_ = ((lean_object*)(lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__3));
v___x_311_ = l_List_lookup___redArg(v___x_307_, v___y_309_, v___x_310_);
if (lean_obj_tag(v___x_311_) == 0)
{
lean_object* v___x_312_; 
lean_dec(v_val_306_);
lean_dec(v_val_302_);
v___x_312_ = lean_box(0);
return v___x_312_;
}
else
{
lean_object* v_val_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v_val_313_ = lean_ctor_get(v___x_311_, 0);
lean_inc(v_val_313_);
lean_dec_ref_known(v___x_311_, 1);
v___x_314_ = lean_unsigned_to_nat(2u);
v___x_315_ = lean_array_get(v___x_294_, v_val_302_, v___x_314_);
lean_dec(v_val_302_);
v___x_316_ = lp_KicsLean_Cleap_Bridge_NegShow_Decode_Int(v_k_295_, v___x_315_);
if (lean_obj_tag(v___x_316_) == 0)
{
lean_object* v___x_317_; 
lean_dec(v_val_313_);
lean_dec(v_val_306_);
v___x_317_ = lean_box(0);
return v___x_317_;
}
else
{
lean_object* v_val_318_; lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_327_; 
v_val_318_ = lean_ctor_get(v___x_316_, 0);
v_isSharedCheck_327_ = !lean_is_exclusive(v___x_316_);
if (v_isSharedCheck_327_ == 0)
{
v___x_320_ = v___x_316_;
v_isShared_321_ = v_isSharedCheck_327_;
goto v_resetjp_319_;
}
else
{
lean_inc(v_val_318_);
lean_dec(v___x_316_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_327_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v___x_322_; uint8_t v___x_323_; lean_object* v___x_325_; 
v___x_322_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_322_, 0, v_val_306_);
lean_ctor_set(v___x_322_, 1, v_val_318_);
v___x_323_ = lean_unbox(v_val_313_);
lean_dec(v_val_313_);
lean_ctor_set_uint8(v___x_322_, sizeof(void*)*2, v___x_323_);
if (v_isShared_321_ == 0)
{
lean_ctor_set(v___x_320_, 0, v___x_322_);
v___x_325_ = v___x_320_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v___x_322_);
v___x_325_ = v_reuseFailAlloc_326_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
return v___x_325_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprBound__amounts___lam__0___boxed(lean_object* v___x_333_, lean_object* v_k_334_, lean_object* v_e_335_){
_start:
{
lean_object* v_res_336_; 
v_res_336_ = lp_M157Amounts_M157_instFromExprBound__amounts___lam__0(v___x_333_, v_k_334_, v_e_335_);
lean_dec(v_k_334_);
lean_dec_ref(v___x_333_);
return v_res_336_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instFromExprBound__amounts___closed__0(void){
_start:
{
lean_object* v___x_337_; lean_object* v___f_338_; 
v___x_337_ = l_Lean_instInhabitedExpr;
v___f_338_ = lean_alloc_closure((void*)(lp_M157Amounts_M157_instFromExprBound__amounts___lam__0___boxed), 3, 1);
lean_closure_set(v___f_338_, 0, v___x_337_);
return v___f_338_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instFromExprBound__amounts(void){
_start:
{
lean_object* v___f_339_; 
v___f_339_ = lean_obj_once(&lp_M157Amounts_M157_instFromExprBound__amounts___closed__0, &lp_M157Amounts_M157_instFromExprBound__amounts___closed__0_once, _init_lp_M157Amounts_M157_instFromExprBound__amounts___closed__0);
return v___f_339_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprShortfall__amounts___lam__0(lean_object* v___x_340_, lean_object* v_k_341_, lean_object* v_e_342_){
_start:
{
lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; 
v___x_343_ = ((lean_object*)(lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1));
v___x_344_ = lean_unsigned_to_nat(0u);
v___x_345_ = lean_unsigned_to_nat(2u);
v___x_346_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v_e_342_, v___x_343_, v___x_344_, v___x_345_);
if (lean_obj_tag(v___x_346_) == 0)
{
lean_object* v___x_347_; 
v___x_347_ = lean_box(0);
return v___x_347_;
}
else
{
lean_object* v_val_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v_val_348_ = lean_ctor_get(v___x_346_, 0);
lean_inc(v_val_348_);
lean_dec_ref_known(v___x_346_, 1);
v___x_349_ = lean_array_get_borrowed(v___x_340_, v_val_348_, v___x_344_);
v___x_350_ = ((lean_object*)(lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3));
v___x_351_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_349_);
v___x_352_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v___x_349_, v___x_350_, v___x_344_, v___x_351_);
if (lean_obj_tag(v___x_352_) == 0)
{
lean_object* v___x_353_; 
lean_dec(v_val_348_);
v___x_353_ = lean_box(0);
return v___x_353_;
}
else
{
lean_object* v_val_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v_val_354_ = lean_ctor_get(v___x_352_, 0);
lean_inc(v_val_354_);
lean_dec_ref_known(v___x_352_, 1);
v___x_355_ = lean_array_get_borrowed(v___x_340_, v_val_354_, v___x_344_);
lean_inc(v___x_355_);
v___x_356_ = l_Lean_Expr_rawNatLit_x3f(v___x_355_);
if (lean_obj_tag(v___x_356_) == 0)
{
lean_object* v___x_357_; 
lean_dec(v_val_354_);
lean_dec(v_val_348_);
v___x_357_ = lean_box(0);
return v___x_357_;
}
else
{
lean_object* v_val_358_; lean_object* v___x_359_; lean_object* v___y_361_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
v_val_358_ = lean_ctor_get(v___x_356_, 0);
lean_inc(v_val_358_);
lean_dec_ref_known(v___x_356_, 1);
v___x_359_ = ((lean_object*)(lp_M157Amounts_M157_instFromExprSide__amounts___closed__0));
v___x_385_ = lean_unsigned_to_nat(1u);
v___x_386_ = lean_array_get_borrowed(v___x_340_, v_val_354_, v___x_385_);
v___x_387_ = l_Lean_Expr_constName_x3f(v___x_386_);
if (lean_obj_tag(v___x_387_) == 0)
{
lean_object* v___x_388_; 
v___x_388_ = lean_box(0);
v___y_361_ = v___x_388_;
goto v___jp_360_;
}
else
{
lean_object* v_val_389_; 
v_val_389_ = lean_ctor_get(v___x_387_, 0);
lean_inc(v_val_389_);
lean_dec_ref_known(v___x_387_, 1);
v___y_361_ = v_val_389_;
goto v___jp_360_;
}
v___jp_360_:
{
lean_object* v___x_362_; lean_object* v___x_363_; 
v___x_362_ = ((lean_object*)(lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__3));
v___x_363_ = l_List_lookup___redArg(v___x_359_, v___y_361_, v___x_362_);
if (lean_obj_tag(v___x_363_) == 0)
{
lean_object* v___x_364_; 
lean_dec(v_val_358_);
lean_dec(v_val_354_);
lean_dec(v_val_348_);
v___x_364_ = lean_box(0);
return v___x_364_;
}
else
{
lean_object* v_val_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v_val_365_ = lean_ctor_get(v___x_363_, 0);
lean_inc(v_val_365_);
lean_dec_ref_known(v___x_363_, 1);
v___x_366_ = lean_array_get(v___x_340_, v_val_354_, v___x_345_);
lean_dec(v_val_354_);
v___x_367_ = lp_KicsLean_Cleap_Bridge_NegShow_Decode_Int(v_k_341_, v___x_366_);
if (lean_obj_tag(v___x_367_) == 0)
{
lean_object* v___x_368_; 
lean_dec(v_val_365_);
lean_dec(v_val_358_);
lean_dec(v_val_348_);
v___x_368_ = lean_box(0);
return v___x_368_;
}
else
{
lean_object* v_val_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; 
v_val_369_ = lean_ctor_get(v___x_367_, 0);
lean_inc(v_val_369_);
lean_dec_ref_known(v___x_367_, 1);
v___x_370_ = lean_unsigned_to_nat(1u);
v___x_371_ = lean_array_get(v___x_340_, v_val_348_, v___x_370_);
lean_dec(v_val_348_);
v___x_372_ = l_Lean_Expr_rawNatLit_x3f(v___x_371_);
if (lean_obj_tag(v___x_372_) == 0)
{
lean_object* v___x_373_; 
lean_dec(v_val_369_);
lean_dec(v_val_365_);
lean_dec(v_val_358_);
v___x_373_ = lean_box(0);
return v___x_373_;
}
else
{
lean_object* v_val_374_; lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_384_; 
v_val_374_ = lean_ctor_get(v___x_372_, 0);
v_isSharedCheck_384_ = !lean_is_exclusive(v___x_372_);
if (v_isSharedCheck_384_ == 0)
{
v___x_376_ = v___x_372_;
v_isShared_377_ = v_isSharedCheck_384_;
goto v_resetjp_375_;
}
else
{
lean_inc(v_val_374_);
lean_dec(v___x_372_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_384_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v___x_378_; uint8_t v___x_379_; lean_object* v___x_380_; lean_object* v___x_382_; 
v___x_378_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_378_, 0, v_val_358_);
lean_ctor_set(v___x_378_, 1, v_val_369_);
v___x_379_ = lean_unbox(v_val_365_);
lean_dec(v_val_365_);
lean_ctor_set_uint8(v___x_378_, sizeof(void*)*2, v___x_379_);
v___x_380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_380_, 0, v___x_378_);
lean_ctor_set(v___x_380_, 1, v_val_374_);
if (v_isShared_377_ == 0)
{
lean_ctor_set(v___x_376_, 0, v___x_380_);
v___x_382_ = v___x_376_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v___x_380_);
v___x_382_ = v_reuseFailAlloc_383_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
return v___x_382_;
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
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instFromExprShortfall__amounts___lam__0___boxed(lean_object* v___x_390_, lean_object* v_k_391_, lean_object* v_e_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = lp_M157Amounts_M157_instFromExprShortfall__amounts___lam__0(v___x_390_, v_k_391_, v_e_392_);
lean_dec(v_k_391_);
lean_dec_ref(v___x_390_);
return v_res_393_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instFromExprShortfall__amounts___closed__0(void){
_start:
{
lean_object* v___x_394_; lean_object* v___f_395_; 
v___x_394_ = l_Lean_instInhabitedExpr;
v___f_395_ = lean_alloc_closure((void*)(lp_M157Amounts_M157_instFromExprShortfall__amounts___lam__0___boxed), 3, 1);
lean_closure_set(v___f_395_, 0, v___x_394_);
return v___f_395_;
}
}
static lean_object* _init_lp_M157Amounts_M157_instFromExprShortfall__amounts(void){
_start:
{
lean_object* v___f_396_; 
v___f_396_ = lean_obj_once(&lp_M157Amounts_M157_instFromExprShortfall__amounts___closed__0, &lp_M157Amounts_M157_instFromExprShortfall__amounts___closed__0_once, _init_lp_M157Amounts_M157_instFromExprShortfall__amounts___closed__0);
return v___f_396_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Lean_List_toJson___at___00M157_instToJsonEnding_toJson_spec__0(lean_object* v_a_397_){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; 
v___x_398_ = lean_array_mk(v_a_397_);
v___x_399_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v___x_398_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToJsonEnding_toJson(lean_object* v_x_407_){
_start:
{
lean_object* v_input_408_; lean_object* v_how_409_; uint8_t v_atLeast_410_; lean_object* v_number_411_; lean_object* v_amount_412_; lean_object* v_assumed_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; 
v_input_408_ = lean_ctor_get(v_x_407_, 0);
lean_inc(v_input_408_);
v_how_409_ = lean_ctor_get(v_x_407_, 1);
lean_inc_ref(v_how_409_);
v_atLeast_410_ = lean_ctor_get_uint8(v_x_407_, sizeof(void*)*5);
v_number_411_ = lean_ctor_get(v_x_407_, 2);
lean_inc(v_number_411_);
v_amount_412_ = lean_ctor_get(v_x_407_, 3);
lean_inc(v_amount_412_);
v_assumed_413_ = lean_ctor_get(v_x_407_, 4);
lean_inc(v_assumed_413_);
lean_dec_ref(v_x_407_);
v___x_414_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonEnding_toJson___closed__0));
v___x_415_ = l_Lean_JsonNumber_fromNat(v_input_408_);
v___x_416_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_416_, 0, v___x_415_);
v___x_417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_417_, 0, v___x_414_);
lean_ctor_set(v___x_417_, 1, v___x_416_);
v___x_418_ = lean_box(0);
v___x_419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_419_, 0, v___x_417_);
lean_ctor_set(v___x_419_, 1, v___x_418_);
v___x_420_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonEnding_toJson___closed__1));
v___x_421_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_421_, 0, v_how_409_);
v___x_422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_420_);
lean_ctor_set(v___x_422_, 1, v___x_421_);
v___x_423_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
lean_ctor_set(v___x_423_, 1, v___x_418_);
v___x_424_ = ((lean_object*)(lp_M157Amounts_M157_instToExprSide__amounts_toExpr___closed__7));
v___x_425_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_425_, 0, v_atLeast_410_);
v___x_426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_426_, 0, v___x_424_);
lean_ctor_set(v___x_426_, 1, v___x_425_);
v___x_427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_427_, 0, v___x_426_);
lean_ctor_set(v___x_427_, 1, v___x_418_);
v___x_428_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonEnding_toJson___closed__2));
v___x_429_ = l_Lean_JsonNumber_fromInt(v_number_411_);
v___x_430_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
v___x_431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_431_, 0, v___x_428_);
lean_ctor_set(v___x_431_, 1, v___x_430_);
v___x_432_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_432_, 0, v___x_431_);
lean_ctor_set(v___x_432_, 1, v___x_418_);
v___x_433_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonEnding_toJson___closed__3));
v___x_434_ = l_Lean_JsonNumber_fromNat(v_amount_412_);
v___x_435_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_435_, 0, v___x_434_);
v___x_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_433_);
lean_ctor_set(v___x_436_, 1, v___x_435_);
v___x_437_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_437_, 0, v___x_436_);
lean_ctor_set(v___x_437_, 1, v___x_418_);
v___x_438_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonEnding_toJson___closed__4));
v___x_439_ = lp_M157Amounts_Lean_List_toJson___at___00M157_instToJsonEnding_toJson_spec__0(v_assumed_413_);
v___x_440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_440_, 0, v___x_438_);
lean_ctor_set(v___x_440_, 1, v___x_439_);
v___x_441_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_441_, 0, v___x_440_);
lean_ctor_set(v___x_441_, 1, v___x_418_);
v___x_442_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_442_, 0, v___x_441_);
lean_ctor_set(v___x_442_, 1, v___x_418_);
v___x_443_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_443_, 0, v___x_437_);
lean_ctor_set(v___x_443_, 1, v___x_442_);
v___x_444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_444_, 0, v___x_432_);
lean_ctor_set(v___x_444_, 1, v___x_443_);
v___x_445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_445_, 0, v___x_427_);
lean_ctor_set(v___x_445_, 1, v___x_444_);
v___x_446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_446_, 0, v___x_423_);
lean_ctor_set(v___x_446_, 1, v___x_445_);
v___x_447_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_447_, 0, v___x_419_);
lean_ctor_set(v___x_447_, 1, v___x_446_);
v___x_448_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonEnding_toJson___closed__5));
v___x_449_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Server_Test_Runner_Client_instToJsonSubexprInfo_toJson_spec__1(v___x_447_, v___x_448_);
v___x_450_ = l_Lean_Json_mkObj(v___x_449_);
lean_dec(v___x_449_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00M157_instToJsonReply_toJson_spec__0_spec__0_spec__1(size_t v_sz_453_, size_t v_i_454_, lean_object* v_bs_455_){
_start:
{
uint8_t v___x_456_; 
v___x_456_ = lean_usize_dec_lt(v_i_454_, v_sz_453_);
if (v___x_456_ == 0)
{
return v_bs_455_;
}
else
{
lean_object* v_v_457_; lean_object* v___x_458_; lean_object* v_bs_x27_459_; lean_object* v___x_460_; size_t v___x_461_; size_t v___x_462_; lean_object* v___x_463_; 
v_v_457_ = lean_array_uget(v_bs_455_, v_i_454_);
v___x_458_ = lean_unsigned_to_nat(0u);
v_bs_x27_459_ = lean_array_uset(v_bs_455_, v_i_454_, v___x_458_);
v___x_460_ = lp_M157Amounts_M157_instToJsonEnding_toJson(v_v_457_);
v___x_461_ = ((size_t)1ULL);
v___x_462_ = lean_usize_add(v_i_454_, v___x_461_);
v___x_463_ = lean_array_uset(v_bs_x27_459_, v_i_454_, v___x_460_);
v_i_454_ = v___x_462_;
v_bs_455_ = v___x_463_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00M157_instToJsonReply_toJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_465_, lean_object* v_i_466_, lean_object* v_bs_467_){
_start:
{
size_t v_sz_boxed_468_; size_t v_i_boxed_469_; lean_object* v_res_470_; 
v_sz_boxed_468_ = lean_unbox_usize(v_sz_465_);
lean_dec(v_sz_465_);
v_i_boxed_469_ = lean_unbox_usize(v_i_466_);
lean_dec(v_i_466_);
v_res_470_ = lp_M157Amounts___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00M157_instToJsonReply_toJson_spec__0_spec__0_spec__1(v_sz_boxed_468_, v_i_boxed_469_, v_bs_467_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Lean_Array_toJson___at___00Lean_List_toJson___at___00M157_instToJsonReply_toJson_spec__0_spec__0(lean_object* v_a_471_){
_start:
{
size_t v_sz_472_; size_t v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v_sz_472_ = lean_array_size(v_a_471_);
v___x_473_ = ((size_t)0ULL);
v___x_474_ = lp_M157Amounts___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_List_toJson___at___00M157_instToJsonReply_toJson_spec__0_spec__0_spec__1(v_sz_472_, v___x_473_, v_a_471_);
v___x_475_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_475_, 0, v___x_474_);
return v___x_475_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Lean_List_toJson___at___00M157_instToJsonReply_toJson_spec__0(lean_object* v_a_476_){
_start:
{
lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_477_ = lean_array_mk(v_a_476_);
v___x_478_ = lp_M157Amounts_Lean_Array_toJson___at___00Lean_List_toJson___at___00M157_instToJsonReply_toJson_spec__0_spec__0(v___x_477_);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_instToJsonReply_toJson(lean_object* v_x_487_){
_start:
{
lean_object* v_said_488_; uint8_t v_value_489_; lean_object* v_inputs_490_; lean_object* v_derivation_491_; uint8_t v_divides_492_; lean_object* v_weighted_493_; lean_object* v_endings_494_; lean_object* v_ms_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; 
v_said_488_ = lean_ctor_get(v_x_487_, 0);
lean_inc_ref(v_said_488_);
v_value_489_ = lean_ctor_get_uint8(v_x_487_, sizeof(void*)*6);
v_inputs_490_ = lean_ctor_get(v_x_487_, 1);
lean_inc(v_inputs_490_);
v_derivation_491_ = lean_ctor_get(v_x_487_, 2);
lean_inc_ref(v_derivation_491_);
v_divides_492_ = lean_ctor_get_uint8(v_x_487_, sizeof(void*)*6 + 1);
v_weighted_493_ = lean_ctor_get(v_x_487_, 3);
lean_inc_ref(v_weighted_493_);
v_endings_494_ = lean_ctor_get(v_x_487_, 4);
lean_inc(v_endings_494_);
v_ms_495_ = lean_ctor_get(v_x_487_, 5);
lean_inc(v_ms_495_);
lean_dec_ref(v_x_487_);
v___x_496_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonReply_toJson___closed__0));
v___x_497_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_497_, 0, v_said_488_);
v___x_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_498_, 0, v___x_496_);
lean_ctor_set(v___x_498_, 1, v___x_497_);
v___x_499_ = lean_box(0);
v___x_500_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_500_, 0, v___x_498_);
lean_ctor_set(v___x_500_, 1, v___x_499_);
v___x_501_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonReply_toJson___closed__1));
v___x_502_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_502_, 0, v_value_489_);
v___x_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_501_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
v___x_504_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_504_, 0, v___x_503_);
lean_ctor_set(v___x_504_, 1, v___x_499_);
v___x_505_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonReply_toJson___closed__2));
v___x_506_ = l_Lean_JsonNumber_fromNat(v_inputs_490_);
v___x_507_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
v___x_508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_508_, 0, v___x_505_);
lean_ctor_set(v___x_508_, 1, v___x_507_);
v___x_509_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_509_, 0, v___x_508_);
lean_ctor_set(v___x_509_, 1, v___x_499_);
v___x_510_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonReply_toJson___closed__3));
v___x_511_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_511_, 0, v_derivation_491_);
v___x_512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_512_, 0, v___x_510_);
lean_ctor_set(v___x_512_, 1, v___x_511_);
v___x_513_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_513_, 0, v___x_512_);
lean_ctor_set(v___x_513_, 1, v___x_499_);
v___x_514_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonReply_toJson___closed__4));
v___x_515_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_515_, 0, v_divides_492_);
v___x_516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_516_, 0, v___x_514_);
lean_ctor_set(v___x_516_, 1, v___x_515_);
v___x_517_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_517_, 0, v___x_516_);
lean_ctor_set(v___x_517_, 1, v___x_499_);
v___x_518_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonReply_toJson___closed__5));
v___x_519_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_519_, 0, v_weighted_493_);
v___x_520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_520_, 0, v___x_518_);
lean_ctor_set(v___x_520_, 1, v___x_519_);
v___x_521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_521_, 0, v___x_520_);
lean_ctor_set(v___x_521_, 1, v___x_499_);
v___x_522_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonReply_toJson___closed__6));
v___x_523_ = lp_M157Amounts_Lean_List_toJson___at___00M157_instToJsonReply_toJson_spec__0(v_endings_494_);
v___x_524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_524_, 0, v___x_522_);
lean_ctor_set(v___x_524_, 1, v___x_523_);
v___x_525_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_525_, 0, v___x_524_);
lean_ctor_set(v___x_525_, 1, v___x_499_);
v___x_526_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonReply_toJson___closed__7));
v___x_527_ = l_Lean_JsonNumber_fromNat(v_ms_495_);
v___x_528_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_528_, 0, v___x_527_);
v___x_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_529_, 0, v___x_526_);
lean_ctor_set(v___x_529_, 1, v___x_528_);
v___x_530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
lean_ctor_set(v___x_530_, 1, v___x_499_);
v___x_531_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_531_, 0, v___x_530_);
lean_ctor_set(v___x_531_, 1, v___x_499_);
v___x_532_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_532_, 0, v___x_525_);
lean_ctor_set(v___x_532_, 1, v___x_531_);
v___x_533_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_533_, 0, v___x_521_);
lean_ctor_set(v___x_533_, 1, v___x_532_);
v___x_534_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_534_, 0, v___x_517_);
lean_ctor_set(v___x_534_, 1, v___x_533_);
v___x_535_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_535_, 0, v___x_513_);
lean_ctor_set(v___x_535_, 1, v___x_534_);
v___x_536_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_536_, 0, v___x_509_);
lean_ctor_set(v___x_536_, 1, v___x_535_);
v___x_537_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_537_, 0, v___x_504_);
lean_ctor_set(v___x_537_, 1, v___x_536_);
v___x_538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_538_, 0, v___x_500_);
lean_ctor_set(v___x_538_, 1, v___x_537_);
v___x_539_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonEnding_toJson___closed__5));
v___x_540_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Server_Test_Runner_Client_instToJsonSubexprInfo_toJson_spec__1(v___x_538_, v___x_539_);
v___x_541_ = l_Lean_Json_mkObj(v___x_540_);
lean_dec(v___x_540_);
return v___x_541_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_srcText(lean_object* v_x_547_){
_start:
{
switch(lean_obj_tag(v_x_547_))
{
case 0:
{
lean_object* v_i_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v_i_548_ = lean_ctor_get(v_x_547_, 0);
lean_inc(v_i_548_);
lean_dec_ref_known(v_x_547_, 1);
v___x_549_ = ((lean_object*)(lp_M157Amounts_M157_srcText___closed__0));
v___x_550_ = l_Nat_reprFast(v_i_548_);
v___x_551_ = lean_string_append(v___x_549_, v___x_550_);
lean_dec_ref(v___x_550_);
return v___x_551_;
}
case 1:
{
lean_object* v_i_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
v_i_552_ = lean_ctor_get(v_x_547_, 0);
lean_inc(v_i_552_);
lean_dec_ref_known(v_x_547_, 1);
v___x_553_ = ((lean_object*)(lp_M157Amounts_M157_srcText___closed__1));
v___x_554_ = l_Nat_reprFast(v_i_552_);
v___x_555_ = lean_string_append(v___x_553_, v___x_554_);
lean_dec_ref(v___x_554_);
return v___x_555_;
}
default: 
{
lean_object* v_j_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v_j_556_ = lean_ctor_get(v_x_547_, 0);
lean_inc(v_j_556_);
lean_dec_ref_known(v_x_547_, 1);
v___x_557_ = ((lean_object*)(lp_M157Amounts_M157_srcText___closed__2));
v___x_558_ = l_Nat_reprFast(v_j_556_);
v___x_559_ = lean_string_append(v___x_557_, v___x_558_);
lean_dec_ref(v___x_558_);
return v___x_559_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__0(lean_object* v_a_561_, lean_object* v_a_562_){
_start:
{
if (lean_obj_tag(v_a_561_) == 0)
{
lean_object* v___x_563_; 
v___x_563_ = l_List_reverse___redArg(v_a_562_);
return v___x_563_;
}
else
{
lean_object* v_head_564_; lean_object* v_tail_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_580_; 
v_head_564_ = lean_ctor_get(v_a_561_, 0);
v_tail_565_ = lean_ctor_get(v_a_561_, 1);
v_isSharedCheck_580_ = !lean_is_exclusive(v_a_561_);
if (v_isSharedCheck_580_ == 0)
{
v___x_567_ = v_a_561_;
v_isShared_568_ = v_isSharedCheck_580_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_tail_565_);
lean_inc(v_head_564_);
lean_dec(v_a_561_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_580_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v_fst_569_; lean_object* v_snd_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_577_; 
v_fst_569_ = lean_ctor_get(v_head_564_, 0);
lean_inc(v_fst_569_);
v_snd_570_ = lean_ctor_get(v_head_564_, 1);
lean_inc(v_snd_570_);
lean_dec(v_head_564_);
v___x_571_ = l_Int_repr(v_fst_569_);
lean_dec(v_fst_569_);
v___x_572_ = ((lean_object*)(lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__0___closed__0));
v___x_573_ = lean_string_append(v___x_571_, v___x_572_);
v___x_574_ = lp_M157Amounts_M157_srcText(v_snd_570_);
v___x_575_ = lean_string_append(v___x_573_, v___x_574_);
lean_dec_ref(v___x_574_);
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 1, v_a_562_);
lean_ctor_set(v___x_567_, 0, v___x_575_);
v___x_577_ = v___x_567_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v___x_575_);
lean_ctor_set(v_reuseFailAlloc_579_, 1, v_a_562_);
v___x_577_ = v_reuseFailAlloc_579_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
v_a_561_ = v_tail_565_;
v_a_562_ = v___x_577_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1(lean_object* v_a_584_, lean_object* v_a_585_){
_start:
{
if (lean_obj_tag(v_a_584_) == 0)
{
lean_object* v___x_586_; 
v___x_586_ = l_List_reverse___redArg(v_a_585_);
return v___x_586_;
}
else
{
lean_object* v_head_587_; lean_object* v_tail_588_; lean_object* v___x_590_; uint8_t v_isShared_591_; uint8_t v_isSharedCheck_622_; 
v_head_587_ = lean_ctor_get(v_a_584_, 0);
v_tail_588_ = lean_ctor_get(v_a_584_, 1);
v_isSharedCheck_622_ = !lean_is_exclusive(v_a_584_);
if (v_isSharedCheck_622_ == 0)
{
v___x_590_ = v_a_584_;
v_isShared_591_ = v_isSharedCheck_622_;
goto v_resetjp_589_;
}
else
{
lean_inc(v_tail_588_);
lean_inc(v_head_587_);
lean_dec(v_a_584_);
v___x_590_ = lean_box(0);
v_isShared_591_ = v_isSharedCheck_622_;
goto v_resetjp_589_;
}
v_resetjp_589_:
{
lean_object* v_how_592_; lean_object* v_says_593_; lean_object* v___y_595_; 
v_how_592_ = lean_ctor_get(v_head_587_, 0);
lean_inc_ref(v_how_592_);
v_says_593_ = lean_ctor_get(v_head_587_, 1);
lean_inc_ref(v_says_593_);
lean_dec(v_head_587_);
if (lean_obj_tag(v_how_592_) == 0)
{
lean_object* v_parts_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v_parts_610_ = lean_ctor_get(v_how_592_, 0);
lean_inc(v_parts_610_);
lean_dec_ref_known(v_how_592_, 1);
v___x_611_ = ((lean_object*)(lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1___closed__1));
v___x_612_ = lean_box(0);
v___x_613_ = lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__0(v_parts_610_, v___x_612_);
v___x_614_ = l_String_intercalate(v___x_611_, v___x_613_);
v___y_595_ = v___x_614_;
goto v___jp_594_;
}
else
{
lean_object* v_d_615_; lean_object* v_of_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v_d_615_ = lean_ctor_get(v_how_592_, 0);
lean_inc(v_d_615_);
v_of_616_ = lean_ctor_get(v_how_592_, 1);
lean_inc_ref(v_of_616_);
lean_dec_ref_known(v_how_592_, 2);
v___x_617_ = lp_M157Amounts_M157_srcText(v_of_616_);
v___x_618_ = ((lean_object*)(lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1___closed__2));
v___x_619_ = lean_string_append(v___x_617_, v___x_618_);
v___x_620_ = l_Nat_reprFast(v_d_615_);
v___x_621_ = lean_string_append(v___x_619_, v___x_620_);
lean_dec_ref(v___x_620_);
v___y_595_ = v___x_621_;
goto v___jp_594_;
}
v___jp_594_:
{
lean_object* v_fst_596_; lean_object* v_snd_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_607_; 
v_fst_596_ = lean_ctor_get(v_says_593_, 0);
lean_inc(v_fst_596_);
v_snd_597_ = lean_ctor_get(v_says_593_, 1);
lean_inc(v_snd_597_);
lean_dec_ref(v_says_593_);
v___x_598_ = ((lean_object*)(lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1___closed__0));
v___x_599_ = lean_string_append(v___y_595_, v___x_598_);
v___x_600_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_omegaImpl_spec__6(v_fst_596_);
lean_dec(v_fst_596_);
v___x_601_ = lean_string_append(v___x_599_, v___x_600_);
lean_dec_ref(v___x_600_);
v___x_602_ = ((lean_object*)(lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__0___closed__0));
v___x_603_ = lean_string_append(v___x_601_, v___x_602_);
v___x_604_ = l_Int_repr(v_snd_597_);
lean_dec(v_snd_597_);
v___x_605_ = lean_string_append(v___x_603_, v___x_604_);
lean_dec_ref(v___x_604_);
if (v_isShared_591_ == 0)
{
lean_ctor_set(v___x_590_, 1, v_a_585_);
lean_ctor_set(v___x_590_, 0, v___x_605_);
v___x_607_ = v___x_590_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v___x_605_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v_a_585_);
v___x_607_ = v_reuseFailAlloc_609_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
v_a_584_ = v_tail_588_;
v_a_585_ = v___x_607_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_text(lean_object* v_D_624_){
_start:
{
lean_object* v_lines_625_; lean_object* v_last_626_; lean_object* v___x_628_; uint8_t v_isShared_629_; uint8_t v_isSharedCheck_639_; 
v_lines_625_ = lean_ctor_get(v_D_624_, 0);
v_last_626_ = lean_ctor_get(v_D_624_, 1);
v_isSharedCheck_639_ = !lean_is_exclusive(v_D_624_);
if (v_isSharedCheck_639_ == 0)
{
v___x_628_ = v_D_624_;
v_isShared_629_ = v_isSharedCheck_639_;
goto v_resetjp_627_;
}
else
{
lean_inc(v_last_626_);
lean_inc(v_lines_625_);
lean_dec(v_D_624_);
v___x_628_ = lean_box(0);
v_isShared_629_ = v_isSharedCheck_639_;
goto v_resetjp_627_;
}
v_resetjp_627_:
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_635_; 
v___x_630_ = ((lean_object*)(lp_M157Amounts_M157_text___closed__0));
v___x_631_ = lean_box(0);
v___x_632_ = lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__1(v_lines_625_, v___x_631_);
v___x_633_ = lp_M157Amounts_M157_srcText(v_last_626_);
if (v_isShared_629_ == 0)
{
lean_ctor_set_tag(v___x_628_, 1);
lean_ctor_set(v___x_628_, 1, v___x_631_);
lean_ctor_set(v___x_628_, 0, v___x_633_);
v___x_635_ = v___x_628_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v___x_633_);
lean_ctor_set(v_reuseFailAlloc_638_, 1, v___x_631_);
v___x_635_ = v_reuseFailAlloc_638_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
lean_object* v___x_636_; lean_object* v___x_637_; 
v___x_636_ = l_List_appendTR___redArg(v___x_632_, v___x_635_);
v___x_637_ = l_String_intercalate(v___x_630_, v___x_636_);
return v___x_637_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg(lean_object* v_x_643_, lean_object* v_s_644_, lean_object* v_replacement_645_){
_start:
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; uint8_t v___x_649_; 
v___x_646_ = ((lean_object*)(lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___closed__0));
v___x_647_ = lean_unsigned_to_nat(0u);
v___x_648_ = lean_string_utf8_byte_size(v_x_643_);
v___x_649_ = lean_nat_dec_eq(v___x_648_, v___x_647_);
if (v___x_649_ == 0)
{
lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; 
v___x_650_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_650_, 0, v_x_643_);
lean_ctor_set(v___x_650_, 1, v___x_647_);
lean_ctor_set(v___x_650_, 2, v___x_648_);
v___x_651_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_650_);
v___x_652_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_652_, 0, v___x_650_);
lean_ctor_set(v___x_652_, 1, v___x_651_);
lean_ctor_set(v___x_652_, 2, v___x_647_);
lean_ctor_set(v___x_652_, 3, v___x_647_);
v___x_653_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_644_, v_replacement_645_, v___x_652_, v___x_646_);
return v___x_653_;
}
else
{
lean_object* v___x_654_; lean_object* v___x_655_; 
lean_dec_ref(v_x_643_);
v___x_654_ = ((lean_object*)(lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___closed__1));
v___x_655_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_644_, v_replacement_645_, v___x_654_, v___x_646_);
return v___x_655_;
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___boxed(lean_object* v_x_656_, lean_object* v_s_657_, lean_object* v_replacement_658_){
_start:
{
lean_object* v_res_659_; 
v_res_659_ = lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg(v_x_656_, v_s_657_, v_replacement_658_);
lean_dec_ref(v_replacement_658_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_List_foldl___at___00M157_shown_spec__1(lean_object* v_x_660_, lean_object* v_x_661_){
_start:
{
if (lean_obj_tag(v_x_661_) == 0)
{
return v_x_660_;
}
else
{
lean_object* v_head_662_; lean_object* v_tail_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; 
v_head_662_ = lean_ctor_get(v_x_661_, 0);
lean_inc(v_head_662_);
v_tail_663_ = lean_ctor_get(v_x_661_, 1);
lean_inc(v_tail_663_);
lean_dec_ref_known(v_x_661_, 2);
v___x_664_ = ((lean_object*)(lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___closed__0));
v___x_665_ = lean_unsigned_to_nat(0u);
v___x_666_ = lean_string_utf8_byte_size(v_x_660_);
v___x_667_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_667_, 0, v_x_660_);
lean_ctor_set(v___x_667_, 1, v___x_665_);
lean_ctor_set(v___x_667_, 2, v___x_666_);
v___x_668_ = lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg(v_head_662_, v___x_667_, v___x_664_);
v_x_660_ = v___x_668_;
v_x_661_ = v_tail_663_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_shown(lean_object* v_e_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_){
_start:
{
lean_object* v___y_697_; lean_object* v___x_729_; uint8_t v_transparency_730_; uint8_t v___x_731_; lean_object* v___x_732_; uint8_t v___x_733_; 
v___x_729_ = l_Lean_Meta_Context_config(v_a_691_);
v_transparency_730_ = lean_ctor_get_uint8(v___x_729_, 9);
lean_dec_ref(v___x_729_);
v___x_731_ = 0;
v___x_732_ = lean_unsigned_to_nat(100000u);
v___x_733_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_730_, v___x_731_);
if (v___x_733_ == 0)
{
lean_object* v_keyedConfig_734_; uint8_t v_trackZetaDelta_735_; lean_object* v_zetaDeltaSet_736_; lean_object* v_lctx_737_; lean_object* v_localInstances_738_; lean_object* v_defEqCtx_x3f_739_; lean_object* v_synthPendingDepth_740_; lean_object* v_customCanUnfoldPredicate_x3f_741_; uint8_t v_univApprox_742_; uint8_t v_inTypeClassResolution_743_; uint8_t v_cacheInferType_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; 
v_keyedConfig_734_ = lean_ctor_get(v_a_691_, 0);
v_trackZetaDelta_735_ = lean_ctor_get_uint8(v_a_691_, sizeof(void*)*7);
v_zetaDeltaSet_736_ = lean_ctor_get(v_a_691_, 1);
v_lctx_737_ = lean_ctor_get(v_a_691_, 2);
v_localInstances_738_ = lean_ctor_get(v_a_691_, 3);
v_defEqCtx_x3f_739_ = lean_ctor_get(v_a_691_, 4);
v_synthPendingDepth_740_ = lean_ctor_get(v_a_691_, 5);
v_customCanUnfoldPredicate_x3f_741_ = lean_ctor_get(v_a_691_, 6);
v_univApprox_742_ = lean_ctor_get_uint8(v_a_691_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_743_ = lean_ctor_get_uint8(v_a_691_, sizeof(void*)*7 + 2);
v_cacheInferType_744_ = lean_ctor_get_uint8(v_a_691_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_734_);
v___x_745_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_731_, v_keyedConfig_734_);
lean_inc(v_customCanUnfoldPredicate_x3f_741_);
lean_inc(v_synthPendingDepth_740_);
lean_inc(v_defEqCtx_x3f_739_);
lean_inc_ref(v_localInstances_738_);
lean_inc_ref(v_lctx_737_);
lean_inc(v_zetaDeltaSet_736_);
v___x_746_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_746_, 0, v___x_745_);
lean_ctor_set(v___x_746_, 1, v_zetaDeltaSet_736_);
lean_ctor_set(v___x_746_, 2, v_lctx_737_);
lean_ctor_set(v___x_746_, 3, v_localInstances_738_);
lean_ctor_set(v___x_746_, 4, v_defEqCtx_x3f_739_);
lean_ctor_set(v___x_746_, 5, v_synthPendingDepth_740_);
lean_ctor_set(v___x_746_, 6, v_customCanUnfoldPredicate_x3f_741_);
lean_ctor_set_uint8(v___x_746_, sizeof(void*)*7, v_trackZetaDelta_735_);
lean_ctor_set_uint8(v___x_746_, sizeof(void*)*7 + 1, v_univApprox_742_);
lean_ctor_set_uint8(v___x_746_, sizeof(void*)*7 + 2, v_inTypeClassResolution_743_);
lean_ctor_set_uint8(v___x_746_, sizeof(void*)*7 + 3, v_cacheInferType_744_);
v___x_747_ = lp_KicsLean_Cleap_Bridge_NegShow_normal(v___x_732_, v_e_690_, v___x_746_, v_a_692_, v_a_693_, v_a_694_);
lean_dec_ref_known(v___x_746_, 7);
v___y_697_ = v___x_747_;
goto v___jp_696_;
}
else
{
lean_object* v___x_748_; 
v___x_748_ = lp_KicsLean_Cleap_Bridge_NegShow_normal(v___x_732_, v_e_690_, v_a_691_, v_a_692_, v_a_693_, v_a_694_);
v___y_697_ = v___x_748_;
goto v___jp_696_;
}
v___jp_696_:
{
if (lean_obj_tag(v___y_697_) == 0)
{
lean_object* v_a_698_; lean_object* v___x_699_; 
v_a_698_ = lean_ctor_get(v___y_697_, 0);
lean_inc(v_a_698_);
lean_dec_ref_known(v___y_697_, 1);
v___x_699_ = l_Lean_Meta_ppExpr(v_a_698_, v_a_691_, v_a_692_, v_a_693_, v_a_694_);
if (lean_obj_tag(v___x_699_) == 0)
{
lean_object* v_a_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_712_; 
v_a_700_ = lean_ctor_get(v___x_699_, 0);
v_isSharedCheck_712_ = !lean_is_exclusive(v___x_699_);
if (v_isSharedCheck_712_ == 0)
{
v___x_702_ = v___x_699_;
v_isShared_703_ = v_isSharedCheck_712_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_a_700_);
lean_dec(v___x_699_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_712_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_710_; 
v___x_704_ = lean_unsigned_to_nat(100000u);
v___x_705_ = lean_unsigned_to_nat(0u);
v___x_706_ = l_Std_Format_pretty(v_a_700_, v___x_704_, v___x_705_, v___x_705_);
v___x_707_ = ((lean_object*)(lp_M157Amounts_M157_shown___closed__9));
v___x_708_ = lp_M157Amounts_List_foldl___at___00M157_shown_spec__1(v___x_706_, v___x_707_);
if (v_isShared_703_ == 0)
{
lean_ctor_set(v___x_702_, 0, v___x_708_);
v___x_710_ = v___x_702_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v___x_708_);
v___x_710_ = v_reuseFailAlloc_711_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
return v___x_710_;
}
}
}
else
{
lean_object* v_a_713_; lean_object* v___x_715_; uint8_t v_isShared_716_; uint8_t v_isSharedCheck_720_; 
v_a_713_ = lean_ctor_get(v___x_699_, 0);
v_isSharedCheck_720_ = !lean_is_exclusive(v___x_699_);
if (v_isSharedCheck_720_ == 0)
{
v___x_715_ = v___x_699_;
v_isShared_716_ = v_isSharedCheck_720_;
goto v_resetjp_714_;
}
else
{
lean_inc(v_a_713_);
lean_dec(v___x_699_);
v___x_715_ = lean_box(0);
v_isShared_716_ = v_isSharedCheck_720_;
goto v_resetjp_714_;
}
v_resetjp_714_:
{
lean_object* v___x_718_; 
if (v_isShared_716_ == 0)
{
v___x_718_ = v___x_715_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v_a_713_);
v___x_718_ = v_reuseFailAlloc_719_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
return v___x_718_;
}
}
}
}
else
{
lean_object* v_a_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_728_; 
v_a_721_ = lean_ctor_get(v___y_697_, 0);
v_isSharedCheck_728_ = !lean_is_exclusive(v___y_697_);
if (v_isSharedCheck_728_ == 0)
{
v___x_723_ = v___y_697_;
v_isShared_724_ = v_isSharedCheck_728_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_a_721_);
lean_dec(v___y_697_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_728_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v___x_726_; 
if (v_isShared_724_ == 0)
{
v___x_726_ = v___x_723_;
goto v_reusejp_725_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v_a_721_);
v___x_726_ = v_reuseFailAlloc_727_;
goto v_reusejp_725_;
}
v_reusejp_725_:
{
return v___x_726_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_shown___boxed(lean_object* v_e_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_){
_start:
{
lean_object* v_res_755_; 
v_res_755_ = lp_M157Amounts_M157_shown(v_e_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
lean_dec(v_a_753_);
lean_dec_ref(v_a_752_);
lean_dec(v_a_751_);
lean_dec_ref(v_a_750_);
return v_res_755_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0(lean_object* v_x_756_, lean_object* v_s_757_, lean_object* v_pattern_758_, lean_object* v_replacement_759_){
_start:
{
lean_object* v___x_760_; 
v___x_760_ = lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg(v_x_756_, v_s_757_, v_replacement_759_);
return v___x_760_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___boxed(lean_object* v_x_761_, lean_object* v_s_762_, lean_object* v_pattern_763_, lean_object* v_replacement_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0(v_x_761_, v_s_762_, v_pattern_763_, v_replacement_764_);
lean_dec_ref(v_replacement_764_);
lean_dec_ref(v_pattern_763_);
return v_res_765_;
}
}
static lean_object* _init_lp_M157Amounts_M157_atBound___closed__10(void){
_start:
{
lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; 
v___x_787_ = lean_box(0);
v___x_788_ = ((lean_object*)(lp_M157Amounts_M157_atBound___closed__9));
v___x_789_ = l_Lean_Expr_const___override(v___x_788_, v___x_787_);
return v___x_789_;
}
}
static lean_object* _init_lp_M157Amounts_M157_atBound___closed__11(void){
_start:
{
lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_790_ = lean_obj_once(&lp_M157Amounts_M157_atBound___closed__10, &lp_M157Amounts_M157_atBound___closed__10_once, _init_lp_M157Amounts_M157_atBound___closed__10);
v___x_791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_791_, 0, v___x_790_);
return v___x_791_;
}
}
static lean_object* _init_lp_M157Amounts_M157_atBound___closed__12(void){
_start:
{
lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_792_ = lean_obj_once(&lp_M157Amounts_M157_atBound___closed__11, &lp_M157Amounts_M157_atBound___closed__11_once, _init_lp_M157Amounts_M157_atBound___closed__11);
v___x_793_ = lean_unsigned_to_nat(1u);
v___x_794_ = lean_mk_empty_array_with_capacity(v___x_793_);
v___x_795_ = lean_array_push(v___x_794_, v___x_792_);
return v___x_795_;
}
}
static lean_object* _init_lp_M157Amounts_M157_atBound___closed__17(void){
_start:
{
lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_804_ = ((lean_object*)(lp_M157Amounts_M157_atBound___closed__16));
v___x_805_ = l_Lean_stringToMessageData(v___x_804_);
return v___x_805_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_atBound(lean_object* v_00_u03c1_814_, lean_object* v_body_815_, lean_object* v_s_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_){
_start:
{
lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_822_ = ((lean_object*)(lp_M157Amounts_M157_atBound___closed__1));
v___x_823_ = lean_unsigned_to_nat(2u);
v___x_824_ = lean_mk_empty_array_with_capacity(v___x_823_);
v___x_825_ = lean_array_push(v___x_824_, v_00_u03c1_814_);
v___x_826_ = lean_array_push(v___x_825_, v_s_816_);
v___x_827_ = l_Lean_Meta_mkAppM(v___x_822_, v___x_826_, v_a_817_, v_a_818_, v_a_819_, v_a_820_);
if (lean_obj_tag(v___x_827_) == 0)
{
lean_object* v_a_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v_a_828_ = lean_ctor_get(v___x_827_, 0);
lean_inc(v_a_828_);
lean_dec_ref_known(v___x_827_, 1);
v___x_829_ = ((lean_object*)(lp_M157Amounts_M157_atBound___closed__4));
v___x_830_ = lean_unsigned_to_nat(1u);
v___x_831_ = lean_mk_empty_array_with_capacity(v___x_830_);
v___x_832_ = lean_array_push(v___x_831_, v_a_828_);
v___x_833_ = l_Lean_Meta_mkAppM(v___x_829_, v___x_832_, v_a_817_, v_a_818_, v_a_819_, v_a_820_);
if (lean_obj_tag(v___x_833_) == 0)
{
lean_object* v_a_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; 
v_a_834_ = lean_ctor_get(v___x_833_, 0);
lean_inc(v_a_834_);
lean_dec_ref_known(v___x_833_, 1);
v___x_835_ = ((lean_object*)(lp_M157Amounts_M157_atBound___closed__7));
v___x_836_ = lean_obj_once(&lp_M157Amounts_M157_atBound___closed__12, &lp_M157Amounts_M157_atBound___closed__12_once, _init_lp_M157Amounts_M157_atBound___closed__12);
v___x_837_ = l_Lean_Meta_mkAppOptM(v___x_835_, v___x_836_, v_a_817_, v_a_818_, v_a_819_, v_a_820_);
if (lean_obj_tag(v___x_837_) == 0)
{
lean_object* v_a_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; 
v_a_838_ = lean_ctor_get(v___x_837_, 0);
lean_inc(v_a_838_);
lean_dec_ref_known(v___x_837_, 1);
v___x_839_ = ((lean_object*)(lp_M157Amounts_M157_atBound___closed__15));
v___x_840_ = lean_unsigned_to_nat(3u);
v___x_841_ = lean_mk_empty_array_with_capacity(v___x_840_);
v___x_842_ = lean_array_push(v___x_841_, v_a_834_);
v___x_843_ = lean_array_push(v___x_842_, v_body_815_);
v___x_844_ = lean_array_push(v___x_843_, v_a_838_);
v___x_845_ = l_Lean_Meta_mkAppM(v___x_839_, v___x_844_, v_a_817_, v_a_818_, v_a_819_, v_a_820_);
if (lean_obj_tag(v___x_845_) == 0)
{
lean_object* v_a_846_; lean_object* v___x_847_; 
v_a_846_ = lean_ctor_get(v___x_845_, 0);
lean_inc(v_a_846_);
lean_dec_ref_known(v___x_845_, 1);
v___x_847_ = lp_KicsLean_Cleap_Bridge_NegFind_read_x3f___at___00Cleap_Bridge_NegFind_direct_spec__1(v_a_846_, v_a_817_, v_a_818_, v_a_819_, v_a_820_);
if (lean_obj_tag(v___x_847_) == 0)
{
lean_object* v_a_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_887_; 
v_a_848_ = lean_ctor_get(v___x_847_, 0);
v_isSharedCheck_887_ = !lean_is_exclusive(v___x_847_);
if (v_isSharedCheck_887_ == 0)
{
v___x_850_ = v___x_847_;
v_isShared_851_ = v_isSharedCheck_887_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_a_848_);
lean_dec(v___x_847_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_887_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
if (lean_obj_tag(v_a_848_) == 0)
{
lean_object* v___x_852_; lean_object* v___x_853_; 
lean_del_object(v___x_850_);
v___x_852_ = lean_obj_once(&lp_M157Amounts_M157_atBound___closed__17, &lp_M157Amounts_M157_atBound___closed__17_once, _init_lp_M157Amounts_M157_atBound___closed__17);
v___x_853_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_importedRelevantConstants_spec__0_spec__0_spec__1_spec__10_spec__12_spec__14___redArg(v___x_852_, v_a_817_, v_a_818_, v_a_819_, v_a_820_);
return v___x_853_;
}
else
{
lean_object* v_val_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_886_; 
v_val_854_ = lean_ctor_get(v_a_848_, 0);
v_isSharedCheck_886_ = !lean_is_exclusive(v_a_848_);
if (v_isSharedCheck_886_ == 0)
{
v___x_856_ = v_a_848_;
v_isShared_857_ = v_isSharedCheck_886_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_val_854_);
lean_dec(v_a_848_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_886_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
lean_object* v_fst_858_; lean_object* v_snd_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_885_; 
v_fst_858_ = lean_ctor_get(v_val_854_, 0);
v_snd_859_ = lean_ctor_get(v_val_854_, 1);
v_isSharedCheck_885_ = !lean_is_exclusive(v_val_854_);
if (v_isSharedCheck_885_ == 0)
{
v___x_861_ = v_val_854_;
v_isShared_862_ = v_isSharedCheck_885_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_snd_859_);
lean_inc(v_fst_858_);
lean_dec(v_val_854_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_885_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_863_ = lp_M157Amounts_M157_equal;
v___x_864_ = lp_KicsLean_Cleap_Bridge_NegFind_search(v_fst_858_, v_snd_859_, v___x_863_);
switch(lean_obj_tag(v___x_864_))
{
case 0:
{
lean_object* v___x_865_; lean_object* v___x_867_; 
lean_dec_ref_known(v___x_864_, 1);
lean_del_object(v___x_861_);
lean_del_object(v___x_856_);
v___x_865_ = ((lean_object*)(lp_M157Amounts_M157_atBound___closed__19));
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 0, v___x_865_);
v___x_867_ = v___x_850_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v___x_865_);
v___x_867_ = v_reuseFailAlloc_868_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
return v___x_867_;
}
}
case 1:
{
lean_object* v_y_869_; lean_object* v___x_870_; lean_object* v___x_872_; 
v_y_869_ = lean_ctor_get(v___x_864_, 0);
lean_inc(v_y_869_);
lean_dec_ref_known(v___x_864_, 1);
v___x_870_ = l_List_reverse___redArg(v_y_869_);
if (v_isShared_857_ == 0)
{
lean_ctor_set(v___x_856_, 0, v___x_870_);
v___x_872_ = v___x_856_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v___x_870_);
v___x_872_ = v_reuseFailAlloc_880_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
lean_object* v___x_873_; lean_object* v___x_875_; 
v___x_873_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__2));
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 1, v___x_873_);
lean_ctor_set(v___x_861_, 0, v___x_872_);
v___x_875_ = v___x_861_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v___x_872_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v___x_873_);
v___x_875_ = v_reuseFailAlloc_879_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
lean_object* v___x_877_; 
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 0, v___x_875_);
v___x_877_ = v___x_850_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_875_);
v___x_877_ = v_reuseFailAlloc_878_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
return v___x_877_;
}
}
}
}
default: 
{
lean_object* v___x_881_; lean_object* v___x_883_; 
lean_dec_ref_known(v___x_864_, 0);
lean_del_object(v___x_861_);
lean_del_object(v___x_856_);
v___x_881_ = ((lean_object*)(lp_M157Amounts_M157_atBound___closed__21));
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 0, v___x_881_);
v___x_883_ = v___x_850_;
goto v_reusejp_882_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v___x_881_);
v___x_883_ = v_reuseFailAlloc_884_;
goto v_reusejp_882_;
}
v_reusejp_882_:
{
return v___x_883_;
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
lean_object* v_a_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_895_; 
v_a_888_ = lean_ctor_get(v___x_847_, 0);
v_isSharedCheck_895_ = !lean_is_exclusive(v___x_847_);
if (v_isSharedCheck_895_ == 0)
{
v___x_890_ = v___x_847_;
v_isShared_891_ = v_isSharedCheck_895_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_a_888_);
lean_dec(v___x_847_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_895_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v___x_893_; 
if (v_isShared_891_ == 0)
{
v___x_893_ = v___x_890_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_894_; 
v_reuseFailAlloc_894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_894_, 0, v_a_888_);
v___x_893_ = v_reuseFailAlloc_894_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
return v___x_893_;
}
}
}
}
else
{
lean_object* v_a_896_; lean_object* v___x_898_; uint8_t v_isShared_899_; uint8_t v_isSharedCheck_903_; 
v_a_896_ = lean_ctor_get(v___x_845_, 0);
v_isSharedCheck_903_ = !lean_is_exclusive(v___x_845_);
if (v_isSharedCheck_903_ == 0)
{
v___x_898_ = v___x_845_;
v_isShared_899_ = v_isSharedCheck_903_;
goto v_resetjp_897_;
}
else
{
lean_inc(v_a_896_);
lean_dec(v___x_845_);
v___x_898_ = lean_box(0);
v_isShared_899_ = v_isSharedCheck_903_;
goto v_resetjp_897_;
}
v_resetjp_897_:
{
lean_object* v___x_901_; 
if (v_isShared_899_ == 0)
{
v___x_901_ = v___x_898_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v_a_896_);
v___x_901_ = v_reuseFailAlloc_902_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
return v___x_901_;
}
}
}
}
else
{
lean_object* v_a_904_; lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_911_; 
lean_dec(v_a_834_);
lean_dec_ref(v_body_815_);
v_a_904_ = lean_ctor_get(v___x_837_, 0);
v_isSharedCheck_911_ = !lean_is_exclusive(v___x_837_);
if (v_isSharedCheck_911_ == 0)
{
v___x_906_ = v___x_837_;
v_isShared_907_ = v_isSharedCheck_911_;
goto v_resetjp_905_;
}
else
{
lean_inc(v_a_904_);
lean_dec(v___x_837_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_911_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v___x_909_; 
if (v_isShared_907_ == 0)
{
v___x_909_ = v___x_906_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v_a_904_);
v___x_909_ = v_reuseFailAlloc_910_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
return v___x_909_;
}
}
}
}
else
{
lean_object* v_a_912_; lean_object* v___x_914_; uint8_t v_isShared_915_; uint8_t v_isSharedCheck_919_; 
lean_dec_ref(v_body_815_);
v_a_912_ = lean_ctor_get(v___x_833_, 0);
v_isSharedCheck_919_ = !lean_is_exclusive(v___x_833_);
if (v_isSharedCheck_919_ == 0)
{
v___x_914_ = v___x_833_;
v_isShared_915_ = v_isSharedCheck_919_;
goto v_resetjp_913_;
}
else
{
lean_inc(v_a_912_);
lean_dec(v___x_833_);
v___x_914_ = lean_box(0);
v_isShared_915_ = v_isSharedCheck_919_;
goto v_resetjp_913_;
}
v_resetjp_913_:
{
lean_object* v___x_917_; 
if (v_isShared_915_ == 0)
{
v___x_917_ = v___x_914_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v_a_912_);
v___x_917_ = v_reuseFailAlloc_918_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
return v___x_917_;
}
}
}
}
else
{
lean_object* v_a_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_927_; 
lean_dec_ref(v_body_815_);
v_a_920_ = lean_ctor_get(v___x_827_, 0);
v_isSharedCheck_927_ = !lean_is_exclusive(v___x_827_);
if (v_isSharedCheck_927_ == 0)
{
v___x_922_ = v___x_827_;
v_isShared_923_ = v_isSharedCheck_927_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_a_920_);
lean_dec(v___x_827_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_927_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v___x_925_; 
if (v_isShared_923_ == 0)
{
v___x_925_ = v___x_922_;
goto v_reusejp_924_;
}
else
{
lean_object* v_reuseFailAlloc_926_; 
v_reuseFailAlloc_926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_926_, 0, v_a_920_);
v___x_925_ = v_reuseFailAlloc_926_;
goto v_reusejp_924_;
}
v_reusejp_924_:
{
return v___x_925_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_atBound___boxed(lean_object* v_00_u03c1_928_, lean_object* v_body_929_, lean_object* v_s_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = lp_M157Amounts_M157_atBound(v_00_u03c1_928_, v_body_929_, v_s_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_);
lean_dec(v_a_934_);
lean_dec_ref(v_a_933_);
lean_dec(v_a_932_);
lean_dec_ref(v_a_931_);
return v_res_936_;
}
}
static lean_object* _init_lp_M157Amounts_M157_claim___closed__7(void){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_954_ = lean_box(0);
v___x_955_ = ((lean_object*)(lp_M157Amounts_M157_claim___closed__6));
v___x_956_ = l_Lean_Expr_const___override(v___x_955_, v___x_954_);
return v___x_956_;
}
}
static lean_object* _init_lp_M157Amounts_M157_claim___closed__8(void){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = lean_obj_once(&lp_M157Amounts_M157_claim___closed__7, &lp_M157Amounts_M157_claim___closed__7_once, _init_lp_M157Amounts_M157_claim___closed__7);
v___x_958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_958_, 0, v___x_957_);
return v___x_958_;
}
}
static lean_object* _init_lp_M157Amounts_M157_claim___closed__9(void){
_start:
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; 
v___x_959_ = lean_obj_once(&lp_M157Amounts_M157_claim___closed__8, &lp_M157Amounts_M157_claim___closed__8_once, _init_lp_M157Amounts_M157_claim___closed__8);
v___x_960_ = lean_unsigned_to_nat(3u);
v___x_961_ = lean_mk_empty_array_with_capacity(v___x_960_);
v___x_962_ = lean_array_push(v___x_961_, v___x_959_);
return v___x_962_;
}
}
static lean_object* _init_lp_M157Amounts_M157_claim___closed__10(void){
_start:
{
lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; 
v___x_963_ = lean_box(0);
v___x_964_ = lean_obj_once(&lp_M157Amounts_M157_claim___closed__9, &lp_M157Amounts_M157_claim___closed__9_once, _init_lp_M157Amounts_M157_claim___closed__9);
v___x_965_ = lean_array_push(v___x_964_, v___x_963_);
return v___x_965_;
}
}
static lean_object* _init_lp_M157Amounts_M157_claim___closed__16(void){
_start:
{
lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_981_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__10));
v___x_982_ = ((lean_object*)(lp_M157Amounts_M157_claim___closed__15));
v___x_983_ = l_Lean_Expr_const___override(v___x_982_, v___x_981_);
return v___x_983_;
}
}
static lean_object* _init_lp_M157Amounts_M157_claim___closed__17(void){
_start:
{
lean_object* v_type_984_; lean_object* v___x_985_; lean_object* v_type_986_; 
v_type_984_ = lean_obj_once(&lp_M157Amounts_M157_atBound___closed__10, &lp_M157Amounts_M157_atBound___closed__10_once, _init_lp_M157Amounts_M157_atBound___closed__10);
v___x_985_ = lean_obj_once(&lp_M157Amounts_M157_claim___closed__16, &lp_M157Amounts_M157_claim___closed__16_once, _init_lp_M157Amounts_M157_claim___closed__16);
v_type_986_ = l_Lean_Expr_app___override(v___x_985_, v_type_984_);
return v_type_986_;
}
}
static lean_object* _init_lp_M157Amounts_M157_claim___closed__18(void){
_start:
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; 
v___x_987_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__10));
v___x_988_ = ((lean_object*)(lp_M157Amounts_M157_atBound___closed__7));
v___x_989_ = l_Lean_Expr_const___override(v___x_988_, v___x_987_);
return v___x_989_;
}
}
static lean_object* _init_lp_M157Amounts_M157_claim___closed__19(void){
_start:
{
lean_object* v_type_990_; lean_object* v___x_991_; lean_object* v___x_992_; 
v_type_990_ = lean_obj_once(&lp_M157Amounts_M157_claim___closed__17, &lp_M157Amounts_M157_claim___closed__17_once, _init_lp_M157Amounts_M157_claim___closed__17);
v___x_991_ = lean_obj_once(&lp_M157Amounts_M157_claim___closed__18, &lp_M157Amounts_M157_claim___closed__18_once, _init_lp_M157Amounts_M157_claim___closed__18);
v___x_992_ = l_Lean_Expr_app___override(v___x_991_, v_type_990_);
return v___x_992_;
}
}
static lean_object* _init_lp_M157Amounts_M157_claim___closed__22(void){
_start:
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v___x_997_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__10));
v___x_998_ = ((lean_object*)(lp_M157Amounts_M157_claim___closed__21));
v___x_999_ = l_Lean_Expr_const___override(v___x_998_, v___x_997_);
return v___x_999_;
}
}
static lean_object* _init_lp_M157Amounts_M157_claim___closed__23(void){
_start:
{
lean_object* v_type_1000_; lean_object* v___x_1001_; lean_object* v_nil_1002_; 
v_type_1000_ = lean_obj_once(&lp_M157Amounts_M157_atBound___closed__10, &lp_M157Amounts_M157_atBound___closed__10_once, _init_lp_M157Amounts_M157_atBound___closed__10);
v___x_1001_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__11, &lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__11_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__11);
v_nil_1002_ = l_Lean_Expr_app___override(v___x_1001_, v_type_1000_);
return v_nil_1002_;
}
}
static lean_object* _init_lp_M157Amounts_M157_claim___closed__24(void){
_start:
{
lean_object* v_type_1003_; lean_object* v___x_1004_; lean_object* v_cons_1005_; 
v_type_1003_ = lean_obj_once(&lp_M157Amounts_M157_atBound___closed__10, &lp_M157Amounts_M157_atBound___closed__10_once, _init_lp_M157Amounts_M157_atBound___closed__10);
v___x_1004_ = lean_obj_once(&lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__15, &lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__15_once, _init_lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__15);
v_cons_1005_ = l_Lean_Expr_app___override(v___x_1004_, v_type_1003_);
return v_cons_1005_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_claim(lean_object* v_00_u03c1_1006_, lean_object* v_body_1007_, lean_object* v_i_1008_, lean_object* v_D_1009_, lean_object* v_us_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_){
_start:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___y_1020_; lean_object* v_type_1121_; 
v___x_1017_ = ((lean_object*)(lp_M157Amounts_M157_claim___closed__1));
v___x_1018_ = l_Lean_mkRawNatLit(v_i_1008_);
v_type_1121_ = lean_obj_once(&lp_M157Amounts_M157_claim___closed__17, &lp_M157Amounts_M157_claim___closed__17_once, _init_lp_M157Amounts_M157_claim___closed__17);
if (lean_obj_tag(v_us_1010_) == 0)
{
lean_object* v___x_1122_; 
v___x_1122_ = lean_obj_once(&lp_M157Amounts_M157_claim___closed__19, &lp_M157Amounts_M157_claim___closed__19_once, _init_lp_M157Amounts_M157_claim___closed__19);
v___y_1020_ = v___x_1122_;
goto v___jp_1019_;
}
else
{
lean_object* v_val_1123_; lean_object* v___x_1124_; lean_object* v_nil_1125_; lean_object* v_cons_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; 
v_val_1123_ = lean_ctor_get(v_us_1010_, 0);
lean_inc(v_val_1123_);
lean_dec_ref_known(v_us_1010_, 1);
v___x_1124_ = lean_obj_once(&lp_M157Amounts_M157_claim___closed__22, &lp_M157Amounts_M157_claim___closed__22_once, _init_lp_M157Amounts_M157_claim___closed__22);
v_nil_1125_ = lean_obj_once(&lp_M157Amounts_M157_claim___closed__23, &lp_M157Amounts_M157_claim___closed__23_once, _init_lp_M157Amounts_M157_claim___closed__23);
v_cons_1126_ = lean_obj_once(&lp_M157Amounts_M157_claim___closed__24, &lp_M157Amounts_M157_claim___closed__24_once, _init_lp_M157Amounts_M157_claim___closed__24);
v___x_1127_ = lp_KicsLean___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Cleap_Meta_PairGen_Predicted_originOf_spec__0(v_nil_1125_, v_cons_1126_, v_val_1123_);
v___x_1128_ = l_Lean_mkAppB(v___x_1124_, v_type_1121_, v___x_1127_);
v___y_1020_ = v___x_1128_;
goto v___jp_1019_;
}
v___jp_1019_:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1021_ = lean_unsigned_to_nat(5u);
v___x_1022_ = lean_mk_empty_array_with_capacity(v___x_1021_);
lean_inc_ref(v_00_u03c1_1006_);
v___x_1023_ = lean_array_push(v___x_1022_, v_00_u03c1_1006_);
lean_inc_ref(v_body_1007_);
v___x_1024_ = lean_array_push(v___x_1023_, v_body_1007_);
v___x_1025_ = lean_array_push(v___x_1024_, v___x_1018_);
v___x_1026_ = lean_array_push(v___x_1025_, v_D_1009_);
v___x_1027_ = lean_array_push(v___x_1026_, v___y_1020_);
v___x_1028_ = l_Lean_Meta_mkAppM(v___x_1017_, v___x_1027_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_);
if (lean_obj_tag(v___x_1028_) == 0)
{
lean_object* v_a_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; 
v_a_1029_ = lean_ctor_get(v___x_1028_, 0);
lean_inc(v_a_1029_);
lean_dec_ref_known(v___x_1028_, 1);
v___x_1030_ = ((lean_object*)(lp_M157Amounts_M157_claim___closed__4));
v___x_1031_ = lp_M157Amounts_M157_instToExprAmount__amounts_toExpr(v_a_1011_);
lean_inc_ref(v___x_1031_);
v___x_1032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1032_, 0, v___x_1031_);
v___x_1033_ = lean_unsigned_to_nat(3u);
v___x_1034_ = lean_mk_empty_array_with_capacity(v___x_1033_);
v___x_1035_ = lean_obj_once(&lp_M157Amounts_M157_claim___closed__10, &lp_M157Amounts_M157_claim___closed__10_once, _init_lp_M157Amounts_M157_claim___closed__10);
v___x_1036_ = lean_array_push(v___x_1035_, v___x_1032_);
v___x_1037_ = l_Lean_Meta_mkAppOptM(v___x_1030_, v___x_1036_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_);
if (lean_obj_tag(v___x_1037_) == 0)
{
lean_object* v_a_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; 
v_a_1038_ = lean_ctor_get(v___x_1037_, 0);
lean_inc(v_a_1038_);
lean_dec_ref_known(v___x_1037_, 1);
v___x_1039_ = ((lean_object*)(lp_M157Amounts_M157_claim___closed__12));
v___x_1040_ = lean_array_push(v___x_1034_, v_00_u03c1_1006_);
v___x_1041_ = lean_array_push(v___x_1040_, v_body_1007_);
v___x_1042_ = lean_array_push(v___x_1041_, v___x_1031_);
v___x_1043_ = l_Lean_Meta_mkAppM(v___x_1039_, v___x_1042_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_);
if (lean_obj_tag(v___x_1043_) == 0)
{
lean_object* v_a_1044_; lean_object* v___x_1045_; 
v_a_1044_ = lean_ctor_get(v___x_1043_, 0);
lean_inc(v_a_1044_);
lean_dec_ref_known(v___x_1043_, 1);
lean_inc(v_a_1038_);
v___x_1045_ = l_Lean_Meta_mkEqRefl(v_a_1038_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_);
if (lean_obj_tag(v___x_1045_) == 0)
{
lean_object* v_a_1046_; lean_object* v___x_1047_; 
v_a_1046_ = lean_ctor_get(v___x_1045_, 0);
lean_inc(v_a_1046_);
lean_dec_ref_known(v___x_1045_, 1);
v___x_1047_ = l_Lean_Meta_mkEq(v_a_1029_, v_a_1038_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_);
if (lean_obj_tag(v___x_1047_) == 0)
{
lean_object* v_a_1048_; lean_object* v___x_1049_; 
v_a_1048_ = lean_ctor_get(v___x_1047_, 0);
lean_inc(v_a_1048_);
lean_dec_ref_known(v___x_1047_, 1);
v___x_1049_ = l_Lean_Meta_mkExpectedTypeHint(v_a_1046_, v_a_1048_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_);
if (lean_obj_tag(v___x_1049_) == 0)
{
lean_object* v_a_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; 
v_a_1050_ = lean_ctor_get(v___x_1049_, 0);
lean_inc(v_a_1050_);
lean_dec_ref_known(v___x_1049_, 1);
v___x_1051_ = ((lean_object*)(lp_M157Amounts_M157_claim___closed__14));
v___x_1052_ = lean_unsigned_to_nat(1u);
v___x_1053_ = lean_mk_empty_array_with_capacity(v___x_1052_);
v___x_1054_ = lean_array_push(v___x_1053_, v_a_1050_);
v___x_1055_ = l_Lean_Meta_mkAppM(v___x_1051_, v___x_1054_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_);
if (lean_obj_tag(v___x_1055_) == 0)
{
lean_object* v_a_1056_; lean_object* v___x_1058_; uint8_t v_isShared_1059_; uint8_t v_isSharedCheck_1064_; 
v_a_1056_ = lean_ctor_get(v___x_1055_, 0);
v_isSharedCheck_1064_ = !lean_is_exclusive(v___x_1055_);
if (v_isSharedCheck_1064_ == 0)
{
v___x_1058_ = v___x_1055_;
v_isShared_1059_ = v_isSharedCheck_1064_;
goto v_resetjp_1057_;
}
else
{
lean_inc(v_a_1056_);
lean_dec(v___x_1055_);
v___x_1058_ = lean_box(0);
v_isShared_1059_ = v_isSharedCheck_1064_;
goto v_resetjp_1057_;
}
v_resetjp_1057_:
{
lean_object* v___x_1060_; lean_object* v___x_1062_; 
v___x_1060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1060_, 0, v_a_1044_);
lean_ctor_set(v___x_1060_, 1, v_a_1056_);
if (v_isShared_1059_ == 0)
{
lean_ctor_set(v___x_1058_, 0, v___x_1060_);
v___x_1062_ = v___x_1058_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v___x_1060_);
v___x_1062_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
return v___x_1062_;
}
}
}
else
{
lean_object* v_a_1065_; lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1072_; 
lean_dec(v_a_1044_);
v_a_1065_ = lean_ctor_get(v___x_1055_, 0);
v_isSharedCheck_1072_ = !lean_is_exclusive(v___x_1055_);
if (v_isSharedCheck_1072_ == 0)
{
v___x_1067_ = v___x_1055_;
v_isShared_1068_ = v_isSharedCheck_1072_;
goto v_resetjp_1066_;
}
else
{
lean_inc(v_a_1065_);
lean_dec(v___x_1055_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1072_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
lean_object* v___x_1070_; 
if (v_isShared_1068_ == 0)
{
v___x_1070_ = v___x_1067_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_a_1065_);
v___x_1070_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
return v___x_1070_;
}
}
}
}
else
{
lean_object* v_a_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1080_; 
lean_dec(v_a_1044_);
v_a_1073_ = lean_ctor_get(v___x_1049_, 0);
v_isSharedCheck_1080_ = !lean_is_exclusive(v___x_1049_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_1075_ = v___x_1049_;
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_a_1073_);
lean_dec(v___x_1049_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v___x_1078_; 
if (v_isShared_1076_ == 0)
{
v___x_1078_ = v___x_1075_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_a_1073_);
v___x_1078_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
return v___x_1078_;
}
}
}
}
else
{
lean_object* v_a_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1088_; 
lean_dec(v_a_1046_);
lean_dec(v_a_1044_);
v_a_1081_ = lean_ctor_get(v___x_1047_, 0);
v_isSharedCheck_1088_ = !lean_is_exclusive(v___x_1047_);
if (v_isSharedCheck_1088_ == 0)
{
v___x_1083_ = v___x_1047_;
v_isShared_1084_ = v_isSharedCheck_1088_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_a_1081_);
lean_dec(v___x_1047_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1088_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___x_1086_; 
if (v_isShared_1084_ == 0)
{
v___x_1086_ = v___x_1083_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_a_1081_);
v___x_1086_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
return v___x_1086_;
}
}
}
}
else
{
lean_object* v_a_1089_; lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1096_; 
lean_dec(v_a_1044_);
lean_dec(v_a_1038_);
lean_dec(v_a_1029_);
v_a_1089_ = lean_ctor_get(v___x_1045_, 0);
v_isSharedCheck_1096_ = !lean_is_exclusive(v___x_1045_);
if (v_isSharedCheck_1096_ == 0)
{
v___x_1091_ = v___x_1045_;
v_isShared_1092_ = v_isSharedCheck_1096_;
goto v_resetjp_1090_;
}
else
{
lean_inc(v_a_1089_);
lean_dec(v___x_1045_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1096_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
lean_object* v___x_1094_; 
if (v_isShared_1092_ == 0)
{
v___x_1094_ = v___x_1091_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v_a_1089_);
v___x_1094_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
return v___x_1094_;
}
}
}
}
else
{
lean_object* v_a_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1104_; 
lean_dec(v_a_1038_);
lean_dec(v_a_1029_);
v_a_1097_ = lean_ctor_get(v___x_1043_, 0);
v_isSharedCheck_1104_ = !lean_is_exclusive(v___x_1043_);
if (v_isSharedCheck_1104_ == 0)
{
v___x_1099_ = v___x_1043_;
v_isShared_1100_ = v_isSharedCheck_1104_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_a_1097_);
lean_dec(v___x_1043_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1104_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v___x_1102_; 
if (v_isShared_1100_ == 0)
{
v___x_1102_ = v___x_1099_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v_a_1097_);
v___x_1102_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
return v___x_1102_;
}
}
}
}
else
{
lean_object* v_a_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1112_; 
lean_dec_ref(v___x_1034_);
lean_dec_ref(v___x_1031_);
lean_dec(v_a_1029_);
lean_dec_ref(v_body_1007_);
lean_dec_ref(v_00_u03c1_1006_);
v_a_1105_ = lean_ctor_get(v___x_1037_, 0);
v_isSharedCheck_1112_ = !lean_is_exclusive(v___x_1037_);
if (v_isSharedCheck_1112_ == 0)
{
v___x_1107_ = v___x_1037_;
v_isShared_1108_ = v_isSharedCheck_1112_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_a_1105_);
lean_dec(v___x_1037_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1112_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
lean_object* v___x_1110_; 
if (v_isShared_1108_ == 0)
{
v___x_1110_ = v___x_1107_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1111_; 
v_reuseFailAlloc_1111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1111_, 0, v_a_1105_);
v___x_1110_ = v_reuseFailAlloc_1111_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
return v___x_1110_;
}
}
}
}
else
{
lean_object* v_a_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1120_; 
lean_dec_ref(v_a_1011_);
lean_dec_ref(v_body_1007_);
lean_dec_ref(v_00_u03c1_1006_);
v_a_1113_ = lean_ctor_get(v___x_1028_, 0);
v_isSharedCheck_1120_ = !lean_is_exclusive(v___x_1028_);
if (v_isSharedCheck_1120_ == 0)
{
v___x_1115_ = v___x_1028_;
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_a_1113_);
lean_dec(v___x_1028_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1118_; 
if (v_isShared_1116_ == 0)
{
v___x_1118_ = v___x_1115_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v_a_1113_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
return v___x_1118_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_claim___boxed(lean_object* v_00_u03c1_1129_, lean_object* v_body_1130_, lean_object* v_i_1131_, lean_object* v_D_1132_, lean_object* v_us_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_){
_start:
{
lean_object* v_res_1140_; 
v_res_1140_ = lp_M157Amounts_M157_claim(v_00_u03c1_1129_, v_body_1130_, v_i_1131_, v_D_1132_, v_us_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_, v_a_1138_);
lean_dec(v_a_1138_);
lean_dec_ref(v_a_1137_);
lean_dec(v_a_1136_);
lean_dec_ref(v_a_1135_);
return v_res_1140_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_List_mapTR_loop___at___00M157_ending_spec__1(lean_object* v_a_1141_, lean_object* v_a_1142_){
_start:
{
if (lean_obj_tag(v_a_1141_) == 0)
{
lean_object* v___x_1143_; 
v___x_1143_ = l_List_reverse___redArg(v_a_1142_);
return v___x_1143_;
}
else
{
lean_object* v_head_1144_; lean_object* v_tail_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1154_; 
v_head_1144_ = lean_ctor_get(v_a_1141_, 0);
v_tail_1145_ = lean_ctor_get(v_a_1141_, 1);
v_isSharedCheck_1154_ = !lean_is_exclusive(v_a_1141_);
if (v_isSharedCheck_1154_ == 0)
{
v___x_1147_ = v_a_1141_;
v_isShared_1148_ = v_isSharedCheck_1154_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_tail_1145_);
lean_inc(v_head_1144_);
lean_dec(v_a_1141_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1154_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v_input_1149_; lean_object* v___x_1151_; 
v_input_1149_ = lean_ctor_get(v_head_1144_, 0);
lean_inc(v_input_1149_);
lean_dec(v_head_1144_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 1, v_a_1142_);
lean_ctor_set(v___x_1147_, 0, v_input_1149_);
v___x_1151_ = v___x_1147_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v_input_1149_);
lean_ctor_set(v_reuseFailAlloc_1153_, 1, v_a_1142_);
v___x_1151_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
v_a_1141_ = v_tail_1145_;
v_a_1142_ = v___x_1151_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_1157_, lean_object* v_x_1158_){
_start:
{
lean_object* v_zero_1159_; uint8_t v_isZero_1160_; 
v_zero_1159_ = lean_unsigned_to_nat(0u);
v_isZero_1160_ = lean_nat_dec_eq(v_x_1157_, v_zero_1159_);
if (v_isZero_1160_ == 1)
{
lean_object* v___x_1161_; 
lean_dec_ref(v_x_1158_);
v___x_1161_ = lean_box(0);
return v___x_1161_;
}
else
{
lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1162_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__9));
v___x_1163_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v_x_1158_);
v___x_1164_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v_x_1158_, v___x_1162_, v___x_1163_, v_zero_1159_);
if (lean_obj_tag(v___x_1164_) == 0)
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1165_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__14));
v___x_1166_ = lean_unsigned_to_nat(2u);
v___x_1167_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v_x_1158_, v___x_1165_, v___x_1163_, v___x_1166_);
if (lean_obj_tag(v___x_1167_) == 0)
{
lean_object* v___x_1168_; 
v___x_1168_ = lean_box(0);
return v___x_1168_;
}
else
{
lean_object* v_val_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; 
v_val_1169_ = lean_ctor_get(v___x_1167_, 0);
lean_inc(v_val_1169_);
lean_dec_ref_known(v___x_1167_, 1);
v___x_1170_ = l_Lean_instInhabitedExpr;
v___x_1171_ = lean_array_get_borrowed(v___x_1170_, v_val_1169_, v_zero_1159_);
v___x_1172_ = ((lean_object*)(lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3));
v___x_1173_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_1171_);
v___x_1174_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v___x_1171_, v___x_1172_, v_zero_1159_, v___x_1173_);
if (lean_obj_tag(v___x_1174_) == 0)
{
lean_object* v___x_1175_; 
lean_dec(v_val_1169_);
v___x_1175_ = lean_box(0);
return v___x_1175_;
}
else
{
lean_object* v_val_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; 
v_val_1176_ = lean_ctor_get(v___x_1174_, 0);
lean_inc(v_val_1176_);
lean_dec_ref_known(v___x_1174_, 1);
v___x_1177_ = lean_array_get_borrowed(v___x_1170_, v_val_1176_, v_zero_1159_);
lean_inc(v___x_1177_);
v___x_1178_ = l_Lean_Expr_rawNatLit_x3f(v___x_1177_);
if (lean_obj_tag(v___x_1178_) == 0)
{
lean_object* v___x_1179_; 
lean_dec(v_val_1176_);
lean_dec(v_val_1169_);
v___x_1179_ = lean_box(0);
return v___x_1179_;
}
else
{
lean_object* v_val_1180_; lean_object* v_n_1181_; lean_object* v___y_1183_; lean_object* v___x_1205_; lean_object* v___x_1206_; 
v_val_1180_ = lean_ctor_get(v___x_1178_, 0);
lean_inc(v_val_1180_);
lean_dec_ref_known(v___x_1178_, 1);
v_n_1181_ = lean_nat_sub(v_x_1157_, v___x_1163_);
v___x_1205_ = lean_array_get_borrowed(v___x_1170_, v_val_1176_, v___x_1163_);
v___x_1206_ = l_Lean_Expr_constName_x3f(v___x_1205_);
if (lean_obj_tag(v___x_1206_) == 0)
{
lean_object* v___x_1207_; 
v___x_1207_ = lean_box(0);
v___y_1183_ = v___x_1207_;
goto v___jp_1182_;
}
else
{
lean_object* v_val_1208_; 
v_val_1208_ = lean_ctor_get(v___x_1206_, 0);
lean_inc(v_val_1208_);
lean_dec_ref_known(v___x_1206_, 1);
v___y_1183_ = v_val_1208_;
goto v___jp_1182_;
}
v___jp_1182_:
{
lean_object* v___x_1184_; lean_object* v___x_1185_; 
v___x_1184_ = ((lean_object*)(lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__3));
v___x_1185_ = l_List_lookup___at___00Lean_findOLean_spec__0___redArg(v___y_1183_, v___x_1184_);
lean_dec(v___y_1183_);
if (lean_obj_tag(v___x_1185_) == 0)
{
lean_object* v___x_1186_; 
lean_dec(v_n_1181_);
lean_dec(v_val_1180_);
lean_dec(v_val_1176_);
lean_dec(v_val_1169_);
v___x_1186_ = lean_box(0);
return v___x_1186_;
}
else
{
lean_object* v_val_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; 
v_val_1187_ = lean_ctor_get(v___x_1185_, 0);
lean_inc(v_val_1187_);
lean_dec_ref_known(v___x_1185_, 1);
v___x_1188_ = lean_array_get(v___x_1170_, v_val_1176_, v___x_1166_);
lean_dec(v_val_1176_);
v___x_1189_ = lp_KicsLean_Cleap_Bridge_NegShow_Decode_Int(v_n_1181_, v___x_1188_);
if (lean_obj_tag(v___x_1189_) == 0)
{
lean_object* v___x_1190_; 
lean_dec(v_val_1187_);
lean_dec(v_n_1181_);
lean_dec(v_val_1180_);
lean_dec(v_val_1169_);
v___x_1190_ = lean_box(0);
return v___x_1190_;
}
else
{
lean_object* v_val_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; 
v_val_1191_ = lean_ctor_get(v___x_1189_, 0);
lean_inc(v_val_1191_);
lean_dec_ref_known(v___x_1189_, 1);
v___x_1192_ = lean_array_get(v___x_1170_, v_val_1169_, v___x_1163_);
lean_dec(v_val_1169_);
v___x_1193_ = lp_M157Amounts_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1_spec__3(v_n_1181_, v___x_1192_);
lean_dec(v_n_1181_);
if (lean_obj_tag(v___x_1193_) == 0)
{
lean_dec(v_val_1191_);
lean_dec(v_val_1187_);
lean_dec(v_val_1180_);
return v___x_1193_;
}
else
{
lean_object* v_val_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1204_; 
v_val_1194_ = lean_ctor_get(v___x_1193_, 0);
v_isSharedCheck_1204_ = !lean_is_exclusive(v___x_1193_);
if (v_isSharedCheck_1204_ == 0)
{
v___x_1196_ = v___x_1193_;
v_isShared_1197_ = v_isSharedCheck_1204_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_val_1194_);
lean_dec(v___x_1193_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1204_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___x_1198_; uint8_t v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1202_; 
v___x_1198_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1198_, 0, v_val_1180_);
lean_ctor_set(v___x_1198_, 1, v_val_1191_);
v___x_1199_ = lean_unbox(v_val_1187_);
lean_dec(v_val_1187_);
lean_ctor_set_uint8(v___x_1198_, sizeof(void*)*2, v___x_1199_);
v___x_1200_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1200_, 0, v___x_1198_);
lean_ctor_set(v___x_1200_, 1, v_val_1194_);
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 0, v___x_1200_);
v___x_1202_ = v___x_1196_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1203_; 
v_reuseFailAlloc_1203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1203_, 0, v___x_1200_);
v___x_1202_ = v_reuseFailAlloc_1203_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
return v___x_1202_;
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
lean_object* v___x_1209_; 
lean_dec_ref_known(v___x_1164_, 1);
lean_dec_ref(v_x_1158_);
v___x_1209_ = ((lean_object*)(lp_M157Amounts_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1_spec__3___closed__0));
return v___x_1209_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_x_1210_, lean_object* v_x_1211_){
_start:
{
lean_object* v_res_1212_; 
v_res_1212_ = lp_M157Amounts_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1_spec__3(v_x_1210_, v_x_1211_);
lean_dec(v_x_1210_);
return v_res_1212_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1(lean_object* v_x_1217_, lean_object* v_x_1218_){
_start:
{
lean_object* v_zero_1219_; uint8_t v_isZero_1220_; 
v_zero_1219_ = lean_unsigned_to_nat(0u);
v_isZero_1220_ = lean_nat_dec_eq(v_x_1217_, v_zero_1219_);
if (v_isZero_1220_ == 1)
{
lean_object* v___x_1221_; 
lean_dec_ref(v_x_1218_);
v___x_1221_ = lean_box(0);
return v___x_1221_;
}
else
{
lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; 
v___x_1222_ = ((lean_object*)(lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___closed__1));
v___x_1223_ = lean_unsigned_to_nat(2u);
v___x_1224_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v_x_1218_, v___x_1222_, v___x_1223_, v___x_1223_);
if (lean_obj_tag(v___x_1224_) == 0)
{
lean_object* v___x_1225_; 
v___x_1225_ = lean_box(0);
return v___x_1225_;
}
else
{
lean_object* v_val_1226_; lean_object* v___x_1227_; lean_object* v_one_1228_; lean_object* v_n_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; 
v_val_1226_ = lean_ctor_get(v___x_1224_, 0);
lean_inc(v_val_1226_);
lean_dec_ref_known(v___x_1224_, 1);
v___x_1227_ = l_Lean_instInhabitedExpr;
v_one_1228_ = lean_unsigned_to_nat(1u);
v_n_1229_ = lean_nat_sub(v_x_1217_, v_one_1228_);
v___x_1230_ = lean_array_get_borrowed(v___x_1227_, v_val_1226_, v_zero_1219_);
lean_inc(v___x_1230_);
v___x_1231_ = lp_M157Amounts_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1_spec__3(v_n_1229_, v___x_1230_);
if (lean_obj_tag(v___x_1231_) == 0)
{
lean_object* v___x_1232_; 
lean_dec(v_n_1229_);
lean_dec(v_val_1226_);
v___x_1232_ = lean_box(0);
return v___x_1232_;
}
else
{
lean_object* v_val_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; 
v_val_1233_ = lean_ctor_get(v___x_1231_, 0);
lean_inc(v_val_1233_);
lean_dec_ref_known(v___x_1231_, 1);
v___x_1234_ = lean_array_get(v___x_1227_, v_val_1226_, v_one_1228_);
lean_dec(v_val_1226_);
v___x_1235_ = ((lean_object*)(lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr___closed__1));
v___x_1236_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v___x_1234_, v___x_1235_, v_zero_1219_, v___x_1223_);
if (lean_obj_tag(v___x_1236_) == 0)
{
lean_object* v___x_1237_; 
lean_dec(v_val_1233_);
lean_dec(v_n_1229_);
v___x_1237_ = lean_box(0);
return v___x_1237_;
}
else
{
lean_object* v_val_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; 
v_val_1238_ = lean_ctor_get(v___x_1236_, 0);
lean_inc(v_val_1238_);
lean_dec_ref_known(v___x_1236_, 1);
v___x_1239_ = lean_array_get_borrowed(v___x_1227_, v_val_1238_, v_zero_1219_);
v___x_1240_ = ((lean_object*)(lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__3));
v___x_1241_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_1239_);
v___x_1242_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v___x_1239_, v___x_1240_, v_zero_1219_, v___x_1241_);
if (lean_obj_tag(v___x_1242_) == 0)
{
lean_object* v___x_1243_; 
lean_dec(v_val_1238_);
lean_dec(v_val_1233_);
lean_dec(v_n_1229_);
v___x_1243_ = lean_box(0);
return v___x_1243_;
}
else
{
lean_object* v_val_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; 
v_val_1244_ = lean_ctor_get(v___x_1242_, 0);
lean_inc(v_val_1244_);
lean_dec_ref_known(v___x_1242_, 1);
v___x_1245_ = lean_array_get_borrowed(v___x_1227_, v_val_1244_, v_zero_1219_);
lean_inc(v___x_1245_);
v___x_1246_ = l_Lean_Expr_rawNatLit_x3f(v___x_1245_);
if (lean_obj_tag(v___x_1246_) == 0)
{
lean_object* v___x_1247_; 
lean_dec(v_val_1244_);
lean_dec(v_val_1238_);
lean_dec(v_val_1233_);
lean_dec(v_n_1229_);
v___x_1247_ = lean_box(0);
return v___x_1247_;
}
else
{
lean_object* v_val_1248_; lean_object* v___y_1250_; lean_object* v___x_1274_; lean_object* v___x_1275_; 
v_val_1248_ = lean_ctor_get(v___x_1246_, 0);
lean_inc(v_val_1248_);
lean_dec_ref_known(v___x_1246_, 1);
v___x_1274_ = lean_array_get_borrowed(v___x_1227_, v_val_1244_, v_one_1228_);
v___x_1275_ = l_Lean_Expr_constName_x3f(v___x_1274_);
if (lean_obj_tag(v___x_1275_) == 0)
{
lean_object* v___x_1276_; 
v___x_1276_ = lean_box(0);
v___y_1250_ = v___x_1276_;
goto v___jp_1249_;
}
else
{
lean_object* v_val_1277_; 
v_val_1277_ = lean_ctor_get(v___x_1275_, 0);
lean_inc(v_val_1277_);
lean_dec_ref_known(v___x_1275_, 1);
v___y_1250_ = v_val_1277_;
goto v___jp_1249_;
}
v___jp_1249_:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; 
v___x_1251_ = ((lean_object*)(lp_M157Amounts_M157_instFromExprSide__amounts___lam__0___closed__3));
v___x_1252_ = l_List_lookup___at___00Lean_findOLean_spec__0___redArg(v___y_1250_, v___x_1251_);
lean_dec(v___y_1250_);
if (lean_obj_tag(v___x_1252_) == 0)
{
lean_object* v___x_1253_; 
lean_dec(v_val_1248_);
lean_dec(v_val_1244_);
lean_dec(v_val_1238_);
lean_dec(v_val_1233_);
lean_dec(v_n_1229_);
v___x_1253_ = lean_box(0);
return v___x_1253_;
}
else
{
lean_object* v_val_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v_val_1254_ = lean_ctor_get(v___x_1252_, 0);
lean_inc(v_val_1254_);
lean_dec_ref_known(v___x_1252_, 1);
v___x_1255_ = lean_array_get(v___x_1227_, v_val_1244_, v___x_1223_);
lean_dec(v_val_1244_);
v___x_1256_ = lp_KicsLean_Cleap_Bridge_NegShow_Decode_Int(v_n_1229_, v___x_1255_);
lean_dec(v_n_1229_);
if (lean_obj_tag(v___x_1256_) == 0)
{
lean_object* v___x_1257_; 
lean_dec(v_val_1254_);
lean_dec(v_val_1248_);
lean_dec(v_val_1238_);
lean_dec(v_val_1233_);
v___x_1257_ = lean_box(0);
return v___x_1257_;
}
else
{
lean_object* v_val_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; 
v_val_1258_ = lean_ctor_get(v___x_1256_, 0);
lean_inc(v_val_1258_);
lean_dec_ref_known(v___x_1256_, 1);
v___x_1259_ = lean_array_get(v___x_1227_, v_val_1238_, v_one_1228_);
lean_dec(v_val_1238_);
v___x_1260_ = l_Lean_Expr_rawNatLit_x3f(v___x_1259_);
if (lean_obj_tag(v___x_1260_) == 0)
{
lean_object* v___x_1261_; 
lean_dec(v_val_1258_);
lean_dec(v_val_1254_);
lean_dec(v_val_1248_);
lean_dec(v_val_1233_);
v___x_1261_ = lean_box(0);
return v___x_1261_;
}
else
{
lean_object* v_val_1262_; lean_object* v___x_1264_; uint8_t v_isShared_1265_; uint8_t v_isSharedCheck_1273_; 
v_val_1262_ = lean_ctor_get(v___x_1260_, 0);
v_isSharedCheck_1273_ = !lean_is_exclusive(v___x_1260_);
if (v_isSharedCheck_1273_ == 0)
{
v___x_1264_ = v___x_1260_;
v_isShared_1265_ = v_isSharedCheck_1273_;
goto v_resetjp_1263_;
}
else
{
lean_inc(v_val_1262_);
lean_dec(v___x_1260_);
v___x_1264_ = lean_box(0);
v_isShared_1265_ = v_isSharedCheck_1273_;
goto v_resetjp_1263_;
}
v_resetjp_1263_:
{
lean_object* v___x_1266_; uint8_t v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1271_; 
v___x_1266_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1266_, 0, v_val_1248_);
lean_ctor_set(v___x_1266_, 1, v_val_1258_);
v___x_1267_ = lean_unbox(v_val_1254_);
lean_dec(v_val_1254_);
lean_ctor_set_uint8(v___x_1266_, sizeof(void*)*2, v___x_1267_);
v___x_1268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1268_, 0, v___x_1266_);
lean_ctor_set(v___x_1268_, 1, v_val_1262_);
v___x_1269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1269_, 0, v_val_1233_);
lean_ctor_set(v___x_1269_, 1, v___x_1268_);
if (v_isShared_1265_ == 0)
{
lean_ctor_set(v___x_1264_, 0, v___x_1269_);
v___x_1271_ = v___x_1264_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1272_; 
v_reuseFailAlloc_1272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1272_, 0, v___x_1269_);
v___x_1271_ = v_reuseFailAlloc_1272_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
return v___x_1271_;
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
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___boxed(lean_object* v_x_1278_, lean_object* v_x_1279_){
_start:
{
lean_object* v_res_1280_; 
v_res_1280_ = lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1(v_x_1278_, v_x_1279_);
lean_dec(v_x_1278_);
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0(lean_object* v_x_1283_, lean_object* v_x_1284_){
_start:
{
lean_object* v_zero_1285_; uint8_t v_isZero_1286_; 
v_zero_1285_ = lean_unsigned_to_nat(0u);
v_isZero_1286_ = lean_nat_dec_eq(v_x_1283_, v_zero_1285_);
if (v_isZero_1286_ == 1)
{
lean_object* v___x_1287_; 
lean_dec_ref(v_x_1284_);
v___x_1287_ = lean_box(0);
return v___x_1287_;
}
else
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; 
v___x_1288_ = ((lean_object*)(lp_M157Amounts_M157_atBound___closed__7));
v___x_1289_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v_x_1284_);
v___x_1290_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v_x_1284_, v___x_1288_, v___x_1289_, v_zero_1285_);
if (lean_obj_tag(v___x_1290_) == 0)
{
lean_object* v___x_1291_; lean_object* v___x_1292_; 
v___x_1291_ = ((lean_object*)(lp_M157Amounts_M157_claim___closed__21));
v___x_1292_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v_x_1284_, v___x_1291_, v___x_1289_, v___x_1289_);
if (lean_obj_tag(v___x_1292_) == 0)
{
lean_object* v___x_1293_; 
v___x_1293_ = lean_box(0);
return v___x_1293_;
}
else
{
lean_object* v_val_1294_; lean_object* v___x_1296_; uint8_t v_isShared_1297_; uint8_t v_isSharedCheck_1306_; 
v_val_1294_ = lean_ctor_get(v___x_1292_, 0);
v_isSharedCheck_1306_ = !lean_is_exclusive(v___x_1292_);
if (v_isSharedCheck_1306_ == 0)
{
v___x_1296_ = v___x_1292_;
v_isShared_1297_ = v_isSharedCheck_1306_;
goto v_resetjp_1295_;
}
else
{
lean_inc(v_val_1294_);
lean_dec(v___x_1292_);
v___x_1296_ = lean_box(0);
v_isShared_1297_ = v_isSharedCheck_1306_;
goto v_resetjp_1295_;
}
v_resetjp_1295_:
{
lean_object* v___x_1298_; lean_object* v_n_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v___x_1298_ = l_Lean_instInhabitedExpr;
v_n_1299_ = lean_nat_sub(v_x_1283_, v___x_1289_);
v___x_1300_ = lean_array_get(v___x_1298_, v_val_1294_, v_zero_1285_);
lean_dec(v_val_1294_);
v___x_1301_ = lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1(v_n_1299_, v___x_1300_);
lean_dec(v_n_1299_);
if (lean_obj_tag(v___x_1301_) == 0)
{
lean_object* v___x_1302_; 
lean_del_object(v___x_1296_);
v___x_1302_ = lean_box(0);
return v___x_1302_;
}
else
{
lean_object* v___x_1304_; 
if (v_isShared_1297_ == 0)
{
lean_ctor_set(v___x_1296_, 0, v___x_1301_);
v___x_1304_ = v___x_1296_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1305_; 
v_reuseFailAlloc_1305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1305_, 0, v___x_1301_);
v___x_1304_ = v_reuseFailAlloc_1305_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
return v___x_1304_;
}
}
}
}
}
else
{
lean_object* v___x_1307_; 
lean_dec_ref_known(v___x_1290_, 1);
lean_dec_ref(v_x_1284_);
v___x_1307_ = ((lean_object*)(lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0___closed__0));
return v___x_1307_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0___boxed(lean_object* v_x_1308_, lean_object* v_x_1309_){
_start:
{
lean_object* v_res_1310_; 
v_res_1310_ = lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0(v_x_1308_, v_x_1309_);
lean_dec(v_x_1308_);
return v_res_1310_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0(lean_object* v_e_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_){
_start:
{
lean_object* v___x_1317_; uint8_t v_transparency_1318_; uint8_t v___x_1319_; lean_object* v___x_1320_; lean_object* v___y_1322_; uint8_t v___x_1349_; 
v___x_1317_ = l_Lean_Meta_Context_config(v_a_1312_);
v_transparency_1318_ = lean_ctor_get_uint8(v___x_1317_, 9);
lean_dec_ref(v___x_1317_);
v___x_1319_ = 0;
v___x_1320_ = lean_unsigned_to_nat(100000u);
v___x_1349_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1318_, v___x_1319_);
if (v___x_1349_ == 0)
{
lean_object* v_keyedConfig_1350_; uint8_t v_trackZetaDelta_1351_; lean_object* v_zetaDeltaSet_1352_; lean_object* v_lctx_1353_; lean_object* v_localInstances_1354_; lean_object* v_defEqCtx_x3f_1355_; lean_object* v_synthPendingDepth_1356_; lean_object* v_customCanUnfoldPredicate_x3f_1357_; uint8_t v_univApprox_1358_; uint8_t v_inTypeClassResolution_1359_; uint8_t v_cacheInferType_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
v_keyedConfig_1350_ = lean_ctor_get(v_a_1312_, 0);
v_trackZetaDelta_1351_ = lean_ctor_get_uint8(v_a_1312_, sizeof(void*)*7);
v_zetaDeltaSet_1352_ = lean_ctor_get(v_a_1312_, 1);
v_lctx_1353_ = lean_ctor_get(v_a_1312_, 2);
v_localInstances_1354_ = lean_ctor_get(v_a_1312_, 3);
v_defEqCtx_x3f_1355_ = lean_ctor_get(v_a_1312_, 4);
v_synthPendingDepth_1356_ = lean_ctor_get(v_a_1312_, 5);
v_customCanUnfoldPredicate_x3f_1357_ = lean_ctor_get(v_a_1312_, 6);
v_univApprox_1358_ = lean_ctor_get_uint8(v_a_1312_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1359_ = lean_ctor_get_uint8(v_a_1312_, sizeof(void*)*7 + 2);
v_cacheInferType_1360_ = lean_ctor_get_uint8(v_a_1312_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1350_);
v___x_1361_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1319_, v_keyedConfig_1350_);
lean_inc(v_customCanUnfoldPredicate_x3f_1357_);
lean_inc(v_synthPendingDepth_1356_);
lean_inc(v_defEqCtx_x3f_1355_);
lean_inc_ref(v_localInstances_1354_);
lean_inc_ref(v_lctx_1353_);
lean_inc(v_zetaDeltaSet_1352_);
v___x_1362_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1362_, 0, v___x_1361_);
lean_ctor_set(v___x_1362_, 1, v_zetaDeltaSet_1352_);
lean_ctor_set(v___x_1362_, 2, v_lctx_1353_);
lean_ctor_set(v___x_1362_, 3, v_localInstances_1354_);
lean_ctor_set(v___x_1362_, 4, v_defEqCtx_x3f_1355_);
lean_ctor_set(v___x_1362_, 5, v_synthPendingDepth_1356_);
lean_ctor_set(v___x_1362_, 6, v_customCanUnfoldPredicate_x3f_1357_);
lean_ctor_set_uint8(v___x_1362_, sizeof(void*)*7, v_trackZetaDelta_1351_);
lean_ctor_set_uint8(v___x_1362_, sizeof(void*)*7 + 1, v_univApprox_1358_);
lean_ctor_set_uint8(v___x_1362_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1359_);
lean_ctor_set_uint8(v___x_1362_, sizeof(void*)*7 + 3, v_cacheInferType_1360_);
v___x_1363_ = lp_KicsLean_Cleap_Bridge_NegShow_normal(v___x_1320_, v_e_1311_, v___x_1362_, v_a_1313_, v_a_1314_, v_a_1315_);
lean_dec_ref_known(v___x_1362_, 7);
v___y_1322_ = v___x_1363_;
goto v___jp_1321_;
}
else
{
lean_object* v___x_1364_; 
v___x_1364_ = lp_KicsLean_Cleap_Bridge_NegShow_normal(v___x_1320_, v_e_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_);
v___y_1322_ = v___x_1364_;
goto v___jp_1321_;
}
v___jp_1321_:
{
if (lean_obj_tag(v___y_1322_) == 0)
{
lean_object* v_a_1323_; lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1331_; 
v_a_1323_ = lean_ctor_get(v___y_1322_, 0);
v_isSharedCheck_1331_ = !lean_is_exclusive(v___y_1322_);
if (v_isSharedCheck_1331_ == 0)
{
v___x_1325_ = v___y_1322_;
v_isShared_1326_ = v_isSharedCheck_1331_;
goto v_resetjp_1324_;
}
else
{
lean_inc(v_a_1323_);
lean_dec(v___y_1322_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1331_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v___x_1327_; lean_object* v___x_1329_; 
v___x_1327_ = lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0(v___x_1320_, v_a_1323_);
if (v_isShared_1326_ == 0)
{
lean_ctor_set(v___x_1325_, 0, v___x_1327_);
v___x_1329_ = v___x_1325_;
goto v_reusejp_1328_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v___x_1327_);
v___x_1329_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1328_;
}
v_reusejp_1328_:
{
return v___x_1329_;
}
}
}
else
{
lean_object* v_a_1332_; lean_object* v___x_1334_; uint8_t v_isShared_1335_; uint8_t v_isSharedCheck_1348_; 
v_a_1332_ = lean_ctor_get(v___y_1322_, 0);
v_isSharedCheck_1348_ = !lean_is_exclusive(v___y_1322_);
if (v_isSharedCheck_1348_ == 0)
{
v___x_1334_ = v___y_1322_;
v_isShared_1335_ = v_isSharedCheck_1348_;
goto v_resetjp_1333_;
}
else
{
lean_inc(v_a_1332_);
lean_dec(v___y_1322_);
v___x_1334_ = lean_box(0);
v_isShared_1335_ = v_isSharedCheck_1348_;
goto v_resetjp_1333_;
}
v_resetjp_1333_:
{
uint8_t v___x_1336_; 
v___x_1336_ = l_Lean_Exception_isInterrupt(v_a_1332_);
if (v___x_1336_ == 0)
{
uint8_t v___x_1337_; 
lean_inc(v_a_1332_);
v___x_1337_ = l_Lean_Exception_isRuntime(v_a_1332_);
if (v___x_1337_ == 0)
{
lean_object* v___x_1338_; lean_object* v___x_1340_; 
lean_dec(v_a_1332_);
v___x_1338_ = lean_box(0);
if (v_isShared_1335_ == 0)
{
lean_ctor_set_tag(v___x_1334_, 0);
lean_ctor_set(v___x_1334_, 0, v___x_1338_);
v___x_1340_ = v___x_1334_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v___x_1338_);
v___x_1340_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
return v___x_1340_;
}
}
else
{
lean_object* v___x_1343_; 
if (v_isShared_1335_ == 0)
{
v___x_1343_ = v___x_1334_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v_a_1332_);
v___x_1343_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
return v___x_1343_;
}
}
}
else
{
lean_object* v___x_1346_; 
if (v_isShared_1335_ == 0)
{
v___x_1346_ = v___x_1334_;
goto v_reusejp_1345_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v_a_1332_);
v___x_1346_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1345_;
}
v_reusejp_1345_:
{
return v___x_1346_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0___boxed(lean_object* v_e_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_){
_start:
{
lean_object* v_res_1371_; 
v_res_1371_ = lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0(v_e_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_);
lean_dec(v_a_1369_);
lean_dec_ref(v_a_1368_);
lean_dec(v_a_1367_);
lean_dec_ref(v_a_1366_);
return v_res_1371_;
}
}
static lean_object* _init_lp_M157Amounts_M157_ending___closed__5(void){
_start:
{
lean_object* v___x_1383_; lean_object* v___x_1384_; 
v___x_1383_ = ((lean_object*)(lp_M157Amounts_M157_ending___closed__4));
v___x_1384_ = l_Lean_stringToMessageData(v___x_1383_);
return v___x_1384_;
}
}
static lean_object* _init_lp_M157Amounts_M157_ending___closed__7(void){
_start:
{
lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1386_ = ((lean_object*)(lp_M157Amounts_M157_ending___closed__6));
v___x_1387_ = l_Lean_stringToMessageData(v___x_1386_);
return v___x_1387_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_ending(lean_object* v_00_u03c1_1389_, lean_object* v_body_1390_, lean_object* v_D_1391_, lean_object* v_i_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_){
_start:
{
lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1398_ = ((lean_object*)(lp_M157Amounts_M157_ending___closed__1));
lean_inc(v_i_1392_);
v___x_1399_ = l_Lean_mkRawNatLit(v_i_1392_);
v___x_1400_ = lean_unsigned_to_nat(4u);
v___x_1401_ = lean_mk_empty_array_with_capacity(v___x_1400_);
lean_inc_ref(v_00_u03c1_1389_);
v___x_1402_ = lean_array_push(v___x_1401_, v_00_u03c1_1389_);
lean_inc_ref(v_body_1390_);
v___x_1403_ = lean_array_push(v___x_1402_, v_body_1390_);
v___x_1404_ = lean_array_push(v___x_1403_, v___x_1399_);
lean_inc_ref(v_D_1391_);
v___x_1405_ = lean_array_push(v___x_1404_, v_D_1391_);
v___x_1406_ = l_Lean_Meta_mkAppM(v___x_1398_, v___x_1405_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_);
if (lean_obj_tag(v___x_1406_) == 0)
{
lean_object* v_a_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; 
v_a_1407_ = lean_ctor_get(v___x_1406_, 0);
lean_inc_n(v_a_1407_, 2);
lean_dec_ref_known(v___x_1406_, 1);
v___x_1408_ = ((lean_object*)(lp_M157Amounts_M157_ending___closed__3));
v___x_1409_ = lean_unsigned_to_nat(1u);
v___x_1410_ = lean_mk_empty_array_with_capacity(v___x_1409_);
v___x_1411_ = lean_array_push(v___x_1410_, v_a_1407_);
v___x_1412_ = l_Lean_Meta_mkAppM(v___x_1408_, v___x_1411_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_);
if (lean_obj_tag(v___x_1412_) == 0)
{
lean_object* v_a_1413_; lean_object* v___x_1414_; 
v_a_1413_ = lean_ctor_get(v___x_1412_, 0);
lean_inc(v_a_1413_);
lean_dec_ref_known(v___x_1412_, 1);
v___x_1414_ = lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0(v_a_1413_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_);
if (lean_obj_tag(v___x_1414_) == 0)
{
lean_object* v_a_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1551_; 
v_a_1415_ = lean_ctor_get(v___x_1414_, 0);
v_isSharedCheck_1551_ = !lean_is_exclusive(v___x_1414_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1417_ = v___x_1414_;
v_isShared_1418_ = v_isSharedCheck_1551_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_a_1415_);
lean_dec(v___x_1414_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1551_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
if (lean_obj_tag(v_a_1415_) == 0)
{
lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; 
lean_del_object(v___x_1417_);
lean_dec(v_a_1407_);
lean_dec_ref(v_D_1391_);
lean_dec_ref(v_body_1390_);
lean_dec_ref(v_00_u03c1_1389_);
v___x_1419_ = lean_obj_once(&lp_M157Amounts_M157_ending___closed__5, &lp_M157Amounts_M157_ending___closed__5_once, _init_lp_M157Amounts_M157_ending___closed__5);
v___x_1420_ = l_Nat_reprFast(v_i_1392_);
v___x_1421_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1421_, 0, v___x_1420_);
v___x_1422_ = l_Lean_MessageData_ofFormat(v___x_1421_);
v___x_1423_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1419_);
lean_ctor_set(v___x_1423_, 1, v___x_1422_);
v___x_1424_ = lean_obj_once(&lp_M157Amounts_M157_ending___closed__7, &lp_M157Amounts_M157_ending___closed__7_once, _init_lp_M157Amounts_M157_ending___closed__7);
v___x_1425_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1423_);
lean_ctor_set(v___x_1425_, 1, v___x_1424_);
v___x_1426_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_importedRelevantConstants_spec__0_spec__0_spec__1_spec__10_spec__12_spec__14___redArg(v___x_1425_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_);
return v___x_1426_;
}
else
{
lean_object* v_val_1427_; 
v_val_1427_ = lean_ctor_get(v_a_1415_, 0);
lean_inc(v_val_1427_);
lean_dec_ref_known(v_a_1415_, 1);
if (lean_obj_tag(v_val_1427_) == 0)
{
lean_object* v___x_1428_; 
lean_del_object(v___x_1417_);
lean_dec_ref(v_D_1391_);
lean_dec_ref(v_body_1390_);
lean_dec_ref(v_00_u03c1_1389_);
v___x_1428_ = lp_M157Amounts_M157_shown(v_a_1407_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_);
if (lean_obj_tag(v___x_1428_) == 0)
{
lean_object* v_a_1429_; lean_object* v___x_1431_; uint8_t v_isShared_1432_; uint8_t v_isSharedCheck_1441_; 
v_a_1429_ = lean_ctor_get(v___x_1428_, 0);
v_isSharedCheck_1441_ = !lean_is_exclusive(v___x_1428_);
if (v_isSharedCheck_1441_ == 0)
{
v___x_1431_ = v___x_1428_;
v_isShared_1432_ = v_isSharedCheck_1441_;
goto v_resetjp_1430_;
}
else
{
lean_inc(v_a_1429_);
lean_dec(v___x_1428_);
v___x_1431_ = lean_box(0);
v_isShared_1432_ = v_isSharedCheck_1441_;
goto v_resetjp_1430_;
}
v_resetjp_1430_:
{
uint8_t v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1439_; 
v___x_1433_ = 1;
v___x_1434_ = lean_unsigned_to_nat(0u);
v___x_1435_ = lean_obj_once(&lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__5, &lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__5_once, _init_lp_M157Amounts_M157_instToExprBound__amounts_toExpr___closed__5);
v___x_1436_ = lean_box(0);
v___x_1437_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1437_, 0, v_i_1392_);
lean_ctor_set(v___x_1437_, 1, v_a_1429_);
lean_ctor_set(v___x_1437_, 2, v___x_1435_);
lean_ctor_set(v___x_1437_, 3, v___x_1434_);
lean_ctor_set(v___x_1437_, 4, v___x_1436_);
lean_ctor_set_uint8(v___x_1437_, sizeof(void*)*5, v___x_1433_);
if (v_isShared_1432_ == 0)
{
lean_ctor_set(v___x_1431_, 0, v___x_1437_);
v___x_1439_ = v___x_1431_;
goto v_reusejp_1438_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v___x_1437_);
v___x_1439_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1438_;
}
v_reusejp_1438_:
{
return v___x_1439_;
}
}
}
else
{
lean_object* v_a_1442_; lean_object* v___x_1444_; uint8_t v_isShared_1445_; uint8_t v_isSharedCheck_1449_; 
lean_dec(v_i_1392_);
v_a_1442_ = lean_ctor_get(v___x_1428_, 0);
v_isSharedCheck_1449_ = !lean_is_exclusive(v___x_1428_);
if (v_isSharedCheck_1449_ == 0)
{
v___x_1444_ = v___x_1428_;
v_isShared_1445_ = v_isSharedCheck_1449_;
goto v_resetjp_1443_;
}
else
{
lean_inc(v_a_1442_);
lean_dec(v___x_1428_);
v___x_1444_ = lean_box(0);
v_isShared_1445_ = v_isSharedCheck_1449_;
goto v_resetjp_1443_;
}
v_resetjp_1443_:
{
lean_object* v___x_1447_; 
if (v_isShared_1445_ == 0)
{
v___x_1447_ = v___x_1444_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v_a_1442_);
v___x_1447_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
return v___x_1447_;
}
}
}
}
else
{
lean_object* v_val_1450_; lean_object* v___x_1452_; uint8_t v_isShared_1453_; uint8_t v_isSharedCheck_1550_; 
lean_dec(v_a_1407_);
v_val_1450_ = lean_ctor_get(v_val_1427_, 0);
v_isSharedCheck_1550_ = !lean_is_exclusive(v_val_1427_);
if (v_isSharedCheck_1550_ == 0)
{
v___x_1452_ = v_val_1427_;
v_isShared_1453_ = v_isSharedCheck_1550_;
goto v_resetjp_1451_;
}
else
{
lean_inc(v_val_1450_);
lean_dec(v_val_1427_);
v___x_1452_ = lean_box(0);
v_isShared_1453_ = v_isSharedCheck_1550_;
goto v_resetjp_1451_;
}
v_resetjp_1451_:
{
lean_object* v_fst_1454_; lean_object* v_snd_1455_; lean_object* v___x_1457_; uint8_t v_isShared_1458_; uint8_t v_isSharedCheck_1549_; 
v_fst_1454_ = lean_ctor_get(v_val_1450_, 0);
v_snd_1455_ = lean_ctor_get(v_val_1450_, 1);
v_isSharedCheck_1549_ = !lean_is_exclusive(v_val_1450_);
if (v_isSharedCheck_1549_ == 0)
{
v___x_1457_ = v_val_1450_;
v_isShared_1458_ = v_isSharedCheck_1549_;
goto v_resetjp_1456_;
}
else
{
lean_inc(v_snd_1455_);
lean_inc(v_fst_1454_);
lean_dec(v_val_1450_);
v___x_1457_ = lean_box(0);
v_isShared_1458_ = v_isSharedCheck_1549_;
goto v_resetjp_1456_;
}
v_resetjp_1456_:
{
lean_object* v___y_1460_; lean_object* v___y_1461_; lean_object* v___y_1462_; lean_object* v___y_1475_; lean_object* v___y_1476_; lean_object* v___y_1477_; lean_object* v___y_1478_; lean_object* v___y_1479_; lean_object* v___y_1480_; lean_object* v___y_1481_; lean_object* v___y_1482_; lean_object* v___y_1483_; lean_object* v_bound_1508_; lean_object* v_amount_1509_; lean_object* v_fst_1511_; lean_object* v_snd_1512_; lean_object* v___y_1513_; lean_object* v___y_1514_; lean_object* v___y_1515_; lean_object* v___y_1516_; uint8_t v___x_1533_; 
v_bound_1508_ = lean_ctor_get(v_snd_1455_, 0);
lean_inc_ref(v_bound_1508_);
v_amount_1509_ = lean_ctor_get(v_snd_1455_, 1);
lean_inc(v_amount_1509_);
v___x_1533_ = lp_KicsLean_Cleap_Bridge_M157Reached_Bound_empty(v_bound_1508_);
if (v___x_1533_ == 0)
{
lean_object* v___x_1534_; lean_object* v___x_1535_; 
lean_inc(v_snd_1455_);
v___x_1534_ = lp_M157Amounts_M157_instToExprShortfall__amounts_toExpr(v_snd_1455_);
lean_inc_ref(v_body_1390_);
lean_inc_ref(v_00_u03c1_1389_);
v___x_1535_ = lp_M157Amounts_M157_atBound(v_00_u03c1_1389_, v_body_1390_, v___x_1534_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_);
if (lean_obj_tag(v___x_1535_) == 0)
{
lean_object* v_a_1536_; lean_object* v_fst_1537_; lean_object* v_snd_1538_; 
v_a_1536_ = lean_ctor_get(v___x_1535_, 0);
lean_inc(v_a_1536_);
lean_dec_ref_known(v___x_1535_, 1);
v_fst_1537_ = lean_ctor_get(v_a_1536_, 0);
lean_inc(v_fst_1537_);
v_snd_1538_ = lean_ctor_get(v_a_1536_, 1);
lean_inc(v_snd_1538_);
lean_dec(v_a_1536_);
v_fst_1511_ = v_fst_1537_;
v_snd_1512_ = v_snd_1538_;
v___y_1513_ = v_a_1393_;
v___y_1514_ = v_a_1394_;
v___y_1515_ = v_a_1395_;
v___y_1516_ = v_a_1396_;
goto v___jp_1510_;
}
else
{
lean_object* v_a_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1546_; 
lean_dec(v_amount_1509_);
lean_dec_ref(v_bound_1508_);
lean_del_object(v___x_1457_);
lean_dec(v_snd_1455_);
lean_dec(v_fst_1454_);
lean_del_object(v___x_1452_);
lean_del_object(v___x_1417_);
lean_dec(v_i_1392_);
lean_dec_ref(v_D_1391_);
lean_dec_ref(v_body_1390_);
lean_dec_ref(v_00_u03c1_1389_);
v_a_1539_ = lean_ctor_get(v___x_1535_, 0);
v_isSharedCheck_1546_ = !lean_is_exclusive(v___x_1535_);
if (v_isSharedCheck_1546_ == 0)
{
v___x_1541_ = v___x_1535_;
v_isShared_1542_ = v_isSharedCheck_1546_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_a_1539_);
lean_dec(v___x_1535_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1546_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1544_; 
if (v_isShared_1542_ == 0)
{
v___x_1544_ = v___x_1541_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v_a_1539_);
v___x_1544_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
return v___x_1544_;
}
}
}
}
else
{
lean_object* v___x_1547_; lean_object* v___x_1548_; 
v___x_1547_ = lean_box(0);
v___x_1548_ = ((lean_object*)(lp_M157Amounts_M157_instToExprAmount__amounts_toExpr___closed__17));
v_fst_1511_ = v___x_1547_;
v_snd_1512_ = v___x_1548_;
v___y_1513_ = v_a_1393_;
v___y_1514_ = v_a_1394_;
v___y_1515_ = v_a_1395_;
v___y_1516_ = v_a_1396_;
goto v___jp_1510_;
}
v___jp_1459_:
{
uint8_t v_side_1463_; lean_object* v_number_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; uint8_t v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1472_; 
v_side_1463_ = lean_ctor_get_uint8(v___y_1461_, sizeof(void*)*2);
v_number_1464_ = lean_ctor_get(v___y_1461_, 1);
lean_inc(v_number_1464_);
lean_dec_ref(v___y_1461_);
v___x_1465_ = lean_box(v_side_1463_);
v___x_1466_ = lean_obj_tag_nat(v___x_1465_);
lean_dec(v___x_1465_);
v___x_1467_ = lean_nat_dec_eq(v___x_1466_, v___x_1409_);
v___x_1468_ = lean_box(0);
v___x_1469_ = lp_M157Amounts_List_mapTR_loop___at___00M157_ending_spec__1(v_fst_1454_, v___x_1468_);
v___x_1470_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1470_, 0, v_i_1392_);
lean_ctor_set(v___x_1470_, 1, v___y_1462_);
lean_ctor_set(v___x_1470_, 2, v_number_1464_);
lean_ctor_set(v___x_1470_, 3, v___y_1460_);
lean_ctor_set(v___x_1470_, 4, v___x_1469_);
lean_ctor_set_uint8(v___x_1470_, sizeof(void*)*5, v___x_1467_);
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 0, v___x_1470_);
v___x_1472_ = v___x_1417_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v___x_1470_);
v___x_1472_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
return v___x_1472_;
}
}
v___jp_1474_:
{
lean_object* v___x_1484_; 
lean_inc(v_i_1392_);
v___x_1484_ = lp_M157Amounts_M157_claim(v_00_u03c1_1389_, v_body_1390_, v_i_1392_, v_D_1391_, v___y_1480_, v___y_1483_, v___y_1481_, v___y_1477_, v___y_1479_, v___y_1482_);
if (lean_obj_tag(v___x_1484_) == 0)
{
lean_object* v_a_1485_; lean_object* v___x_1486_; 
v_a_1485_ = lean_ctor_get(v___x_1484_, 0);
lean_inc(v_a_1485_);
lean_dec_ref_known(v___x_1484_, 1);
v___x_1486_ = lp_KicsLean_Cleap_Bridge_NegFind_confirms_x3f___redArg(v_a_1485_, v___y_1479_, v___y_1482_);
lean_dec(v_a_1485_);
if (lean_obj_tag(v___x_1486_) == 0)
{
lean_object* v_a_1487_; 
v_a_1487_ = lean_ctor_get(v___x_1486_, 0);
lean_inc(v_a_1487_);
lean_dec_ref_known(v___x_1486_, 1);
if (lean_obj_tag(v_a_1487_) == 0)
{
v___y_1460_ = v___y_1475_;
v___y_1461_ = v___y_1476_;
v___y_1462_ = v___y_1478_;
goto v___jp_1459_;
}
else
{
lean_object* v_val_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
lean_dec_ref(v___y_1478_);
v_val_1488_ = lean_ctor_get(v_a_1487_, 0);
lean_inc(v_val_1488_);
lean_dec_ref_known(v_a_1487_, 1);
v___x_1489_ = ((lean_object*)(lp_M157Amounts_M157_ending___closed__8));
v___x_1490_ = lp_KicsLean_Cleap_Bridge_NegFind_Why_text(v_val_1488_);
lean_dec(v_val_1488_);
v___x_1491_ = lean_string_append(v___x_1489_, v___x_1490_);
lean_dec_ref(v___x_1490_);
v___y_1460_ = v___y_1475_;
v___y_1461_ = v___y_1476_;
v___y_1462_ = v___x_1491_;
goto v___jp_1459_;
}
}
else
{
lean_object* v_a_1492_; lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1499_; 
lean_dec_ref(v___y_1478_);
lean_dec_ref(v___y_1476_);
lean_dec(v___y_1475_);
lean_dec(v_fst_1454_);
lean_del_object(v___x_1417_);
lean_dec(v_i_1392_);
v_a_1492_ = lean_ctor_get(v___x_1486_, 0);
v_isSharedCheck_1499_ = !lean_is_exclusive(v___x_1486_);
if (v_isSharedCheck_1499_ == 0)
{
v___x_1494_ = v___x_1486_;
v_isShared_1495_ = v_isSharedCheck_1499_;
goto v_resetjp_1493_;
}
else
{
lean_inc(v_a_1492_);
lean_dec(v___x_1486_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1499_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
lean_object* v___x_1497_; 
if (v_isShared_1495_ == 0)
{
v___x_1497_ = v___x_1494_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v_a_1492_);
v___x_1497_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
return v___x_1497_;
}
}
}
}
else
{
lean_object* v_a_1500_; lean_object* v___x_1502_; uint8_t v_isShared_1503_; uint8_t v_isSharedCheck_1507_; 
lean_dec_ref(v___y_1478_);
lean_dec_ref(v___y_1476_);
lean_dec(v___y_1475_);
lean_dec(v_fst_1454_);
lean_del_object(v___x_1417_);
lean_dec(v_i_1392_);
v_a_1500_ = lean_ctor_get(v___x_1484_, 0);
v_isSharedCheck_1507_ = !lean_is_exclusive(v___x_1484_);
if (v_isSharedCheck_1507_ == 0)
{
v___x_1502_ = v___x_1484_;
v_isShared_1503_ = v_isSharedCheck_1507_;
goto v_resetjp_1501_;
}
else
{
lean_inc(v_a_1500_);
lean_dec(v___x_1484_);
v___x_1502_ = lean_box(0);
v_isShared_1503_ = v_isSharedCheck_1507_;
goto v_resetjp_1501_;
}
v_resetjp_1501_:
{
lean_object* v___x_1505_; 
if (v_isShared_1503_ == 0)
{
v___x_1505_ = v___x_1502_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1506_; 
v_reuseFailAlloc_1506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1506_, 0, v_a_1500_);
v___x_1505_ = v_reuseFailAlloc_1506_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
return v___x_1505_;
}
}
}
}
v___jp_1510_:
{
uint8_t v___x_1517_; 
v___x_1517_ = lp_KicsLean_Cleap_Bridge_M157Reached_Bound_empty(v_bound_1508_);
if (v___x_1517_ == 0)
{
if (lean_obj_tag(v_fst_1511_) == 0)
{
lean_object* v___x_1519_; 
lean_del_object(v___x_1452_);
lean_inc(v_fst_1454_);
if (v_isShared_1458_ == 0)
{
lean_ctor_set_tag(v___x_1457_, 1);
v___x_1519_ = v___x_1457_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v_fst_1454_);
lean_ctor_set(v_reuseFailAlloc_1520_, 1, v_snd_1455_);
v___x_1519_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
v___y_1475_ = v_amount_1509_;
v___y_1476_ = v_bound_1508_;
v___y_1477_ = v___y_1514_;
v___y_1478_ = v_snd_1512_;
v___y_1479_ = v___y_1515_;
v___y_1480_ = v_fst_1511_;
v___y_1481_ = v___y_1513_;
v___y_1482_ = v___y_1516_;
v___y_1483_ = v___x_1519_;
goto v___jp_1474_;
}
}
else
{
lean_object* v___x_1522_; 
lean_del_object(v___x_1457_);
if (v_isShared_1453_ == 0)
{
lean_ctor_set_tag(v___x_1452_, 0);
lean_ctor_set(v___x_1452_, 0, v_snd_1455_);
v___x_1522_ = v___x_1452_;
goto v_reusejp_1521_;
}
else
{
lean_object* v_reuseFailAlloc_1523_; 
v_reuseFailAlloc_1523_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1523_, 0, v_snd_1455_);
v___x_1522_ = v_reuseFailAlloc_1523_;
goto v_reusejp_1521_;
}
v_reusejp_1521_:
{
v___y_1475_ = v_amount_1509_;
v___y_1476_ = v_bound_1508_;
v___y_1477_ = v___y_1514_;
v___y_1478_ = v_snd_1512_;
v___y_1479_ = v___y_1515_;
v___y_1480_ = v_fst_1511_;
v___y_1481_ = v___y_1513_;
v___y_1482_ = v___y_1516_;
v___y_1483_ = v___x_1522_;
goto v___jp_1474_;
}
}
}
else
{
lean_object* v___x_1525_; uint8_t v_isShared_1526_; uint8_t v_isSharedCheck_1530_; 
lean_del_object(v___x_1457_);
lean_del_object(v___x_1452_);
v_isSharedCheck_1530_ = !lean_is_exclusive(v_snd_1455_);
if (v_isSharedCheck_1530_ == 0)
{
lean_object* v_unused_1531_; lean_object* v_unused_1532_; 
v_unused_1531_ = lean_ctor_get(v_snd_1455_, 1);
lean_dec(v_unused_1531_);
v_unused_1532_ = lean_ctor_get(v_snd_1455_, 0);
lean_dec(v_unused_1532_);
v___x_1525_ = v_snd_1455_;
v_isShared_1526_ = v_isSharedCheck_1530_;
goto v_resetjp_1524_;
}
else
{
lean_dec(v_snd_1455_);
v___x_1525_ = lean_box(0);
v_isShared_1526_ = v_isSharedCheck_1530_;
goto v_resetjp_1524_;
}
v_resetjp_1524_:
{
lean_object* v___x_1528_; 
lean_inc_ref(v_bound_1508_);
lean_inc(v_fst_1454_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set_tag(v___x_1525_, 2);
lean_ctor_set(v___x_1525_, 1, v_bound_1508_);
lean_ctor_set(v___x_1525_, 0, v_fst_1454_);
v___x_1528_ = v___x_1525_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1529_; 
v_reuseFailAlloc_1529_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1529_, 0, v_fst_1454_);
lean_ctor_set(v_reuseFailAlloc_1529_, 1, v_bound_1508_);
v___x_1528_ = v_reuseFailAlloc_1529_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
v___y_1475_ = v_amount_1509_;
v___y_1476_ = v_bound_1508_;
v___y_1477_ = v___y_1514_;
v___y_1478_ = v_snd_1512_;
v___y_1479_ = v___y_1515_;
v___y_1480_ = v_fst_1511_;
v___y_1481_ = v___y_1513_;
v___y_1482_ = v___y_1516_;
v___y_1483_ = v___x_1528_;
goto v___jp_1474_;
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
lean_object* v_a_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1559_; 
lean_dec(v_a_1407_);
lean_dec(v_i_1392_);
lean_dec_ref(v_D_1391_);
lean_dec_ref(v_body_1390_);
lean_dec_ref(v_00_u03c1_1389_);
v_a_1552_ = lean_ctor_get(v___x_1414_, 0);
v_isSharedCheck_1559_ = !lean_is_exclusive(v___x_1414_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1554_ = v___x_1414_;
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_a_1552_);
lean_dec(v___x_1414_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v___x_1557_; 
if (v_isShared_1555_ == 0)
{
v___x_1557_ = v___x_1554_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_a_1552_);
v___x_1557_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
return v___x_1557_;
}
}
}
}
else
{
lean_object* v_a_1560_; lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1567_; 
lean_dec(v_a_1407_);
lean_dec(v_i_1392_);
lean_dec_ref(v_D_1391_);
lean_dec_ref(v_body_1390_);
lean_dec_ref(v_00_u03c1_1389_);
v_a_1560_ = lean_ctor_get(v___x_1412_, 0);
v_isSharedCheck_1567_ = !lean_is_exclusive(v___x_1412_);
if (v_isSharedCheck_1567_ == 0)
{
v___x_1562_ = v___x_1412_;
v_isShared_1563_ = v_isSharedCheck_1567_;
goto v_resetjp_1561_;
}
else
{
lean_inc(v_a_1560_);
lean_dec(v___x_1412_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1567_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
lean_object* v___x_1565_; 
if (v_isShared_1563_ == 0)
{
v___x_1565_ = v___x_1562_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v_a_1560_);
v___x_1565_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
return v___x_1565_;
}
}
}
}
else
{
lean_object* v_a_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1575_; 
lean_dec(v_i_1392_);
lean_dec_ref(v_D_1391_);
lean_dec_ref(v_body_1390_);
lean_dec_ref(v_00_u03c1_1389_);
v_a_1568_ = lean_ctor_get(v___x_1406_, 0);
v_isSharedCheck_1575_ = !lean_is_exclusive(v___x_1406_);
if (v_isSharedCheck_1575_ == 0)
{
v___x_1570_ = v___x_1406_;
v_isShared_1571_ = v_isSharedCheck_1575_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_a_1568_);
lean_dec(v___x_1406_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1575_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v___x_1573_; 
if (v_isShared_1571_ == 0)
{
v___x_1573_ = v___x_1570_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v_a_1568_);
v___x_1573_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
return v___x_1573_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_ending___boxed(lean_object* v_00_u03c1_1576_, lean_object* v_body_1577_, lean_object* v_D_1578_, lean_object* v_i_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_){
_start:
{
lean_object* v_res_1585_; 
v_res_1585_ = lp_M157Amounts_M157_ending(v_00_u03c1_1576_, v_body_1577_, v_D_1578_, v_i_1579_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1583_);
lean_dec(v_a_1583_);
lean_dec_ref(v_a_1582_);
lean_dec(v_a_1581_);
lean_dec_ref(v_a_1580_);
return v_res_1585_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__1(lean_object* v_e_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_){
_start:
{
lean_object* v___y_1593_; lean_object* v___x_1620_; uint8_t v_transparency_1621_; uint8_t v___x_1622_; lean_object* v___x_1623_; uint8_t v___x_1624_; 
v___x_1620_ = l_Lean_Meta_Context_config(v_a_1587_);
v_transparency_1621_ = lean_ctor_get_uint8(v___x_1620_, 9);
lean_dec_ref(v___x_1620_);
v___x_1622_ = 0;
v___x_1623_ = lean_unsigned_to_nat(100000u);
v___x_1624_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1621_, v___x_1622_);
if (v___x_1624_ == 0)
{
lean_object* v_keyedConfig_1625_; uint8_t v_trackZetaDelta_1626_; lean_object* v_zetaDeltaSet_1627_; lean_object* v_lctx_1628_; lean_object* v_localInstances_1629_; lean_object* v_defEqCtx_x3f_1630_; lean_object* v_synthPendingDepth_1631_; lean_object* v_customCanUnfoldPredicate_x3f_1632_; uint8_t v_univApprox_1633_; uint8_t v_inTypeClassResolution_1634_; uint8_t v_cacheInferType_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; 
v_keyedConfig_1625_ = lean_ctor_get(v_a_1587_, 0);
v_trackZetaDelta_1626_ = lean_ctor_get_uint8(v_a_1587_, sizeof(void*)*7);
v_zetaDeltaSet_1627_ = lean_ctor_get(v_a_1587_, 1);
v_lctx_1628_ = lean_ctor_get(v_a_1587_, 2);
v_localInstances_1629_ = lean_ctor_get(v_a_1587_, 3);
v_defEqCtx_x3f_1630_ = lean_ctor_get(v_a_1587_, 4);
v_synthPendingDepth_1631_ = lean_ctor_get(v_a_1587_, 5);
v_customCanUnfoldPredicate_x3f_1632_ = lean_ctor_get(v_a_1587_, 6);
v_univApprox_1633_ = lean_ctor_get_uint8(v_a_1587_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1634_ = lean_ctor_get_uint8(v_a_1587_, sizeof(void*)*7 + 2);
v_cacheInferType_1635_ = lean_ctor_get_uint8(v_a_1587_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1625_);
v___x_1636_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1622_, v_keyedConfig_1625_);
lean_inc(v_customCanUnfoldPredicate_x3f_1632_);
lean_inc(v_synthPendingDepth_1631_);
lean_inc(v_defEqCtx_x3f_1630_);
lean_inc_ref(v_localInstances_1629_);
lean_inc_ref(v_lctx_1628_);
lean_inc(v_zetaDeltaSet_1627_);
v___x_1637_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1637_, 0, v___x_1636_);
lean_ctor_set(v___x_1637_, 1, v_zetaDeltaSet_1627_);
lean_ctor_set(v___x_1637_, 2, v_lctx_1628_);
lean_ctor_set(v___x_1637_, 3, v_localInstances_1629_);
lean_ctor_set(v___x_1637_, 4, v_defEqCtx_x3f_1630_);
lean_ctor_set(v___x_1637_, 5, v_synthPendingDepth_1631_);
lean_ctor_set(v___x_1637_, 6, v_customCanUnfoldPredicate_x3f_1632_);
lean_ctor_set_uint8(v___x_1637_, sizeof(void*)*7, v_trackZetaDelta_1626_);
lean_ctor_set_uint8(v___x_1637_, sizeof(void*)*7 + 1, v_univApprox_1633_);
lean_ctor_set_uint8(v___x_1637_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1634_);
lean_ctor_set_uint8(v___x_1637_, sizeof(void*)*7 + 3, v_cacheInferType_1635_);
v___x_1638_ = lp_KicsLean_Cleap_Bridge_NegShow_normal(v___x_1623_, v_e_1586_, v___x_1637_, v_a_1588_, v_a_1589_, v_a_1590_);
lean_dec_ref_known(v___x_1637_, 7);
v___y_1593_ = v___x_1638_;
goto v___jp_1592_;
}
else
{
lean_object* v___x_1639_; 
v___x_1639_ = lp_KicsLean_Cleap_Bridge_NegShow_normal(v___x_1623_, v_e_1586_, v_a_1587_, v_a_1588_, v_a_1589_, v_a_1590_);
v___y_1593_ = v___x_1639_;
goto v___jp_1592_;
}
v___jp_1592_:
{
if (lean_obj_tag(v___y_1593_) == 0)
{
lean_object* v_a_1594_; lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1602_; 
v_a_1594_ = lean_ctor_get(v___y_1593_, 0);
v_isSharedCheck_1602_ = !lean_is_exclusive(v___y_1593_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1596_ = v___y_1593_;
v_isShared_1597_ = v_isSharedCheck_1602_;
goto v_resetjp_1595_;
}
else
{
lean_inc(v_a_1594_);
lean_dec(v___y_1593_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1602_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v___x_1598_; lean_object* v___x_1600_; 
v___x_1598_ = l_Lean_Expr_rawNatLit_x3f(v_a_1594_);
if (v_isShared_1597_ == 0)
{
lean_ctor_set(v___x_1596_, 0, v___x_1598_);
v___x_1600_ = v___x_1596_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v___x_1598_);
v___x_1600_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
return v___x_1600_;
}
}
}
else
{
lean_object* v_a_1603_; lean_object* v___x_1605_; uint8_t v_isShared_1606_; uint8_t v_isSharedCheck_1619_; 
v_a_1603_ = lean_ctor_get(v___y_1593_, 0);
v_isSharedCheck_1619_ = !lean_is_exclusive(v___y_1593_);
if (v_isSharedCheck_1619_ == 0)
{
v___x_1605_ = v___y_1593_;
v_isShared_1606_ = v_isSharedCheck_1619_;
goto v_resetjp_1604_;
}
else
{
lean_inc(v_a_1603_);
lean_dec(v___y_1593_);
v___x_1605_ = lean_box(0);
v_isShared_1606_ = v_isSharedCheck_1619_;
goto v_resetjp_1604_;
}
v_resetjp_1604_:
{
uint8_t v___x_1607_; 
v___x_1607_ = l_Lean_Exception_isInterrupt(v_a_1603_);
if (v___x_1607_ == 0)
{
uint8_t v___x_1608_; 
lean_inc(v_a_1603_);
v___x_1608_ = l_Lean_Exception_isRuntime(v_a_1603_);
if (v___x_1608_ == 0)
{
lean_object* v___x_1609_; lean_object* v___x_1611_; 
lean_dec(v_a_1603_);
v___x_1609_ = lean_box(0);
if (v_isShared_1606_ == 0)
{
lean_ctor_set_tag(v___x_1605_, 0);
lean_ctor_set(v___x_1605_, 0, v___x_1609_);
v___x_1611_ = v___x_1605_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v___x_1609_);
v___x_1611_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
return v___x_1611_;
}
}
else
{
lean_object* v___x_1614_; 
if (v_isShared_1606_ == 0)
{
v___x_1614_ = v___x_1605_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v_a_1603_);
v___x_1614_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
return v___x_1614_;
}
}
}
else
{
lean_object* v___x_1617_; 
if (v_isShared_1606_ == 0)
{
v___x_1617_ = v___x_1605_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v_a_1603_);
v___x_1617_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
return v___x_1617_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__1___boxed(lean_object* v_e_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_){
_start:
{
lean_object* v_res_1646_; 
v_res_1646_ = lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__1(v_e_1640_, v_a_1641_, v_a_1642_, v_a_1643_, v_a_1644_);
lean_dec(v_a_1644_);
lean_dec_ref(v_a_1643_);
lean_dec(v_a_1642_);
lean_dec_ref(v_a_1641_);
return v_res_1646_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_List_mapM_loop___at___00M157_reply_spec__2(lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v___x_1649_, lean_object* v_x_1650_, lean_object* v_x_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_){
_start:
{
if (lean_obj_tag(v_x_1650_) == 0)
{
lean_object* v___x_1657_; lean_object* v___x_1658_; 
lean_dec_ref(v___x_1649_);
lean_dec_ref(v_a_1648_);
lean_dec_ref(v_a_1647_);
v___x_1657_ = l_List_reverse___redArg(v_x_1651_);
v___x_1658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1657_);
return v___x_1658_;
}
else
{
lean_object* v_head_1659_; lean_object* v_tail_1660_; lean_object* v___x_1662_; uint8_t v_isShared_1663_; uint8_t v_isSharedCheck_1678_; 
v_head_1659_ = lean_ctor_get(v_x_1650_, 0);
v_tail_1660_ = lean_ctor_get(v_x_1650_, 1);
v_isSharedCheck_1678_ = !lean_is_exclusive(v_x_1650_);
if (v_isSharedCheck_1678_ == 0)
{
v___x_1662_ = v_x_1650_;
v_isShared_1663_ = v_isSharedCheck_1678_;
goto v_resetjp_1661_;
}
else
{
lean_inc(v_tail_1660_);
lean_inc(v_head_1659_);
lean_dec(v_x_1650_);
v___x_1662_ = lean_box(0);
v_isShared_1663_ = v_isSharedCheck_1678_;
goto v_resetjp_1661_;
}
v_resetjp_1661_:
{
lean_object* v___x_1664_; 
lean_inc_ref(v___x_1649_);
lean_inc_ref(v_a_1648_);
lean_inc_ref(v_a_1647_);
v___x_1664_ = lp_M157Amounts_M157_ending(v_a_1647_, v_a_1648_, v___x_1649_, v_head_1659_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
if (lean_obj_tag(v___x_1664_) == 0)
{
lean_object* v_a_1665_; lean_object* v___x_1667_; 
v_a_1665_ = lean_ctor_get(v___x_1664_, 0);
lean_inc(v_a_1665_);
lean_dec_ref_known(v___x_1664_, 1);
if (v_isShared_1663_ == 0)
{
lean_ctor_set(v___x_1662_, 1, v_x_1651_);
lean_ctor_set(v___x_1662_, 0, v_a_1665_);
v___x_1667_ = v___x_1662_;
goto v_reusejp_1666_;
}
else
{
lean_object* v_reuseFailAlloc_1669_; 
v_reuseFailAlloc_1669_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1669_, 0, v_a_1665_);
lean_ctor_set(v_reuseFailAlloc_1669_, 1, v_x_1651_);
v___x_1667_ = v_reuseFailAlloc_1669_;
goto v_reusejp_1666_;
}
v_reusejp_1666_:
{
v_x_1650_ = v_tail_1660_;
v_x_1651_ = v___x_1667_;
goto _start;
}
}
else
{
lean_object* v_a_1670_; lean_object* v___x_1672_; uint8_t v_isShared_1673_; uint8_t v_isSharedCheck_1677_; 
lean_del_object(v___x_1662_);
lean_dec(v_tail_1660_);
lean_dec(v_x_1651_);
lean_dec_ref(v___x_1649_);
lean_dec_ref(v_a_1648_);
lean_dec_ref(v_a_1647_);
v_a_1670_ = lean_ctor_get(v___x_1664_, 0);
v_isSharedCheck_1677_ = !lean_is_exclusive(v___x_1664_);
if (v_isSharedCheck_1677_ == 0)
{
v___x_1672_ = v___x_1664_;
v_isShared_1673_ = v_isSharedCheck_1677_;
goto v_resetjp_1671_;
}
else
{
lean_inc(v_a_1670_);
lean_dec(v___x_1664_);
v___x_1672_ = lean_box(0);
v_isShared_1673_ = v_isSharedCheck_1677_;
goto v_resetjp_1671_;
}
v_resetjp_1671_:
{
lean_object* v___x_1675_; 
if (v_isShared_1673_ == 0)
{
v___x_1675_ = v___x_1672_;
goto v_reusejp_1674_;
}
else
{
lean_object* v_reuseFailAlloc_1676_; 
v_reuseFailAlloc_1676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1676_, 0, v_a_1670_);
v___x_1675_ = v_reuseFailAlloc_1676_;
goto v_reusejp_1674_;
}
v_reusejp_1674_:
{
return v___x_1675_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_List_mapM_loop___at___00M157_reply_spec__2___boxed(lean_object* v_a_1679_, lean_object* v_a_1680_, lean_object* v___x_1681_, lean_object* v_x_1682_, lean_object* v_x_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_){
_start:
{
lean_object* v_res_1689_; 
v_res_1689_ = lp_M157Amounts_List_mapM_loop___at___00M157_reply_spec__2(v_a_1679_, v_a_1680_, v___x_1681_, v_x_1682_, v_x_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_);
lean_dec(v___y_1687_);
lean_dec_ref(v___y_1686_);
lean_dec(v___y_1685_);
lean_dec_ref(v___y_1684_);
return v_res_1689_;
}
}
LEAN_EXPORT uint8_t lp_M157Amounts_List_any___at___00M157_reply_spec__0(lean_object* v_x_1690_){
_start:
{
if (lean_obj_tag(v_x_1690_) == 0)
{
uint8_t v___x_1691_; 
v___x_1691_ = 0;
return v___x_1691_;
}
else
{
lean_object* v_head_1692_; lean_object* v_how_1693_; 
v_head_1692_ = lean_ctor_get(v_x_1690_, 0);
v_how_1693_ = lean_ctor_get(v_head_1692_, 0);
if (lean_obj_tag(v_how_1693_) == 0)
{
lean_object* v_tail_1694_; 
v_tail_1694_ = lean_ctor_get(v_x_1690_, 1);
v_x_1690_ = v_tail_1694_;
goto _start;
}
else
{
uint8_t v___x_1696_; 
v___x_1696_ = 1;
return v___x_1696_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_List_any___at___00M157_reply_spec__0___boxed(lean_object* v_x_1697_){
_start:
{
uint8_t v_res_1698_; lean_object* v_r_1699_; 
v_res_1698_ = lp_M157Amounts_List_any___at___00M157_reply_spec__0(v_x_1697_);
lean_dec(v_x_1697_);
v_r_1699_ = lean_box(v_res_1698_);
return v_r_1699_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3_spec__4(lean_object* v_x_1700_, lean_object* v_x_1701_){
_start:
{
lean_object* v_zero_1702_; uint8_t v_isZero_1703_; 
v_zero_1702_ = lean_unsigned_to_nat(0u);
v_isZero_1703_ = lean_nat_dec_eq(v_x_1700_, v_zero_1702_);
if (v_isZero_1703_ == 1)
{
lean_object* v___x_1704_; 
lean_dec_ref(v_x_1701_);
v___x_1704_ = lean_box(0);
return v___x_1704_;
}
else
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
v___x_1705_ = ((lean_object*)(lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_ending_spec__0_spec__0_spec__1___closed__1));
v___x_1706_ = lean_unsigned_to_nat(2u);
v___x_1707_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v_x_1701_, v___x_1705_, v___x_1706_, v___x_1706_);
if (lean_obj_tag(v___x_1707_) == 0)
{
lean_object* v___x_1708_; 
v___x_1708_ = lean_box(0);
return v___x_1708_;
}
else
{
lean_object* v_val_1709_; lean_object* v___x_1710_; lean_object* v_one_1711_; lean_object* v_n_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; 
v_val_1709_ = lean_ctor_get(v___x_1707_, 0);
lean_inc(v_val_1709_);
lean_dec_ref_known(v___x_1707_, 1);
v___x_1710_ = l_Lean_instInhabitedExpr;
v_one_1711_ = lean_unsigned_to_nat(1u);
v_n_1712_ = lean_nat_sub(v_x_1700_, v_one_1711_);
v___x_1713_ = lean_array_get_borrowed(v___x_1710_, v_val_1709_, v_zero_1702_);
lean_inc(v___x_1713_);
v___x_1714_ = lp_KicsLean_Cleap_Bridge_NegShow_Decode_List___at___00Cleap_Bridge_NegShow_Decode_Cleap_Bridge_AbsCases_CertX_spec__0(v_n_1712_, v___x_1713_);
if (lean_obj_tag(v___x_1714_) == 0)
{
lean_object* v___x_1715_; 
lean_dec(v_n_1712_);
lean_dec(v_val_1709_);
v___x_1715_ = lean_box(0);
return v___x_1715_;
}
else
{
lean_object* v_val_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; 
v_val_1716_ = lean_ctor_get(v___x_1714_, 0);
lean_inc(v_val_1716_);
lean_dec_ref_known(v___x_1714_, 1);
v___x_1717_ = lean_array_get(v___x_1710_, v_val_1709_, v_one_1711_);
lean_dec(v_val_1709_);
v___x_1718_ = lp_KicsLean_Cleap_Bridge_NegShow_Decode_Int(v_n_1712_, v___x_1717_);
lean_dec(v_n_1712_);
if (lean_obj_tag(v___x_1718_) == 0)
{
lean_object* v___x_1719_; 
lean_dec(v_val_1716_);
v___x_1719_ = lean_box(0);
return v___x_1719_;
}
else
{
lean_object* v_val_1720_; lean_object* v___x_1722_; uint8_t v_isShared_1723_; uint8_t v_isSharedCheck_1728_; 
v_val_1720_ = lean_ctor_get(v___x_1718_, 0);
v_isSharedCheck_1728_ = !lean_is_exclusive(v___x_1718_);
if (v_isSharedCheck_1728_ == 0)
{
v___x_1722_ = v___x_1718_;
v_isShared_1723_ = v_isSharedCheck_1728_;
goto v_resetjp_1721_;
}
else
{
lean_inc(v_val_1720_);
lean_dec(v___x_1718_);
v___x_1722_ = lean_box(0);
v_isShared_1723_ = v_isSharedCheck_1728_;
goto v_resetjp_1721_;
}
v_resetjp_1721_:
{
lean_object* v___x_1724_; lean_object* v___x_1726_; 
v___x_1724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1724_, 0, v_val_1716_);
lean_ctor_set(v___x_1724_, 1, v_val_1720_);
if (v_isShared_1723_ == 0)
{
lean_ctor_set(v___x_1722_, 0, v___x_1724_);
v___x_1726_ = v___x_1722_;
goto v_reusejp_1725_;
}
else
{
lean_object* v_reuseFailAlloc_1727_; 
v_reuseFailAlloc_1727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1727_, 0, v___x_1724_);
v___x_1726_ = v_reuseFailAlloc_1727_;
goto v_reusejp_1725_;
}
v_reusejp_1725_:
{
return v___x_1726_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3_spec__4___boxed(lean_object* v_x_1729_, lean_object* v_x_1730_){
_start:
{
lean_object* v_res_1731_; 
v_res_1731_ = lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3_spec__4(v_x_1729_, v_x_1730_);
lean_dec(v_x_1729_);
return v_res_1731_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3(lean_object* v_x_1734_, lean_object* v_x_1735_){
_start:
{
lean_object* v_zero_1736_; uint8_t v_isZero_1737_; 
v_zero_1736_ = lean_unsigned_to_nat(0u);
v_isZero_1737_ = lean_nat_dec_eq(v_x_1734_, v_zero_1736_);
if (v_isZero_1737_ == 1)
{
lean_object* v___x_1738_; 
lean_dec_ref(v_x_1735_);
v___x_1738_ = lean_box(0);
return v___x_1738_;
}
else
{
lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; 
v___x_1739_ = ((lean_object*)(lp_M157Amounts_M157_atBound___closed__7));
v___x_1740_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v_x_1735_);
v___x_1741_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v_x_1735_, v___x_1739_, v___x_1740_, v_zero_1736_);
if (lean_obj_tag(v___x_1741_) == 0)
{
lean_object* v___x_1742_; lean_object* v___x_1743_; 
v___x_1742_ = ((lean_object*)(lp_M157Amounts_M157_claim___closed__21));
v___x_1743_ = lp_KicsLean_Cleap_Bridge_NegShow_fieldsOf(v_x_1735_, v___x_1742_, v___x_1740_, v___x_1740_);
if (lean_obj_tag(v___x_1743_) == 0)
{
lean_object* v___x_1744_; 
v___x_1744_ = lean_box(0);
return v___x_1744_;
}
else
{
lean_object* v_val_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1757_; 
v_val_1745_ = lean_ctor_get(v___x_1743_, 0);
v_isSharedCheck_1757_ = !lean_is_exclusive(v___x_1743_);
if (v_isSharedCheck_1757_ == 0)
{
v___x_1747_ = v___x_1743_;
v_isShared_1748_ = v_isSharedCheck_1757_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_val_1745_);
lean_dec(v___x_1743_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1757_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1749_; lean_object* v_n_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; 
v___x_1749_ = l_Lean_instInhabitedExpr;
v_n_1750_ = lean_nat_sub(v_x_1734_, v___x_1740_);
v___x_1751_ = lean_array_get(v___x_1749_, v_val_1745_, v_zero_1736_);
lean_dec(v_val_1745_);
v___x_1752_ = lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Prod___at___00Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3_spec__4(v_n_1750_, v___x_1751_);
lean_dec(v_n_1750_);
if (lean_obj_tag(v___x_1752_) == 0)
{
lean_object* v___x_1753_; 
lean_del_object(v___x_1747_);
v___x_1753_ = lean_box(0);
return v___x_1753_;
}
else
{
lean_object* v___x_1755_; 
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 0, v___x_1752_);
v___x_1755_ = v___x_1747_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1752_);
v___x_1755_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
return v___x_1755_;
}
}
}
}
}
else
{
lean_object* v___x_1758_; 
lean_dec_ref_known(v___x_1741_, 1);
lean_dec_ref(v_x_1735_);
v___x_1758_ = ((lean_object*)(lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3___closed__0));
return v___x_1758_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3___boxed(lean_object* v_x_1759_, lean_object* v_x_1760_){
_start:
{
lean_object* v_res_1761_; 
v_res_1761_ = lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3(v_x_1759_, v_x_1760_);
lean_dec(v_x_1759_);
return v_res_1761_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3(lean_object* v_e_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_){
_start:
{
lean_object* v___x_1768_; uint8_t v_transparency_1769_; uint8_t v___x_1770_; lean_object* v___x_1771_; lean_object* v___y_1773_; uint8_t v___x_1800_; 
v___x_1768_ = l_Lean_Meta_Context_config(v_a_1763_);
v_transparency_1769_ = lean_ctor_get_uint8(v___x_1768_, 9);
lean_dec_ref(v___x_1768_);
v___x_1770_ = 0;
v___x_1771_ = lean_unsigned_to_nat(100000u);
v___x_1800_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1769_, v___x_1770_);
if (v___x_1800_ == 0)
{
lean_object* v_keyedConfig_1801_; uint8_t v_trackZetaDelta_1802_; lean_object* v_zetaDeltaSet_1803_; lean_object* v_lctx_1804_; lean_object* v_localInstances_1805_; lean_object* v_defEqCtx_x3f_1806_; lean_object* v_synthPendingDepth_1807_; lean_object* v_customCanUnfoldPredicate_x3f_1808_; uint8_t v_univApprox_1809_; uint8_t v_inTypeClassResolution_1810_; uint8_t v_cacheInferType_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; 
v_keyedConfig_1801_ = lean_ctor_get(v_a_1763_, 0);
v_trackZetaDelta_1802_ = lean_ctor_get_uint8(v_a_1763_, sizeof(void*)*7);
v_zetaDeltaSet_1803_ = lean_ctor_get(v_a_1763_, 1);
v_lctx_1804_ = lean_ctor_get(v_a_1763_, 2);
v_localInstances_1805_ = lean_ctor_get(v_a_1763_, 3);
v_defEqCtx_x3f_1806_ = lean_ctor_get(v_a_1763_, 4);
v_synthPendingDepth_1807_ = lean_ctor_get(v_a_1763_, 5);
v_customCanUnfoldPredicate_x3f_1808_ = lean_ctor_get(v_a_1763_, 6);
v_univApprox_1809_ = lean_ctor_get_uint8(v_a_1763_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1810_ = lean_ctor_get_uint8(v_a_1763_, sizeof(void*)*7 + 2);
v_cacheInferType_1811_ = lean_ctor_get_uint8(v_a_1763_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1801_);
v___x_1812_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1770_, v_keyedConfig_1801_);
lean_inc(v_customCanUnfoldPredicate_x3f_1808_);
lean_inc(v_synthPendingDepth_1807_);
lean_inc(v_defEqCtx_x3f_1806_);
lean_inc_ref(v_localInstances_1805_);
lean_inc_ref(v_lctx_1804_);
lean_inc(v_zetaDeltaSet_1803_);
v___x_1813_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1813_, 0, v___x_1812_);
lean_ctor_set(v___x_1813_, 1, v_zetaDeltaSet_1803_);
lean_ctor_set(v___x_1813_, 2, v_lctx_1804_);
lean_ctor_set(v___x_1813_, 3, v_localInstances_1805_);
lean_ctor_set(v___x_1813_, 4, v_defEqCtx_x3f_1806_);
lean_ctor_set(v___x_1813_, 5, v_synthPendingDepth_1807_);
lean_ctor_set(v___x_1813_, 6, v_customCanUnfoldPredicate_x3f_1808_);
lean_ctor_set_uint8(v___x_1813_, sizeof(void*)*7, v_trackZetaDelta_1802_);
lean_ctor_set_uint8(v___x_1813_, sizeof(void*)*7 + 1, v_univApprox_1809_);
lean_ctor_set_uint8(v___x_1813_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1810_);
lean_ctor_set_uint8(v___x_1813_, sizeof(void*)*7 + 3, v_cacheInferType_1811_);
v___x_1814_ = lp_KicsLean_Cleap_Bridge_NegShow_normal(v___x_1771_, v_e_1762_, v___x_1813_, v_a_1764_, v_a_1765_, v_a_1766_);
lean_dec_ref_known(v___x_1813_, 7);
v___y_1773_ = v___x_1814_;
goto v___jp_1772_;
}
else
{
lean_object* v___x_1815_; 
v___x_1815_ = lp_KicsLean_Cleap_Bridge_NegShow_normal(v___x_1771_, v_e_1762_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_);
v___y_1773_ = v___x_1815_;
goto v___jp_1772_;
}
v___jp_1772_:
{
if (lean_obj_tag(v___y_1773_) == 0)
{
lean_object* v_a_1774_; lean_object* v___x_1776_; uint8_t v_isShared_1777_; uint8_t v_isSharedCheck_1782_; 
v_a_1774_ = lean_ctor_get(v___y_1773_, 0);
v_isSharedCheck_1782_ = !lean_is_exclusive(v___y_1773_);
if (v_isSharedCheck_1782_ == 0)
{
v___x_1776_ = v___y_1773_;
v_isShared_1777_ = v_isSharedCheck_1782_;
goto v_resetjp_1775_;
}
else
{
lean_inc(v_a_1774_);
lean_dec(v___y_1773_);
v___x_1776_ = lean_box(0);
v_isShared_1777_ = v_isSharedCheck_1782_;
goto v_resetjp_1775_;
}
v_resetjp_1775_:
{
lean_object* v___x_1778_; lean_object* v___x_1780_; 
v___x_1778_ = lp_M157Amounts_Cleap_Bridge_NegShow_Decode_Option___at___00Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3_spec__3(v___x_1771_, v_a_1774_);
if (v_isShared_1777_ == 0)
{
lean_ctor_set(v___x_1776_, 0, v___x_1778_);
v___x_1780_ = v___x_1776_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v___x_1778_);
v___x_1780_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
return v___x_1780_;
}
}
}
else
{
lean_object* v_a_1783_; lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1799_; 
v_a_1783_ = lean_ctor_get(v___y_1773_, 0);
v_isSharedCheck_1799_ = !lean_is_exclusive(v___y_1773_);
if (v_isSharedCheck_1799_ == 0)
{
v___x_1785_ = v___y_1773_;
v_isShared_1786_ = v_isSharedCheck_1799_;
goto v_resetjp_1784_;
}
else
{
lean_inc(v_a_1783_);
lean_dec(v___y_1773_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1799_;
goto v_resetjp_1784_;
}
v_resetjp_1784_:
{
uint8_t v___x_1787_; 
v___x_1787_ = l_Lean_Exception_isInterrupt(v_a_1783_);
if (v___x_1787_ == 0)
{
uint8_t v___x_1788_; 
lean_inc(v_a_1783_);
v___x_1788_ = l_Lean_Exception_isRuntime(v_a_1783_);
if (v___x_1788_ == 0)
{
lean_object* v___x_1789_; lean_object* v___x_1791_; 
lean_dec(v_a_1783_);
v___x_1789_ = lean_box(0);
if (v_isShared_1786_ == 0)
{
lean_ctor_set_tag(v___x_1785_, 0);
lean_ctor_set(v___x_1785_, 0, v___x_1789_);
v___x_1791_ = v___x_1785_;
goto v_reusejp_1790_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v___x_1789_);
v___x_1791_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1790_;
}
v_reusejp_1790_:
{
return v___x_1791_;
}
}
else
{
lean_object* v___x_1794_; 
if (v_isShared_1786_ == 0)
{
v___x_1794_ = v___x_1785_;
goto v_reusejp_1793_;
}
else
{
lean_object* v_reuseFailAlloc_1795_; 
v_reuseFailAlloc_1795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1795_, 0, v_a_1783_);
v___x_1794_ = v_reuseFailAlloc_1795_;
goto v_reusejp_1793_;
}
v_reusejp_1793_:
{
return v___x_1794_;
}
}
}
else
{
lean_object* v___x_1797_; 
if (v_isShared_1786_ == 0)
{
v___x_1797_ = v___x_1785_;
goto v_reusejp_1796_;
}
else
{
lean_object* v_reuseFailAlloc_1798_; 
v_reuseFailAlloc_1798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1798_, 0, v_a_1783_);
v___x_1797_ = v_reuseFailAlloc_1798_;
goto v_reusejp_1796_;
}
v_reusejp_1796_:
{
return v___x_1797_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3___boxed(lean_object* v_e_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3(v_e_1816_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_);
lean_dec(v_a_1820_);
lean_dec_ref(v_a_1819_);
lean_dec(v_a_1818_);
lean_dec_ref(v_a_1817_);
return v_res_1822_;
}
}
static lean_object* _init_lp_M157Amounts_M157_reply___closed__6(void){
_start:
{
lean_object* v___x_1835_; lean_object* v___x_1836_; 
v___x_1835_ = ((lean_object*)(lp_M157Amounts_M157_reply___closed__5));
v___x_1836_ = l_Lean_stringToMessageData(v___x_1835_);
return v___x_1836_;
}
}
static lean_object* _init_lp_M157Amounts_M157_reply___closed__10(void){
_start:
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
v___x_1844_ = ((lean_object*)(lp_M157Amounts_M157_reply___closed__9));
v___x_1845_ = l_Lean_stringToMessageData(v___x_1844_);
return v___x_1845_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_reply(lean_object* v_a_1846_, lean_object* v_a_1847_, lean_object* v_a_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_){
_start:
{
uint8_t v_isValue_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; 
v_isValue_1852_ = lean_ctor_get_uint8(v_a_1846_, sizeof(void*)*5);
v___x_1853_ = lp_M157Amounts_M157_equal;
lean_inc_ref(v_a_1846_);
v___x_1854_ = lean_alloc_closure((void*)(lp_KicsLean_Cleap_Bridge_NegFind_direct___boxed), 7, 2);
lean_closure_set(v___x_1854_, 0, v_a_1846_);
lean_closure_set(v___x_1854_, 1, v___x_1853_);
v___x_1855_ = lp_KicsLean_Cleap_Bridge_NegFind_limited___redArg(v___x_1854_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
if (lean_obj_tag(v___x_1855_) == 0)
{
lean_object* v_a_1856_; lean_object* v___x_1858_; uint8_t v_isShared_1859_; uint8_t v_isSharedCheck_2039_; 
v_a_1856_ = lean_ctor_get(v___x_1855_, 0);
v_isSharedCheck_2039_ = !lean_is_exclusive(v___x_1855_);
if (v_isSharedCheck_2039_ == 0)
{
v___x_1858_ = v___x_1855_;
v_isShared_1859_ = v_isSharedCheck_2039_;
goto v_resetjp_1857_;
}
else
{
lean_inc(v_a_1856_);
lean_dec(v___x_1855_);
v___x_1858_ = lean_box(0);
v_isShared_1859_ = v_isSharedCheck_2039_;
goto v_resetjp_1857_;
}
v_resetjp_1857_:
{
if (lean_obj_tag(v_a_1856_) == 0)
{
lean_object* v_a_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; uint8_t v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1868_; 
lean_dec_ref(v_a_1846_);
v_a_1860_ = lean_ctor_get(v_a_1856_, 0);
lean_inc(v_a_1860_);
lean_dec_ref_known(v_a_1856_, 1);
v___x_1861_ = lp_KicsLean_Cleap_Bridge_NegFind_Why_text(v_a_1860_);
lean_dec(v_a_1860_);
v___x_1862_ = lean_unsigned_to_nat(0u);
v___x_1863_ = ((lean_object*)(lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___closed__0));
v___x_1864_ = 0;
v___x_1865_ = lean_box(0);
v___x_1866_ = lean_alloc_ctor(0, 6, 2);
lean_ctor_set(v___x_1866_, 0, v___x_1861_);
lean_ctor_set(v___x_1866_, 1, v___x_1862_);
lean_ctor_set(v___x_1866_, 2, v___x_1863_);
lean_ctor_set(v___x_1866_, 3, v___x_1863_);
lean_ctor_set(v___x_1866_, 4, v___x_1865_);
lean_ctor_set(v___x_1866_, 5, v___x_1862_);
lean_ctor_set_uint8(v___x_1866_, sizeof(void*)*6, v_isValue_1852_);
lean_ctor_set_uint8(v___x_1866_, sizeof(void*)*6 + 1, v___x_1864_);
if (v_isShared_1859_ == 0)
{
lean_ctor_set(v___x_1858_, 0, v___x_1866_);
v___x_1868_ = v___x_1858_;
goto v_reusejp_1867_;
}
else
{
lean_object* v_reuseFailAlloc_1869_; 
v_reuseFailAlloc_1869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1869_, 0, v___x_1866_);
v___x_1868_ = v_reuseFailAlloc_1869_;
goto v_reusejp_1867_;
}
v_reusejp_1867_:
{
return v___x_1868_;
}
}
else
{
lean_object* v_a_1870_; 
v_a_1870_ = lean_ctor_get(v_a_1856_, 0);
lean_inc(v_a_1870_);
lean_dec_ref_known(v_a_1856_, 1);
if (lean_obj_tag(v_a_1870_) == 0)
{
lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; uint8_t v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1878_; 
lean_dec_ref_known(v_a_1870_, 3);
lean_dec_ref(v_a_1846_);
v___x_1871_ = ((lean_object*)(lp_M157Amounts_M157_reply___closed__0));
v___x_1872_ = lean_unsigned_to_nat(0u);
v___x_1873_ = ((lean_object*)(lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___closed__0));
v___x_1874_ = 0;
v___x_1875_ = lean_box(0);
v___x_1876_ = lean_alloc_ctor(0, 6, 2);
lean_ctor_set(v___x_1876_, 0, v___x_1871_);
lean_ctor_set(v___x_1876_, 1, v___x_1872_);
lean_ctor_set(v___x_1876_, 2, v___x_1873_);
lean_ctor_set(v___x_1876_, 3, v___x_1873_);
lean_ctor_set(v___x_1876_, 4, v___x_1875_);
lean_ctor_set(v___x_1876_, 5, v___x_1872_);
lean_ctor_set_uint8(v___x_1876_, sizeof(void*)*6, v_isValue_1852_);
lean_ctor_set_uint8(v___x_1876_, sizeof(void*)*6 + 1, v___x_1874_);
if (v_isShared_1859_ == 0)
{
lean_ctor_set(v___x_1858_, 0, v___x_1876_);
v___x_1878_ = v___x_1858_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v___x_1876_);
v___x_1878_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
return v___x_1878_;
}
}
else
{
lean_object* v_D_1880_; lean_object* v_lines_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; uint8_t v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; 
v_D_1880_ = lean_ctor_get(v_a_1870_, 3);
lean_inc_ref_n(v_D_1880_, 2);
lean_dec_ref_known(v_a_1870_, 4);
v_lines_1881_ = lean_ctor_get(v_D_1880_, 0);
v___x_1882_ = ((lean_object*)(lp_M157Amounts_M157_reply___closed__1));
v___x_1883_ = lean_unsigned_to_nat(0u);
v___x_1884_ = lp_M157Amounts_M157_text(v_D_1880_);
v___x_1885_ = lp_M157Amounts_List_any___at___00M157_reply_spec__0(v_lines_1881_);
v___x_1886_ = ((lean_object*)(lp_M157Amounts_String_Slice_replace___at___00M157_shown_spec__0___redArg___closed__0));
v___x_1887_ = lean_box(0);
lean_inc_ref(v___x_1884_);
v___x_1888_ = lean_alloc_ctor(0, 6, 2);
lean_ctor_set(v___x_1888_, 0, v___x_1882_);
lean_ctor_set(v___x_1888_, 1, v___x_1883_);
lean_ctor_set(v___x_1888_, 2, v___x_1884_);
lean_ctor_set(v___x_1888_, 3, v___x_1886_);
lean_ctor_set(v___x_1888_, 4, v___x_1887_);
lean_ctor_set(v___x_1888_, 5, v___x_1883_);
lean_ctor_set_uint8(v___x_1888_, sizeof(void*)*6, v_isValue_1852_);
lean_ctor_set_uint8(v___x_1888_, sizeof(void*)*6 + 1, v___x_1885_);
if (v_isValue_1852_ == 0)
{
lean_object* v___x_1889_; lean_object* v___x_1890_; 
lean_dec_ref_known(v___x_1888_, 6);
lean_del_object(v___x_1858_);
v___x_1889_ = lean_io_mono_ms_now();
lean_inc_ref(v_a_1846_);
v___x_1890_ = lp_KicsLean_Cleap_Bridge_NegShow_Asked_env(v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
if (lean_obj_tag(v___x_1890_) == 0)
{
lean_object* v_a_1891_; lean_object* v___x_1892_; 
v_a_1891_ = lean_ctor_get(v___x_1890_, 0);
lean_inc(v_a_1891_);
lean_dec_ref_known(v___x_1890_, 1);
v___x_1892_ = lp_KicsLean_Cleap_Bridge_NegShow_Asked_body(v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
if (lean_obj_tag(v___x_1892_) == 0)
{
lean_object* v_a_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; 
v_a_1893_ = lean_ctor_get(v___x_1892_, 0);
lean_inc(v_a_1893_);
lean_dec_ref_known(v___x_1892_, 1);
v___x_1894_ = lp_KicsLean_Cleap_Bridge_NegFind_instToExprDerivation_toExpr(v_D_1880_);
v___x_1895_ = ((lean_object*)(lp_M157Amounts_M157_reply___closed__2));
v___x_1896_ = lean_unsigned_to_nat(1u);
v___x_1897_ = lean_mk_empty_array_with_capacity(v___x_1896_);
lean_inc(v_a_1891_);
lean_inc_ref(v___x_1897_);
v___x_1898_ = lean_array_push(v___x_1897_, v_a_1891_);
v___x_1899_ = l_Lean_Meta_mkAppM(v___x_1895_, v___x_1898_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
if (lean_obj_tag(v___x_1899_) == 0)
{
lean_object* v_a_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; 
v_a_1900_ = lean_ctor_get(v___x_1899_, 0);
lean_inc(v_a_1900_);
lean_dec_ref_known(v___x_1899_, 1);
v___x_1901_ = ((lean_object*)(lp_M157Amounts_M157_reply___closed__4));
lean_inc_ref(v___x_1897_);
v___x_1902_ = lean_array_push(v___x_1897_, v_a_1900_);
v___x_1903_ = l_Lean_Meta_mkAppM(v___x_1901_, v___x_1902_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
if (lean_obj_tag(v___x_1903_) == 0)
{
lean_object* v_a_1904_; lean_object* v___x_1905_; 
v_a_1904_ = lean_ctor_get(v___x_1903_, 0);
lean_inc(v_a_1904_);
lean_dec_ref_known(v___x_1903_, 1);
v___x_1905_ = lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__1(v_a_1904_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
if (lean_obj_tag(v___x_1905_) == 0)
{
lean_object* v_a_1906_; 
v_a_1906_ = lean_ctor_get(v___x_1905_, 0);
lean_inc(v_a_1906_);
lean_dec_ref_known(v___x_1905_, 1);
if (lean_obj_tag(v_a_1906_) == 0)
{
lean_object* v___x_1907_; lean_object* v___x_1908_; 
lean_dec_ref(v___x_1897_);
lean_dec_ref(v___x_1894_);
lean_dec(v_a_1893_);
lean_dec(v_a_1891_);
lean_dec(v___x_1889_);
lean_dec_ref(v___x_1884_);
v___x_1907_ = lean_obj_once(&lp_M157Amounts_M157_reply___closed__6, &lp_M157Amounts_M157_reply___closed__6_once, _init_lp_M157Amounts_M157_reply___closed__6);
v___x_1908_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_importedRelevantConstants_spec__0_spec__0_spec__1_spec__10_spec__12_spec__14___redArg(v___x_1907_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
return v___x_1908_;
}
else
{
lean_object* v_val_1909_; lean_object* v_weighted_1911_; lean_object* v___y_1912_; lean_object* v___y_1913_; lean_object* v___y_1914_; lean_object* v___y_1915_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; 
v_val_1909_ = lean_ctor_get(v_a_1906_, 0);
lean_inc(v_val_1909_);
lean_dec_ref_known(v_a_1906_, 1);
v___x_1937_ = ((lean_object*)(lp_M157Amounts_M157_reply___closed__8));
v___x_1938_ = lean_unsigned_to_nat(3u);
v___x_1939_ = lean_mk_empty_array_with_capacity(v___x_1938_);
lean_inc(v_a_1891_);
v___x_1940_ = lean_array_push(v___x_1939_, v_a_1891_);
lean_inc(v_a_1893_);
v___x_1941_ = lean_array_push(v___x_1940_, v_a_1893_);
lean_inc_ref(v___x_1894_);
v___x_1942_ = lean_array_push(v___x_1941_, v___x_1894_);
v___x_1943_ = l_Lean_Meta_mkAppM(v___x_1937_, v___x_1942_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
if (lean_obj_tag(v___x_1943_) == 0)
{
lean_object* v_a_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; 
v_a_1944_ = lean_ctor_get(v___x_1943_, 0);
lean_inc_n(v_a_1944_, 2);
lean_dec_ref_known(v___x_1943_, 1);
v___x_1945_ = ((lean_object*)(lp_M157Amounts_M157_ending___closed__3));
v___x_1946_ = lean_array_push(v___x_1897_, v_a_1944_);
v___x_1947_ = l_Lean_Meta_mkAppM(v___x_1945_, v___x_1946_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
if (lean_obj_tag(v___x_1947_) == 0)
{
lean_object* v_a_1948_; lean_object* v___x_1949_; 
v_a_1948_ = lean_ctor_get(v___x_1947_, 0);
lean_inc(v_a_1948_);
lean_dec_ref_known(v___x_1947_, 1);
v___x_1949_ = lp_M157Amounts_Cleap_Bridge_NegFind_read_x3f___at___00M157_reply_spec__3(v_a_1948_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
if (lean_obj_tag(v___x_1949_) == 0)
{
lean_object* v_a_1950_; 
v_a_1950_ = lean_ctor_get(v___x_1949_, 0);
lean_inc(v_a_1950_);
lean_dec_ref_known(v___x_1949_, 1);
if (lean_obj_tag(v_a_1950_) == 0)
{
lean_object* v___x_1951_; lean_object* v___x_1952_; 
lean_dec(v_a_1944_);
lean_dec(v_val_1909_);
lean_dec_ref(v___x_1894_);
lean_dec(v_a_1893_);
lean_dec(v_a_1891_);
lean_dec(v___x_1889_);
lean_dec_ref(v___x_1884_);
v___x_1951_ = lean_obj_once(&lp_M157Amounts_M157_reply___closed__10, &lp_M157Amounts_M157_reply___closed__10_once, _init_lp_M157Amounts_M157_reply___closed__10);
v___x_1952_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_importedRelevantConstants_spec__0_spec__0_spec__1_spec__10_spec__12_spec__14___redArg(v___x_1951_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
return v___x_1952_;
}
else
{
lean_object* v_val_1953_; 
v_val_1953_ = lean_ctor_get(v_a_1950_, 0);
lean_inc(v_val_1953_);
lean_dec_ref_known(v_a_1950_, 1);
if (lean_obj_tag(v_val_1953_) == 0)
{
lean_object* v___x_1954_; 
v___x_1954_ = lp_M157Amounts_M157_shown(v_a_1944_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
if (lean_obj_tag(v___x_1954_) == 0)
{
lean_object* v_a_1955_; 
v_a_1955_ = lean_ctor_get(v___x_1954_, 0);
lean_inc(v_a_1955_);
lean_dec_ref_known(v___x_1954_, 1);
v_weighted_1911_ = v_a_1955_;
v___y_1912_ = v_a_1847_;
v___y_1913_ = v_a_1848_;
v___y_1914_ = v_a_1849_;
v___y_1915_ = v_a_1850_;
goto v___jp_1910_;
}
else
{
lean_object* v_a_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_1963_; 
lean_dec(v_val_1909_);
lean_dec_ref(v___x_1894_);
lean_dec(v_a_1893_);
lean_dec(v_a_1891_);
lean_dec(v___x_1889_);
lean_dec_ref(v___x_1884_);
v_a_1956_ = lean_ctor_get(v___x_1954_, 0);
v_isSharedCheck_1963_ = !lean_is_exclusive(v___x_1954_);
if (v_isSharedCheck_1963_ == 0)
{
v___x_1958_ = v___x_1954_;
v_isShared_1959_ = v_isSharedCheck_1963_;
goto v_resetjp_1957_;
}
else
{
lean_inc(v_a_1956_);
lean_dec(v___x_1954_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_1963_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v___x_1961_; 
if (v_isShared_1959_ == 0)
{
v___x_1961_ = v___x_1958_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v_a_1956_);
v___x_1961_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
return v___x_1961_;
}
}
}
}
else
{
lean_object* v_val_1964_; lean_object* v_fst_1965_; lean_object* v_snd_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; 
lean_dec(v_a_1944_);
v_val_1964_ = lean_ctor_get(v_val_1953_, 0);
lean_inc(v_val_1964_);
lean_dec_ref_known(v_val_1953_, 1);
v_fst_1965_ = lean_ctor_get(v_val_1964_, 0);
lean_inc(v_fst_1965_);
v_snd_1966_ = lean_ctor_get(v_val_1964_, 1);
lean_inc(v_snd_1966_);
lean_dec(v_val_1964_);
v___x_1967_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_omegaImpl_spec__6(v_fst_1965_);
lean_dec(v_fst_1965_);
v___x_1968_ = ((lean_object*)(lp_M157Amounts_List_mapTR_loop___at___00M157_text_spec__0___closed__0));
v___x_1969_ = lean_string_append(v___x_1967_, v___x_1968_);
v___x_1970_ = l_Int_repr(v_snd_1966_);
lean_dec(v_snd_1966_);
v___x_1971_ = lean_string_append(v___x_1969_, v___x_1970_);
lean_dec_ref(v___x_1970_);
v_weighted_1911_ = v___x_1971_;
v___y_1912_ = v_a_1847_;
v___y_1913_ = v_a_1848_;
v___y_1914_ = v_a_1849_;
v___y_1915_ = v_a_1850_;
goto v___jp_1910_;
}
}
}
else
{
lean_object* v_a_1972_; lean_object* v___x_1974_; uint8_t v_isShared_1975_; uint8_t v_isSharedCheck_1979_; 
lean_dec(v_a_1944_);
lean_dec(v_val_1909_);
lean_dec_ref(v___x_1894_);
lean_dec(v_a_1893_);
lean_dec(v_a_1891_);
lean_dec(v___x_1889_);
lean_dec_ref(v___x_1884_);
v_a_1972_ = lean_ctor_get(v___x_1949_, 0);
v_isSharedCheck_1979_ = !lean_is_exclusive(v___x_1949_);
if (v_isSharedCheck_1979_ == 0)
{
v___x_1974_ = v___x_1949_;
v_isShared_1975_ = v_isSharedCheck_1979_;
goto v_resetjp_1973_;
}
else
{
lean_inc(v_a_1972_);
lean_dec(v___x_1949_);
v___x_1974_ = lean_box(0);
v_isShared_1975_ = v_isSharedCheck_1979_;
goto v_resetjp_1973_;
}
v_resetjp_1973_:
{
lean_object* v___x_1977_; 
if (v_isShared_1975_ == 0)
{
v___x_1977_ = v___x_1974_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v_a_1972_);
v___x_1977_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
return v___x_1977_;
}
}
}
}
else
{
lean_object* v_a_1980_; lean_object* v___x_1982_; uint8_t v_isShared_1983_; uint8_t v_isSharedCheck_1987_; 
lean_dec(v_a_1944_);
lean_dec(v_val_1909_);
lean_dec_ref(v___x_1894_);
lean_dec(v_a_1893_);
lean_dec(v_a_1891_);
lean_dec(v___x_1889_);
lean_dec_ref(v___x_1884_);
v_a_1980_ = lean_ctor_get(v___x_1947_, 0);
v_isSharedCheck_1987_ = !lean_is_exclusive(v___x_1947_);
if (v_isSharedCheck_1987_ == 0)
{
v___x_1982_ = v___x_1947_;
v_isShared_1983_ = v_isSharedCheck_1987_;
goto v_resetjp_1981_;
}
else
{
lean_inc(v_a_1980_);
lean_dec(v___x_1947_);
v___x_1982_ = lean_box(0);
v_isShared_1983_ = v_isSharedCheck_1987_;
goto v_resetjp_1981_;
}
v_resetjp_1981_:
{
lean_object* v___x_1985_; 
if (v_isShared_1983_ == 0)
{
v___x_1985_ = v___x_1982_;
goto v_reusejp_1984_;
}
else
{
lean_object* v_reuseFailAlloc_1986_; 
v_reuseFailAlloc_1986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1986_, 0, v_a_1980_);
v___x_1985_ = v_reuseFailAlloc_1986_;
goto v_reusejp_1984_;
}
v_reusejp_1984_:
{
return v___x_1985_;
}
}
}
}
else
{
lean_object* v_a_1988_; lean_object* v___x_1990_; uint8_t v_isShared_1991_; uint8_t v_isSharedCheck_1995_; 
lean_dec(v_val_1909_);
lean_dec_ref(v___x_1897_);
lean_dec_ref(v___x_1894_);
lean_dec(v_a_1893_);
lean_dec(v_a_1891_);
lean_dec(v___x_1889_);
lean_dec_ref(v___x_1884_);
v_a_1988_ = lean_ctor_get(v___x_1943_, 0);
v_isSharedCheck_1995_ = !lean_is_exclusive(v___x_1943_);
if (v_isSharedCheck_1995_ == 0)
{
v___x_1990_ = v___x_1943_;
v_isShared_1991_ = v_isSharedCheck_1995_;
goto v_resetjp_1989_;
}
else
{
lean_inc(v_a_1988_);
lean_dec(v___x_1943_);
v___x_1990_ = lean_box(0);
v_isShared_1991_ = v_isSharedCheck_1995_;
goto v_resetjp_1989_;
}
v_resetjp_1989_:
{
lean_object* v___x_1993_; 
if (v_isShared_1991_ == 0)
{
v___x_1993_ = v___x_1990_;
goto v_reusejp_1992_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v_a_1988_);
v___x_1993_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1992_;
}
v_reusejp_1992_:
{
return v___x_1993_;
}
}
}
v___jp_1910_:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; 
lean_inc(v_val_1909_);
v___x_1916_ = l_List_range(v_val_1909_);
v___x_1917_ = lp_M157Amounts_List_mapM_loop___at___00M157_reply_spec__2(v_a_1891_, v_a_1893_, v___x_1894_, v___x_1916_, v___x_1887_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_);
if (lean_obj_tag(v___x_1917_) == 0)
{
lean_object* v_a_1918_; lean_object* v___x_1920_; uint8_t v_isShared_1921_; uint8_t v_isSharedCheck_1928_; 
v_a_1918_ = lean_ctor_get(v___x_1917_, 0);
v_isSharedCheck_1928_ = !lean_is_exclusive(v___x_1917_);
if (v_isSharedCheck_1928_ == 0)
{
v___x_1920_ = v___x_1917_;
v_isShared_1921_ = v_isSharedCheck_1928_;
goto v_resetjp_1919_;
}
else
{
lean_inc(v_a_1918_);
lean_dec(v___x_1917_);
v___x_1920_ = lean_box(0);
v_isShared_1921_ = v_isSharedCheck_1928_;
goto v_resetjp_1919_;
}
v_resetjp_1919_:
{
lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1926_; 
v___x_1922_ = lean_io_mono_ms_now();
v___x_1923_ = lean_nat_sub(v___x_1922_, v___x_1889_);
lean_dec(v___x_1889_);
lean_dec(v___x_1922_);
v___x_1924_ = lean_alloc_ctor(0, 6, 2);
lean_ctor_set(v___x_1924_, 0, v___x_1882_);
lean_ctor_set(v___x_1924_, 1, v_val_1909_);
lean_ctor_set(v___x_1924_, 2, v___x_1884_);
lean_ctor_set(v___x_1924_, 3, v_weighted_1911_);
lean_ctor_set(v___x_1924_, 4, v_a_1918_);
lean_ctor_set(v___x_1924_, 5, v___x_1923_);
lean_ctor_set_uint8(v___x_1924_, sizeof(void*)*6, v_isValue_1852_);
lean_ctor_set_uint8(v___x_1924_, sizeof(void*)*6 + 1, v___x_1885_);
if (v_isShared_1921_ == 0)
{
lean_ctor_set(v___x_1920_, 0, v___x_1924_);
v___x_1926_ = v___x_1920_;
goto v_reusejp_1925_;
}
else
{
lean_object* v_reuseFailAlloc_1927_; 
v_reuseFailAlloc_1927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1927_, 0, v___x_1924_);
v___x_1926_ = v_reuseFailAlloc_1927_;
goto v_reusejp_1925_;
}
v_reusejp_1925_:
{
return v___x_1926_;
}
}
}
else
{
lean_object* v_a_1929_; lean_object* v___x_1931_; uint8_t v_isShared_1932_; uint8_t v_isSharedCheck_1936_; 
lean_dec_ref(v_weighted_1911_);
lean_dec(v_val_1909_);
lean_dec(v___x_1889_);
lean_dec_ref(v___x_1884_);
v_a_1929_ = lean_ctor_get(v___x_1917_, 0);
v_isSharedCheck_1936_ = !lean_is_exclusive(v___x_1917_);
if (v_isSharedCheck_1936_ == 0)
{
v___x_1931_ = v___x_1917_;
v_isShared_1932_ = v_isSharedCheck_1936_;
goto v_resetjp_1930_;
}
else
{
lean_inc(v_a_1929_);
lean_dec(v___x_1917_);
v___x_1931_ = lean_box(0);
v_isShared_1932_ = v_isSharedCheck_1936_;
goto v_resetjp_1930_;
}
v_resetjp_1930_:
{
lean_object* v___x_1934_; 
if (v_isShared_1932_ == 0)
{
v___x_1934_ = v___x_1931_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v_a_1929_);
v___x_1934_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
return v___x_1934_;
}
}
}
}
}
}
else
{
lean_object* v_a_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2003_; 
lean_dec_ref(v___x_1897_);
lean_dec_ref(v___x_1894_);
lean_dec(v_a_1893_);
lean_dec(v_a_1891_);
lean_dec(v___x_1889_);
lean_dec_ref(v___x_1884_);
v_a_1996_ = lean_ctor_get(v___x_1905_, 0);
v_isSharedCheck_2003_ = !lean_is_exclusive(v___x_1905_);
if (v_isSharedCheck_2003_ == 0)
{
v___x_1998_ = v___x_1905_;
v_isShared_1999_ = v_isSharedCheck_2003_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_a_1996_);
lean_dec(v___x_1905_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2003_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v___x_2001_; 
if (v_isShared_1999_ == 0)
{
v___x_2001_ = v___x_1998_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v_a_1996_);
v___x_2001_ = v_reuseFailAlloc_2002_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
return v___x_2001_;
}
}
}
}
else
{
lean_object* v_a_2004_; lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2011_; 
lean_dec_ref(v___x_1897_);
lean_dec_ref(v___x_1894_);
lean_dec(v_a_1893_);
lean_dec(v_a_1891_);
lean_dec(v___x_1889_);
lean_dec_ref(v___x_1884_);
v_a_2004_ = lean_ctor_get(v___x_1903_, 0);
v_isSharedCheck_2011_ = !lean_is_exclusive(v___x_1903_);
if (v_isSharedCheck_2011_ == 0)
{
v___x_2006_ = v___x_1903_;
v_isShared_2007_ = v_isSharedCheck_2011_;
goto v_resetjp_2005_;
}
else
{
lean_inc(v_a_2004_);
lean_dec(v___x_1903_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2011_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
lean_object* v___x_2009_; 
if (v_isShared_2007_ == 0)
{
v___x_2009_ = v___x_2006_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2010_; 
v_reuseFailAlloc_2010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2010_, 0, v_a_2004_);
v___x_2009_ = v_reuseFailAlloc_2010_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
return v___x_2009_;
}
}
}
}
else
{
lean_object* v_a_2012_; lean_object* v___x_2014_; uint8_t v_isShared_2015_; uint8_t v_isSharedCheck_2019_; 
lean_dec_ref(v___x_1897_);
lean_dec_ref(v___x_1894_);
lean_dec(v_a_1893_);
lean_dec(v_a_1891_);
lean_dec(v___x_1889_);
lean_dec_ref(v___x_1884_);
v_a_2012_ = lean_ctor_get(v___x_1899_, 0);
v_isSharedCheck_2019_ = !lean_is_exclusive(v___x_1899_);
if (v_isSharedCheck_2019_ == 0)
{
v___x_2014_ = v___x_1899_;
v_isShared_2015_ = v_isSharedCheck_2019_;
goto v_resetjp_2013_;
}
else
{
lean_inc(v_a_2012_);
lean_dec(v___x_1899_);
v___x_2014_ = lean_box(0);
v_isShared_2015_ = v_isSharedCheck_2019_;
goto v_resetjp_2013_;
}
v_resetjp_2013_:
{
lean_object* v___x_2017_; 
if (v_isShared_2015_ == 0)
{
v___x_2017_ = v___x_2014_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_a_2012_);
v___x_2017_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
return v___x_2017_;
}
}
}
}
else
{
lean_object* v_a_2020_; lean_object* v___x_2022_; uint8_t v_isShared_2023_; uint8_t v_isSharedCheck_2027_; 
lean_dec(v_a_1891_);
lean_dec(v___x_1889_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_D_1880_);
v_a_2020_ = lean_ctor_get(v___x_1892_, 0);
v_isSharedCheck_2027_ = !lean_is_exclusive(v___x_1892_);
if (v_isSharedCheck_2027_ == 0)
{
v___x_2022_ = v___x_1892_;
v_isShared_2023_ = v_isSharedCheck_2027_;
goto v_resetjp_2021_;
}
else
{
lean_inc(v_a_2020_);
lean_dec(v___x_1892_);
v___x_2022_ = lean_box(0);
v_isShared_2023_ = v_isSharedCheck_2027_;
goto v_resetjp_2021_;
}
v_resetjp_2021_:
{
lean_object* v___x_2025_; 
if (v_isShared_2023_ == 0)
{
v___x_2025_ = v___x_2022_;
goto v_reusejp_2024_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v_a_2020_);
v___x_2025_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2024_;
}
v_reusejp_2024_:
{
return v___x_2025_;
}
}
}
}
else
{
lean_object* v_a_2028_; lean_object* v___x_2030_; uint8_t v_isShared_2031_; uint8_t v_isSharedCheck_2035_; 
lean_dec(v___x_1889_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_D_1880_);
lean_dec_ref(v_a_1846_);
v_a_2028_ = lean_ctor_get(v___x_1890_, 0);
v_isSharedCheck_2035_ = !lean_is_exclusive(v___x_1890_);
if (v_isSharedCheck_2035_ == 0)
{
v___x_2030_ = v___x_1890_;
v_isShared_2031_ = v_isSharedCheck_2035_;
goto v_resetjp_2029_;
}
else
{
lean_inc(v_a_2028_);
lean_dec(v___x_1890_);
v___x_2030_ = lean_box(0);
v_isShared_2031_ = v_isSharedCheck_2035_;
goto v_resetjp_2029_;
}
v_resetjp_2029_:
{
lean_object* v___x_2033_; 
if (v_isShared_2031_ == 0)
{
v___x_2033_ = v___x_2030_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2034_; 
v_reuseFailAlloc_2034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2034_, 0, v_a_2028_);
v___x_2033_ = v_reuseFailAlloc_2034_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
return v___x_2033_;
}
}
}
}
else
{
lean_object* v___x_2037_; 
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_D_1880_);
lean_dec_ref(v_a_1846_);
if (v_isShared_1859_ == 0)
{
lean_ctor_set(v___x_1858_, 0, v___x_1888_);
v___x_2037_ = v___x_1858_;
goto v_reusejp_2036_;
}
else
{
lean_object* v_reuseFailAlloc_2038_; 
v_reuseFailAlloc_2038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2038_, 0, v___x_1888_);
v___x_2037_ = v_reuseFailAlloc_2038_;
goto v_reusejp_2036_;
}
v_reusejp_2036_:
{
return v___x_2037_;
}
}
}
}
}
}
else
{
lean_object* v_a_2040_; lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2047_; 
lean_dec_ref(v_a_1846_);
v_a_2040_ = lean_ctor_get(v___x_1855_, 0);
v_isSharedCheck_2047_ = !lean_is_exclusive(v___x_1855_);
if (v_isSharedCheck_2047_ == 0)
{
v___x_2042_ = v___x_1855_;
v_isShared_2043_ = v_isSharedCheck_2047_;
goto v_resetjp_2041_;
}
else
{
lean_inc(v_a_2040_);
lean_dec(v___x_1855_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2047_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
lean_object* v___x_2045_; 
if (v_isShared_2043_ == 0)
{
v___x_2045_ = v___x_2042_;
goto v_reusejp_2044_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_a_2040_);
v___x_2045_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2044_;
}
v_reusejp_2044_:
{
return v___x_2045_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts_M157_reply___boxed(lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_, lean_object* v_a_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_){
_start:
{
lean_object* v_res_2054_; 
v_res_2054_ = lp_M157Amounts_M157_reply(v_a_2048_, v_a_2049_, v_a_2050_, v_a_2051_, v_a_2052_);
lean_dec(v_a_2052_);
lean_dec_ref(v_a_2051_);
lean_dec(v_a_2050_);
lean_dec_ref(v_a_2049_);
return v_res_2054_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__0(lean_object* v___x_2088_, lean_object* v_s_2089_){
_start:
{
lean_object* v_header_2090_; lean_object* v_opts_2091_; lean_object* v_currNamespace_2092_; lean_object* v_openDecls_2093_; lean_object* v_levelNames_2094_; lean_object* v_varDecls_2095_; lean_object* v_varUIds_2096_; lean_object* v_includedVars_2097_; lean_object* v_omittedVars_2098_; uint8_t v_isNoncomputable_2099_; uint8_t v_isPublic_2100_; uint8_t v_isMeta_2101_; lean_object* v_attrs_2102_; lean_object* v___x_2104_; uint8_t v_isShared_2105_; uint8_t v_isSharedCheck_2112_; 
v_header_2090_ = lean_ctor_get(v_s_2089_, 0);
v_opts_2091_ = lean_ctor_get(v_s_2089_, 1);
v_currNamespace_2092_ = lean_ctor_get(v_s_2089_, 2);
v_openDecls_2093_ = lean_ctor_get(v_s_2089_, 3);
v_levelNames_2094_ = lean_ctor_get(v_s_2089_, 4);
v_varDecls_2095_ = lean_ctor_get(v_s_2089_, 5);
v_varUIds_2096_ = lean_ctor_get(v_s_2089_, 6);
v_includedVars_2097_ = lean_ctor_get(v_s_2089_, 7);
v_omittedVars_2098_ = lean_ctor_get(v_s_2089_, 8);
v_isNoncomputable_2099_ = lean_ctor_get_uint8(v_s_2089_, sizeof(void*)*10);
v_isPublic_2100_ = lean_ctor_get_uint8(v_s_2089_, sizeof(void*)*10 + 1);
v_isMeta_2101_ = lean_ctor_get_uint8(v_s_2089_, sizeof(void*)*10 + 2);
v_attrs_2102_ = lean_ctor_get(v_s_2089_, 9);
v_isSharedCheck_2112_ = !lean_is_exclusive(v_s_2089_);
if (v_isSharedCheck_2112_ == 0)
{
v___x_2104_ = v_s_2089_;
v_isShared_2105_ = v_isSharedCheck_2112_;
goto v_resetjp_2103_;
}
else
{
lean_inc(v_attrs_2102_);
lean_inc(v_omittedVars_2098_);
lean_inc(v_includedVars_2097_);
lean_inc(v_varUIds_2096_);
lean_inc(v_varDecls_2095_);
lean_inc(v_levelNames_2094_);
lean_inc(v_openDecls_2093_);
lean_inc(v_currNamespace_2092_);
lean_inc(v_opts_2091_);
lean_inc(v_header_2090_);
lean_dec(v_s_2089_);
v___x_2104_ = lean_box(0);
v_isShared_2105_ = v_isSharedCheck_2112_;
goto v_resetjp_2103_;
}
v_resetjp_2103_:
{
lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2110_; 
v___x_2106_ = lp_KicsLean_Cleap_Bridge_NegShow_options(v_opts_2091_);
v___x_2107_ = l_Lean_maxHeartbeats;
v___x_2108_ = l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__2(v___x_2106_, v___x_2107_, v___x_2088_);
if (v_isShared_2105_ == 0)
{
lean_ctor_set(v___x_2104_, 1, v___x_2108_);
v___x_2110_ = v___x_2104_;
goto v_reusejp_2109_;
}
else
{
lean_object* v_reuseFailAlloc_2111_; 
v_reuseFailAlloc_2111_ = lean_alloc_ctor(0, 10, 3);
lean_ctor_set(v_reuseFailAlloc_2111_, 0, v_header_2090_);
lean_ctor_set(v_reuseFailAlloc_2111_, 1, v___x_2108_);
lean_ctor_set(v_reuseFailAlloc_2111_, 2, v_currNamespace_2092_);
lean_ctor_set(v_reuseFailAlloc_2111_, 3, v_openDecls_2093_);
lean_ctor_set(v_reuseFailAlloc_2111_, 4, v_levelNames_2094_);
lean_ctor_set(v_reuseFailAlloc_2111_, 5, v_varDecls_2095_);
lean_ctor_set(v_reuseFailAlloc_2111_, 6, v_varUIds_2096_);
lean_ctor_set(v_reuseFailAlloc_2111_, 7, v_includedVars_2097_);
lean_ctor_set(v_reuseFailAlloc_2111_, 8, v_omittedVars_2098_);
lean_ctor_set(v_reuseFailAlloc_2111_, 9, v_attrs_2102_);
lean_ctor_set_uint8(v_reuseFailAlloc_2111_, sizeof(void*)*10, v_isNoncomputable_2099_);
lean_ctor_set_uint8(v_reuseFailAlloc_2111_, sizeof(void*)*10 + 1, v_isPublic_2100_);
lean_ctor_set_uint8(v_reuseFailAlloc_2111_, sizeof(void*)*10 + 2, v_isMeta_2101_);
v___x_2110_ = v_reuseFailAlloc_2111_;
goto v_reusejp_2109_;
}
v_reusejp_2109_:
{
return v___x_2110_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__1(lean_object* v_e_2113_, lean_object* v___x_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_){
_start:
{
lean_object* v___x_2122_; 
v___x_2122_ = lp_KicsLean_Cleap_Bridge_NegShow_ask(v_e_2113_, v___x_2114_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2118_, v___y_2119_, v___y_2120_);
if (lean_obj_tag(v___x_2122_) == 0)
{
lean_object* v_a_2123_; lean_object* v___x_2124_; 
v_a_2123_ = lean_ctor_get(v___x_2122_, 0);
lean_inc(v_a_2123_);
lean_dec_ref_known(v___x_2122_, 1);
v___x_2124_ = lp_M157Amounts_M157_reply(v_a_2123_, v___y_2117_, v___y_2118_, v___y_2119_, v___y_2120_);
return v___x_2124_;
}
else
{
lean_object* v_a_2125_; lean_object* v___x_2127_; uint8_t v_isShared_2128_; uint8_t v_isSharedCheck_2132_; 
v_a_2125_ = lean_ctor_get(v___x_2122_, 0);
v_isSharedCheck_2132_ = !lean_is_exclusive(v___x_2122_);
if (v_isSharedCheck_2132_ == 0)
{
v___x_2127_ = v___x_2122_;
v_isShared_2128_ = v_isSharedCheck_2132_;
goto v_resetjp_2126_;
}
else
{
lean_inc(v_a_2125_);
lean_dec(v___x_2122_);
v___x_2127_ = lean_box(0);
v_isShared_2128_ = v_isSharedCheck_2132_;
goto v_resetjp_2126_;
}
v_resetjp_2126_:
{
lean_object* v___x_2130_; 
if (v_isShared_2128_ == 0)
{
v___x_2130_ = v___x_2127_;
goto v_reusejp_2129_;
}
else
{
lean_object* v_reuseFailAlloc_2131_; 
v_reuseFailAlloc_2131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2131_, 0, v_a_2125_);
v___x_2130_ = v_reuseFailAlloc_2131_;
goto v_reusejp_2129_;
}
v_reusejp_2129_:
{
return v___x_2130_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__1___boxed(lean_object* v_e_2133_, lean_object* v___x_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_){
_start:
{
lean_object* v_res_2142_; 
v_res_2142_ = lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__1(v_e_2133_, v___x_2134_, v___y_2135_, v___y_2136_, v___y_2137_, v___y_2138_, v___y_2139_, v___y_2140_);
lean_dec(v___y_2140_);
lean_dec_ref(v___y_2139_);
lean_dec(v___y_2138_);
lean_dec_ref(v___y_2137_);
lean_dec(v___y_2136_);
lean_dec_ref(v___y_2135_);
return v_res_2142_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2(lean_object* v_key_2147_, lean_object* v_e_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_){
_start:
{
lean_object* v___x_2152_; lean_object* v_messages_2153_; lean_object* v_a_2155_; lean_object* v___x_2213_; lean_object* v___f_2214_; lean_object* v___x_2215_; 
v___x_2152_ = lean_st_ref_get(v___y_2150_);
v_messages_2153_ = lean_ctor_get(v___x_2152_, 1);
lean_inc_ref(v_messages_2153_);
lean_dec(v___x_2152_);
v___x_2213_ = lp_KicsLean_Cleap_Bridge_NegFind_findCmd;
v___f_2214_ = lean_alloc_closure((void*)(lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__1___boxed), 9, 2);
lean_closure_set(v___f_2214_, 0, v_e_2148_);
lean_closure_set(v___f_2214_, 1, v___x_2213_);
v___x_2215_ = l_Lean_Elab_Command_liftTermElabM___redArg(v___f_2214_, v___y_2149_, v___y_2150_);
if (lean_obj_tag(v___x_2215_) == 0)
{
lean_object* v_a_2216_; lean_object* v___x_2217_; 
v_a_2216_ = lean_ctor_get(v___x_2215_, 0);
lean_inc(v_a_2216_);
lean_dec_ref_known(v___x_2215_, 1);
v___x_2217_ = lp_M157Amounts_M157_instToJsonReply_toJson(v_a_2216_);
v_a_2155_ = v___x_2217_;
goto v___jp_2154_;
}
else
{
lean_object* v_a_2218_; lean_object* v___x_2220_; uint8_t v_isShared_2221_; uint8_t v_isSharedCheck_2236_; 
v_a_2218_ = lean_ctor_get(v___x_2215_, 0);
v_isSharedCheck_2236_ = !lean_is_exclusive(v___x_2215_);
if (v_isSharedCheck_2236_ == 0)
{
v___x_2220_ = v___x_2215_;
v_isShared_2221_ = v_isSharedCheck_2236_;
goto v_resetjp_2219_;
}
else
{
lean_inc(v_a_2218_);
lean_dec(v___x_2215_);
v___x_2220_ = lean_box(0);
v_isShared_2221_ = v_isSharedCheck_2236_;
goto v_resetjp_2219_;
}
v_resetjp_2219_:
{
uint8_t v___x_2222_; 
v___x_2222_ = l_Lean_Exception_isInterrupt(v_a_2218_);
if (v___x_2222_ == 0)
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; 
lean_del_object(v___x_2220_);
v___x_2223_ = l_Lean_Exception_toMessageData(v_a_2218_);
v___x_2224_ = l_Lean_MessageData_toString(v___x_2223_);
v___x_2225_ = ((lean_object*)(lp_M157Amounts_M157_instToJsonReply_toJson___closed__0));
v___x_2226_ = ((lean_object*)(lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__3));
v___x_2227_ = lean_string_append(v___x_2226_, v___x_2224_);
lean_dec_ref(v___x_2224_);
v___x_2228_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2228_, 0, v___x_2227_);
v___x_2229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2229_, 0, v___x_2225_);
lean_ctor_set(v___x_2229_, 1, v___x_2228_);
v___x_2230_ = lean_box(0);
v___x_2231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2231_, 0, v___x_2229_);
lean_ctor_set(v___x_2231_, 1, v___x_2230_);
v___x_2232_ = l_Lean_Json_mkObj(v___x_2231_);
lean_dec_ref_known(v___x_2231_, 2);
v_a_2155_ = v___x_2232_;
goto v___jp_2154_;
}
else
{
lean_object* v___x_2234_; 
lean_dec_ref(v_messages_2153_);
if (v_isShared_2221_ == 0)
{
v___x_2234_ = v___x_2220_;
goto v_reusejp_2233_;
}
else
{
lean_object* v_reuseFailAlloc_2235_; 
v_reuseFailAlloc_2235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2235_, 0, v_a_2218_);
v___x_2234_ = v_reuseFailAlloc_2235_;
goto v_reusejp_2233_;
}
v_reusejp_2233_:
{
return v___x_2234_;
}
}
}
}
v___jp_2154_:
{
lean_object* v___x_2156_; lean_object* v_env_2157_; lean_object* v_scopes_2158_; lean_object* v_usedQuotCtxts_2159_; lean_object* v_nextMacroScope_2160_; lean_object* v_maxRecDepth_2161_; lean_object* v_ngen_2162_; lean_object* v_auxDeclNGen_2163_; lean_object* v_infoState_2164_; lean_object* v_traceState_2165_; lean_object* v_snapshotTasks_2166_; lean_object* v_prevLinterStates_2167_; lean_object* v_codeQualityEntryTasks_2168_; lean_object* v___x_2170_; uint8_t v_isShared_2171_; uint8_t v_isSharedCheck_2211_; 
v___x_2156_ = lean_st_ref_take(v___y_2150_);
v_env_2157_ = lean_ctor_get(v___x_2156_, 0);
v_scopes_2158_ = lean_ctor_get(v___x_2156_, 2);
v_usedQuotCtxts_2159_ = lean_ctor_get(v___x_2156_, 3);
v_nextMacroScope_2160_ = lean_ctor_get(v___x_2156_, 4);
v_maxRecDepth_2161_ = lean_ctor_get(v___x_2156_, 5);
v_ngen_2162_ = lean_ctor_get(v___x_2156_, 6);
v_auxDeclNGen_2163_ = lean_ctor_get(v___x_2156_, 7);
v_infoState_2164_ = lean_ctor_get(v___x_2156_, 8);
v_traceState_2165_ = lean_ctor_get(v___x_2156_, 9);
v_snapshotTasks_2166_ = lean_ctor_get(v___x_2156_, 10);
v_prevLinterStates_2167_ = lean_ctor_get(v___x_2156_, 11);
v_codeQualityEntryTasks_2168_ = lean_ctor_get(v___x_2156_, 12);
v_isSharedCheck_2211_ = !lean_is_exclusive(v___x_2156_);
if (v_isSharedCheck_2211_ == 0)
{
lean_object* v_unused_2212_; 
v_unused_2212_ = lean_ctor_get(v___x_2156_, 1);
lean_dec(v_unused_2212_);
v___x_2170_ = v___x_2156_;
v_isShared_2171_ = v_isSharedCheck_2211_;
goto v_resetjp_2169_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2168_);
lean_inc(v_prevLinterStates_2167_);
lean_inc(v_snapshotTasks_2166_);
lean_inc(v_traceState_2165_);
lean_inc(v_infoState_2164_);
lean_inc(v_auxDeclNGen_2163_);
lean_inc(v_ngen_2162_);
lean_inc(v_maxRecDepth_2161_);
lean_inc(v_nextMacroScope_2160_);
lean_inc(v_usedQuotCtxts_2159_);
lean_inc(v_scopes_2158_);
lean_inc(v_env_2157_);
lean_dec(v___x_2156_);
v___x_2170_ = lean_box(0);
v_isShared_2171_ = v_isSharedCheck_2211_;
goto v_resetjp_2169_;
}
v_resetjp_2169_:
{
lean_object* v___x_2173_; 
if (v_isShared_2171_ == 0)
{
lean_ctor_set(v___x_2170_, 1, v_messages_2153_);
v___x_2173_ = v___x_2170_;
goto v_reusejp_2172_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v_env_2157_);
lean_ctor_set(v_reuseFailAlloc_2210_, 1, v_messages_2153_);
lean_ctor_set(v_reuseFailAlloc_2210_, 2, v_scopes_2158_);
lean_ctor_set(v_reuseFailAlloc_2210_, 3, v_usedQuotCtxts_2159_);
lean_ctor_set(v_reuseFailAlloc_2210_, 4, v_nextMacroScope_2160_);
lean_ctor_set(v_reuseFailAlloc_2210_, 5, v_maxRecDepth_2161_);
lean_ctor_set(v_reuseFailAlloc_2210_, 6, v_ngen_2162_);
lean_ctor_set(v_reuseFailAlloc_2210_, 7, v_auxDeclNGen_2163_);
lean_ctor_set(v_reuseFailAlloc_2210_, 8, v_infoState_2164_);
lean_ctor_set(v_reuseFailAlloc_2210_, 9, v_traceState_2165_);
lean_ctor_set(v_reuseFailAlloc_2210_, 10, v_snapshotTasks_2166_);
lean_ctor_set(v_reuseFailAlloc_2210_, 11, v_prevLinterStates_2167_);
lean_ctor_set(v_reuseFailAlloc_2210_, 12, v_codeQualityEntryTasks_2168_);
v___x_2173_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2172_;
}
v_reusejp_2172_:
{
lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; 
v___x_2174_ = lean_st_ref_put(v___y_2150_, v___x_2173_);
v___x_2175_ = ((lean_object*)(lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__0));
v___x_2176_ = ((lean_object*)(lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__1));
v___x_2177_ = l_Lean_TSyntax_getString(v_key_2147_);
v___x_2178_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2178_, 0, v___x_2177_);
v___x_2179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2179_, 0, v___x_2176_);
lean_ctor_set(v___x_2179_, 1, v___x_2178_);
v___x_2180_ = ((lean_object*)(lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___closed__2));
v___x_2181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2181_, 0, v___x_2180_);
lean_ctor_set(v___x_2181_, 1, v_a_2155_);
v___x_2182_ = lean_box(0);
v___x_2183_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2183_, 0, v___x_2181_);
lean_ctor_set(v___x_2183_, 1, v___x_2182_);
v___x_2184_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2184_, 0, v___x_2179_);
lean_ctor_set(v___x_2184_, 1, v___x_2183_);
v___x_2185_ = l_Lean_Json_mkObj(v___x_2184_);
lean_dec_ref_known(v___x_2184_, 2);
v___x_2186_ = l_Lean_Json_compress(v___x_2185_);
v___x_2187_ = lean_string_append(v___x_2175_, v___x_2186_);
lean_dec_ref(v___x_2186_);
v___x_2188_ = l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(v___x_2187_);
if (lean_obj_tag(v___x_2188_) == 0)
{
lean_object* v_a_2189_; lean_object* v___x_2191_; uint8_t v_isShared_2192_; uint8_t v_isSharedCheck_2196_; 
v_a_2189_ = lean_ctor_get(v___x_2188_, 0);
v_isSharedCheck_2196_ = !lean_is_exclusive(v___x_2188_);
if (v_isSharedCheck_2196_ == 0)
{
v___x_2191_ = v___x_2188_;
v_isShared_2192_ = v_isSharedCheck_2196_;
goto v_resetjp_2190_;
}
else
{
lean_inc(v_a_2189_);
lean_dec(v___x_2188_);
v___x_2191_ = lean_box(0);
v_isShared_2192_ = v_isSharedCheck_2196_;
goto v_resetjp_2190_;
}
v_resetjp_2190_:
{
lean_object* v___x_2194_; 
if (v_isShared_2192_ == 0)
{
v___x_2194_ = v___x_2191_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v_a_2189_);
v___x_2194_ = v_reuseFailAlloc_2195_;
goto v_reusejp_2193_;
}
v_reusejp_2193_:
{
return v___x_2194_;
}
}
}
else
{
lean_object* v_a_2197_; lean_object* v___x_2199_; uint8_t v_isShared_2200_; uint8_t v_isSharedCheck_2209_; 
v_a_2197_ = lean_ctor_get(v___x_2188_, 0);
v_isSharedCheck_2209_ = !lean_is_exclusive(v___x_2188_);
if (v_isSharedCheck_2209_ == 0)
{
v___x_2199_ = v___x_2188_;
v_isShared_2200_ = v_isSharedCheck_2209_;
goto v_resetjp_2198_;
}
else
{
lean_inc(v_a_2197_);
lean_dec(v___x_2188_);
v___x_2199_ = lean_box(0);
v_isShared_2200_ = v_isSharedCheck_2209_;
goto v_resetjp_2198_;
}
v_resetjp_2198_:
{
lean_object* v_ref_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2207_; 
v_ref_2201_ = lean_ctor_get(v___y_2149_, 7);
v___x_2202_ = lean_io_error_to_string(v_a_2197_);
v___x_2203_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2203_, 0, v___x_2202_);
v___x_2204_ = l_Lean_MessageData_ofFormat(v___x_2203_);
lean_inc(v_ref_2201_);
v___x_2205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2205_, 0, v_ref_2201_);
lean_ctor_set(v___x_2205_, 1, v___x_2204_);
if (v_isShared_2200_ == 0)
{
lean_ctor_set(v___x_2199_, 0, v___x_2205_);
v___x_2207_ = v___x_2199_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v___x_2205_);
v___x_2207_ = v_reuseFailAlloc_2208_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
return v___x_2207_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___boxed(lean_object* v_key_2237_, lean_object* v_e_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
lean_object* v_res_2242_; 
v_res_2242_ = lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2(v_key_2237_, v_e_2238_, v___y_2239_, v___y_2240_);
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
lean_dec(v_key_2237_);
return v_res_2242_;
}
}
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1(lean_object* v_x_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_){
_start:
{
lean_object* v___x_2249_; uint8_t v___x_2250_; 
v___x_2249_ = ((lean_object*)(lp_M157Amounts_commandM157__ask_____00__closed__1));
lean_inc(v_x_2245_);
v___x_2250_ = l_Lean_Syntax_isOfKind(v_x_2245_, v___x_2249_);
if (v___x_2250_ == 0)
{
lean_object* v___x_2251_; 
lean_dec(v_x_2245_);
v___x_2251_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabStoreTraceAs_spec__0___redArg();
return v___x_2251_;
}
else
{
lean_object* v___f_2252_; lean_object* v___x_2253_; lean_object* v_key_2254_; lean_object* v___x_2255_; lean_object* v_e_2256_; lean_object* v___f_2257_; lean_object* v___x_2258_; 
v___f_2252_ = ((lean_object*)(lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___closed__0));
v___x_2253_ = lean_unsigned_to_nat(1u);
v_key_2254_ = l_Lean_Syntax_getArg(v_x_2245_, v___x_2253_);
v___x_2255_ = lean_unsigned_to_nat(2u);
v_e_2256_ = l_Lean_Syntax_getArg(v_x_2245_, v___x_2255_);
lean_dec(v_x_2245_);
v___f_2257_ = lean_alloc_closure((void*)(lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___lam__2___boxed), 5, 2);
lean_closure_set(v___f_2257_, 0, v_key_2254_);
lean_closure_set(v___f_2257_, 1, v_e_2256_);
v___x_2258_ = l_Lean_Elab_Command_withScope___redArg(v___f_2252_, v___f_2257_, v_a_2246_, v_a_2247_);
return v___x_2258_;
}
}
}
LEAN_EXPORT lean_object* lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1___boxed(lean_object* v_x_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_){
_start:
{
lean_object* v_res_2263_; 
v_res_2263_ = lp_M157Amounts___aux__Amounts______elabRules__commandM157__ask______1(v_x_2259_, v_a_2260_, v_a_2261_);
lean_dec(v_a_2261_);
lean_dec_ref(v_a_2260_);
return v_res_2263_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_KicsLean_Cleap_Bridge_M157Reached(uint8_t builtin);
lean_object* initialize_KicsLean_Cleap_Bridge_NegFind(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_M157Amounts_Amounts(uint8_t builtin) {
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
res = initialize_KicsLean_Cleap_Bridge_M157Reached(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_KicsLean_Cleap_Bridge_NegFind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_M157Amounts_M157_equal = _init_lp_M157Amounts_M157_equal();
lean_mark_persistent(lp_M157Amounts_M157_equal);
lp_M157Amounts_M157_instToExprSide__amounts = _init_lp_M157Amounts_M157_instToExprSide__amounts();
lean_mark_persistent(lp_M157Amounts_M157_instToExprSide__amounts);
lp_M157Amounts_M157_instToExprBound__amounts = _init_lp_M157Amounts_M157_instToExprBound__amounts();
lean_mark_persistent(lp_M157Amounts_M157_instToExprBound__amounts);
lp_M157Amounts_M157_instToExprShortfall__amounts = _init_lp_M157Amounts_M157_instToExprShortfall__amounts();
lean_mark_persistent(lp_M157Amounts_M157_instToExprShortfall__amounts);
lp_M157Amounts_M157_instToExprAmount__amounts = _init_lp_M157Amounts_M157_instToExprAmount__amounts();
lean_mark_persistent(lp_M157Amounts_M157_instToExprAmount__amounts);
lp_M157Amounts_M157_instFromExprBound__amounts = _init_lp_M157Amounts_M157_instFromExprBound__amounts();
lean_mark_persistent(lp_M157Amounts_M157_instFromExprBound__amounts);
lp_M157Amounts_M157_instFromExprShortfall__amounts = _init_lp_M157Amounts_M157_instFromExprShortfall__amounts();
lean_mark_persistent(lp_M157Amounts_M157_instFromExprShortfall__amounts);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
