// Lean compiler output
// Module: Before
// Imports: public import Init public meta import Init public import Cleap.Bridge.M202Find public import Named public import Names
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_PostprocessTraces_elabStoreTraceAs_spec__3_spec__5_spec__6_spec__9_spec__12_spec__14_spec__16_spec__18___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_elabCommand(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_getCurrMacroScope___redArg(lean_object*);
lean_object* l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0___redArg(lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
lean_object* l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabStoreTraceAs_spec__0___redArg();
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getString(lean_object*);
lean_object* l_String_splitOnAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getNat(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lp_M202_M146_timed___at___00M146_said_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_toList(lean_object*);
lean_object* lp_M202_List_mapM_loop___at___00M146_said_spec__1___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* lp_M202_M146_alone___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lp_M202_List_mapTR_loop___at___00__aux__Names______elabRules__commandM146__time__________1_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
static const lean_string_object lp_M202_M202_side___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "now"};
static const lean_object* lp_M202_M202_side___closed__0 = (const lean_object*)&lp_M202_M202_side___closed__0_value;
static const lean_string_object lp_M202_M202_side___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "before"};
static const lean_object* lp_M202_M202_side___closed__1 = (const lean_object*)&lp_M202_M202_side___closed__1_value;
static const lean_string_object lp_M202_M202_side___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "no side "};
static const lean_object* lp_M202_M202_side___closed__2 = (const lean_object*)&lp_M202_M202_side___closed__2_value;
static lean_once_cell_t lp_M202_M202_side___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M202_side___closed__3;
static const lean_string_object lp_M202_M202_side___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Cleap"};
static const lean_object* lp_M202_M202_side___closed__4 = (const lean_object*)&lp_M202_M202_side___closed__4_value;
static const lean_string_object lp_M202_M202_side___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Bridge"};
static const lean_object* lp_M202_M202_side___closed__5 = (const lean_object*)&lp_M202_M202_side___closed__5_value;
static const lean_string_object lp_M202_M202_side___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NegFind"};
static const lean_object* lp_M202_M202_side___closed__6 = (const lean_object*)&lp_M202_M202_side___closed__6_value;
static const lean_string_object lp_M202_M202_side___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "logicNegFind"};
static const lean_object* lp_M202_M202_side___closed__7 = (const lean_object*)&lp_M202_M202_side___closed__7_value;
static const lean_ctor_object lp_M202_M202_side___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M202_side___closed__4_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M202_M202_side___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M202_side___closed__8_value_aux_0),((lean_object*)&lp_M202_M202_side___closed__5_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M202_M202_side___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M202_side___closed__8_value_aux_1),((lean_object*)&lp_M202_M202_side___closed__6_value),LEAN_SCALAR_PTR_LITERAL(187, 192, 190, 0, 81, 236, 183, 210)}};
static const lean_ctor_object lp_M202_M202_side___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M202_side___closed__8_value_aux_2),((lean_object*)&lp_M202_M202_side___closed__7_value),LEAN_SCALAR_PTR_LITERAL(33, 220, 62, 168, 169, 157, 156, 244)}};
static const lean_object* lp_M202_M202_side___closed__8 = (const lean_object*)&lp_M202_M202_side___closed__8_value;
static const lean_string_object lp_M202_M202_side___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "#logic_neg_find"};
static const lean_object* lp_M202_M202_side___closed__9 = (const lean_object*)&lp_M202_M202_side___closed__9_value;
static const lean_string_object lp_M202_M202_side___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* lp_M202_M202_side___closed__10 = (const lean_object*)&lp_M202_M202_side___closed__10_value;
static const lean_ctor_object lp_M202_M202_side___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M202_side___closed__10_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* lp_M202_M202_side___closed__11 = (const lean_object*)&lp_M202_M202_side___closed__11_value;
static lean_once_cell_t lp_M202_M202_side___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M202_side___closed__12;
static const lean_string_object lp_M202_M202_side___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "M202Find"};
static const lean_object* lp_M202_M202_side___closed__13 = (const lean_object*)&lp_M202_M202_side___closed__13_value;
static const lean_string_object lp_M202_M202_side___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "m202Find"};
static const lean_object* lp_M202_M202_side___closed__14 = (const lean_object*)&lp_M202_M202_side___closed__14_value;
static const lean_ctor_object lp_M202_M202_side___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_M202_side___closed__4_value),LEAN_SCALAR_PTR_LITERAL(130, 203, 41, 74, 188, 75, 162, 219)}};
static const lean_ctor_object lp_M202_M202_side___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M202_side___closed__15_value_aux_0),((lean_object*)&lp_M202_M202_side___closed__5_value),LEAN_SCALAR_PTR_LITERAL(64, 79, 61, 123, 4, 84, 203, 45)}};
static const lean_ctor_object lp_M202_M202_side___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M202_side___closed__15_value_aux_1),((lean_object*)&lp_M202_M202_side___closed__13_value),LEAN_SCALAR_PTR_LITERAL(7, 1, 53, 116, 203, 41, 204, 154)}};
static const lean_ctor_object lp_M202_M202_side___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_M202_M202_side___closed__15_value_aux_2),((lean_object*)&lp_M202_M202_side___closed__14_value),LEAN_SCALAR_PTR_LITERAL(119, 108, 194, 60, 156, 82, 122, 76)}};
static const lean_object* lp_M202_M202_side___closed__15 = (const lean_object*)&lp_M202_M202_side___closed__15_value;
static const lean_string_object lp_M202_M202_side___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "#m202_find"};
static const lean_object* lp_M202_M202_side___closed__16 = (const lean_object*)&lp_M202_M202_side___closed__16_value;
LEAN_EXPORT lean_object* lp_M202_M202_side(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M202_side___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M202_said___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M202_said___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_M202_M202_said___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M202_said___closed__0;
static lean_once_cell_t lp_M202_M202_said___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M202_said___closed__1;
static lean_once_cell_t lp_M202_M202_said___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_M202_M202_said___closed__2;
LEAN_EXPORT lean_object* lp_M202_M202_said(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_M202_said___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M202_commandTrial___________00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "commandTrial_____"};
static const lean_object* lp_M202_commandTrial___________00__closed__0 = (const lean_object*)&lp_M202_commandTrial___________00__closed__0_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_commandTrial___________00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(179, 182, 147, 202, 148, 150, 154, 32)}};
static const lean_object* lp_M202_commandTrial___________00__closed__1 = (const lean_object*)&lp_M202_commandTrial___________00__closed__1_value;
static const lean_string_object lp_M202_commandTrial___________00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* lp_M202_commandTrial___________00__closed__2 = (const lean_object*)&lp_M202_commandTrial___________00__closed__2_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_commandTrial___________00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* lp_M202_commandTrial___________00__closed__3 = (const lean_object*)&lp_M202_commandTrial___________00__closed__3_value;
static const lean_string_object lp_M202_commandTrial___________00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "trial "};
static const lean_object* lp_M202_commandTrial___________00__closed__4 = (const lean_object*)&lp_M202_commandTrial___________00__closed__4_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&lp_M202_commandTrial___________00__closed__4_value)}};
static const lean_object* lp_M202_commandTrial___________00__closed__5 = (const lean_object*)&lp_M202_commandTrial___________00__closed__5_value;
static const lean_string_object lp_M202_commandTrial___________00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* lp_M202_commandTrial___________00__closed__6 = (const lean_object*)&lp_M202_commandTrial___________00__closed__6_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_commandTrial___________00__closed__6_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* lp_M202_commandTrial___________00__closed__7 = (const lean_object*)&lp_M202_commandTrial___________00__closed__7_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_commandTrial___________00__closed__7_value)}};
static const lean_object* lp_M202_commandTrial___________00__closed__8 = (const lean_object*)&lp_M202_commandTrial___________00__closed__8_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_commandTrial___________00__closed__3_value),((lean_object*)&lp_M202_commandTrial___________00__closed__5_value),((lean_object*)&lp_M202_commandTrial___________00__closed__8_value)}};
static const lean_object* lp_M202_commandTrial___________00__closed__9 = (const lean_object*)&lp_M202_commandTrial___________00__closed__9_value;
static const lean_string_object lp_M202_commandTrial___________00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* lp_M202_commandTrial___________00__closed__10 = (const lean_object*)&lp_M202_commandTrial___________00__closed__10_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_commandTrial___________00__closed__10_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* lp_M202_commandTrial___________00__closed__11 = (const lean_object*)&lp_M202_commandTrial___________00__closed__11_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_commandTrial___________00__closed__11_value)}};
static const lean_object* lp_M202_commandTrial___________00__closed__12 = (const lean_object*)&lp_M202_commandTrial___________00__closed__12_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_commandTrial___________00__closed__3_value),((lean_object*)&lp_M202_commandTrial___________00__closed__9_value),((lean_object*)&lp_M202_commandTrial___________00__closed__12_value)}};
static const lean_object* lp_M202_commandTrial___________00__closed__13 = (const lean_object*)&lp_M202_commandTrial___________00__closed__13_value;
static const lean_string_object lp_M202_commandTrial___________00__closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* lp_M202_commandTrial___________00__closed__14 = (const lean_object*)&lp_M202_commandTrial___________00__closed__14_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_commandTrial___________00__closed__14_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* lp_M202_commandTrial___________00__closed__15 = (const lean_object*)&lp_M202_commandTrial___________00__closed__15_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&lp_M202_commandTrial___________00__closed__15_value)}};
static const lean_object* lp_M202_commandTrial___________00__closed__16 = (const lean_object*)&lp_M202_commandTrial___________00__closed__16_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_commandTrial___________00__closed__3_value),((lean_object*)&lp_M202_commandTrial___________00__closed__13_value),((lean_object*)&lp_M202_commandTrial___________00__closed__16_value)}};
static const lean_object* lp_M202_commandTrial___________00__closed__17 = (const lean_object*)&lp_M202_commandTrial___________00__closed__17_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_commandTrial___________00__closed__3_value),((lean_object*)&lp_M202_commandTrial___________00__closed__17_value),((lean_object*)&lp_M202_commandTrial___________00__closed__8_value)}};
static const lean_object* lp_M202_commandTrial___________00__closed__18 = (const lean_object*)&lp_M202_commandTrial___________00__closed__18_value;
static const lean_string_object lp_M202_commandTrial___________00__closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* lp_M202_commandTrial___________00__closed__19 = (const lean_object*)&lp_M202_commandTrial___________00__closed__19_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_M202_commandTrial___________00__closed__19_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* lp_M202_commandTrial___________00__closed__20 = (const lean_object*)&lp_M202_commandTrial___________00__closed__20_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&lp_M202_commandTrial___________00__closed__20_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_M202_commandTrial___________00__closed__21 = (const lean_object*)&lp_M202_commandTrial___________00__closed__21_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_M202_commandTrial___________00__closed__3_value),((lean_object*)&lp_M202_commandTrial___________00__closed__18_value),((lean_object*)&lp_M202_commandTrial___________00__closed__21_value)}};
static const lean_object* lp_M202_commandTrial___________00__closed__22 = (const lean_object*)&lp_M202_commandTrial___________00__closed__22_value;
static const lean_ctor_object lp_M202_commandTrial___________00__closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&lp_M202_commandTrial___________00__closed__1_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&lp_M202_commandTrial___________00__closed__22_value)}};
static const lean_object* lp_M202_commandTrial___________00__closed__23 = (const lean_object*)&lp_M202_commandTrial___________00__closed__23_value;
LEAN_EXPORT const lean_object* lp_M202_commandTrial__________ = (const lean_object*)&lp_M202_commandTrial___________00__closed__23_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "TRIAL\t"};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__0 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__0_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "key"};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__1 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__1_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "side"};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__2 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__2_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "us"};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__3 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__3_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "beats"};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__4 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__4_value;
static const lean_string_object lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "said"};
static const lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__5 = (const lean_object*)&lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__5_value;
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_M202___aux__Before______elabRules__commandTrial____________1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* lp_M202___aux__Before______elabRules__commandTrial____________1___closed__0 = (const lean_object*)&lp_M202___aux__Before______elabRules__commandTrial____________1___closed__0_value;
static const lean_array_object lp_M202___aux__Before______elabRules__commandTrial____________1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_M202___aux__Before______elabRules__commandTrial____________1___closed__1 = (const lean_object*)&lp_M202___aux__Before______elabRules__commandTrial____________1___closed__1_value;
LEAN_EXPORT lean_object* lp_M202___aux__Before______elabRules__commandTrial____________1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202___aux__Before______elabRules__commandTrial____________1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_lp_M202_M202_side___closed__3(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = ((lean_object*)(lp_M202_M202_side___closed__2));
v___x_5_ = l_Lean_stringToMessageData(v___x_4_);
return v___x_5_;
}
}
static lean_object* _init_lp_M202_M202_side___closed__12(void){
_start:
{
lean_object* v___x_19_; 
v___x_19_ = l_Array_mkArray0___redArg();
return v___x_19_;
}
}
LEAN_EXPORT lean_object* lp_M202_M202_side(lean_object* v_s_28_, lean_object* v_e_29_, lean_object* v_a_30_, lean_object* v_a_31_){
_start:
{
lean_object* v___x_33_; uint8_t v___x_34_; 
v___x_33_ = ((lean_object*)(lp_M202_M202_side___closed__0));
v___x_34_ = lean_string_dec_eq(v_s_28_, v___x_33_);
if (v___x_34_ == 0)
{
lean_object* v___x_35_; uint8_t v___x_36_; 
v___x_35_ = ((lean_object*)(lp_M202_M202_side___closed__1));
v___x_36_ = lean_string_dec_eq(v_s_28_, v___x_35_);
if (v___x_36_ == 0)
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
lean_dec(v_e_29_);
v___x_37_ = lean_obj_once(&lp_M202_M202_side___closed__3, &lp_M202_M202_side___closed__3_once, _init_lp_M202_M202_side___closed__3);
v___x_38_ = l_Lean_stringToMessageData(v_s_28_);
v___x_39_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_39_, 0, v___x_37_);
lean_ctor_set(v___x_39_, 1, v___x_38_);
v___x_40_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_PostprocessTraces_elabStoreTraceAs_spec__3_spec__5_spec__6_spec__9_spec__12_spec__14_spec__16_spec__18___redArg(v___x_39_, v_a_30_, v_a_31_);
return v___x_40_;
}
else
{
lean_object* v___x_41_; lean_object* v_a_42_; lean_object* v___x_43_; lean_object* v___x_53_; lean_object* v_quotContext_x3f_54_; 
lean_dec_ref(v_s_28_);
v___x_41_ = l_Lean_Elab_Command_getRef___redArg(v_a_30_);
v_a_42_ = lean_ctor_get(v___x_41_, 0);
lean_inc(v_a_42_);
lean_dec_ref(v___x_41_);
v___x_43_ = l_Lean_SourceInfo_fromRef(v_a_42_, v___x_34_);
lean_dec(v_a_42_);
v___x_53_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_30_);
lean_dec_ref(v___x_53_);
v_quotContext_x3f_54_ = lean_ctor_get(v_a_30_, 5);
if (lean_obj_tag(v_quotContext_x3f_54_) == 0)
{
lean_object* v___x_55_; 
v___x_55_ = l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0___redArg(v_a_31_);
lean_dec_ref(v___x_55_);
goto v___jp_44_;
}
else
{
goto v___jp_44_;
}
v___jp_44_:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_45_ = ((lean_object*)(lp_M202_M202_side___closed__8));
v___x_46_ = ((lean_object*)(lp_M202_M202_side___closed__9));
lean_inc_n(v___x_43_, 2);
v___x_47_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_47_, 0, v___x_43_);
lean_ctor_set(v___x_47_, 1, v___x_46_);
v___x_48_ = ((lean_object*)(lp_M202_M202_side___closed__11));
v___x_49_ = lean_obj_once(&lp_M202_M202_side___closed__12, &lp_M202_M202_side___closed__12_once, _init_lp_M202_M202_side___closed__12);
v___x_50_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_50_, 0, v___x_43_);
lean_ctor_set(v___x_50_, 1, v___x_48_);
lean_ctor_set(v___x_50_, 2, v___x_49_);
v___x_51_ = l_Lean_Syntax_node3(v___x_43_, v___x_45_, v___x_47_, v___x_50_, v_e_29_);
v___x_52_ = l_Lean_Elab_Command_elabCommand(v___x_51_, v_a_30_, v_a_31_);
return v___x_52_;
}
}
}
else
{
lean_object* v___x_56_; lean_object* v_a_57_; uint8_t v___x_58_; lean_object* v___x_59_; lean_object* v___x_66_; lean_object* v_quotContext_x3f_67_; 
lean_dec_ref(v_s_28_);
v___x_56_ = l_Lean_Elab_Command_getRef___redArg(v_a_30_);
v_a_57_ = lean_ctor_get(v___x_56_, 0);
lean_inc(v_a_57_);
lean_dec_ref(v___x_56_);
v___x_58_ = 0;
v___x_59_ = l_Lean_SourceInfo_fromRef(v_a_57_, v___x_58_);
lean_dec(v_a_57_);
v___x_66_ = l_Lean_Elab_Command_getCurrMacroScope___redArg(v_a_30_);
lean_dec_ref(v___x_66_);
v_quotContext_x3f_67_ = lean_ctor_get(v_a_30_, 5);
if (lean_obj_tag(v_quotContext_x3f_67_) == 0)
{
lean_object* v___x_68_; 
v___x_68_ = l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0___redArg(v_a_31_);
lean_dec_ref(v___x_68_);
goto v___jp_60_;
}
else
{
goto v___jp_60_;
}
v___jp_60_:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_61_ = ((lean_object*)(lp_M202_M202_side___closed__15));
v___x_62_ = ((lean_object*)(lp_M202_M202_side___closed__16));
lean_inc(v___x_59_);
v___x_63_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_63_, 0, v___x_59_);
lean_ctor_set(v___x_63_, 1, v___x_62_);
v___x_64_ = l_Lean_Syntax_node2(v___x_59_, v___x_61_, v___x_63_, v_e_29_);
v___x_65_ = l_Lean_Elab_Command_elabCommand(v___x_64_, v_a_30_, v_a_31_);
return v___x_65_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M202_side___boxed(lean_object* v_s_69_, lean_object* v_e_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = lp_M202_M202_side(v_s_69_, v_e_70_, v_a_71_, v_a_72_);
lean_dec(v_a_72_);
lean_dec_ref(v_a_71_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* lp_M202_M202_said___lam__0(lean_object* v_s_75_, lean_object* v_e_76_, lean_object* v___y_77_, lean_object* v___y_78_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = lp_M202_M202_side(v_s_75_, v_e_76_, v___y_77_, v___y_78_);
if (lean_obj_tag(v___x_80_) == 0)
{
return v___x_80_;
}
else
{
lean_object* v_a_81_; uint8_t v___x_82_; 
v_a_81_ = lean_ctor_get(v___x_80_, 0);
v___x_82_ = l_Lean_Exception_isInterrupt(v_a_81_);
if (v___x_82_ == 0)
{
lean_object* v___x_83_; 
lean_inc(v_a_81_);
lean_dec_ref_known(v___x_80_, 1);
v___x_83_ = l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1(v_a_81_, v___y_77_, v___y_78_);
return v___x_83_;
}
else
{
return v___x_80_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M202_said___lam__0___boxed(lean_object* v_s_84_, lean_object* v_e_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
lean_object* v_res_89_; 
v_res_89_ = lp_M202_M202_said___lam__0(v_s_84_, v_e_85_, v___y_86_, v___y_87_);
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
return v_res_89_;
}
}
static lean_object* _init_lp_M202_M202_said___closed__0(void){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_90_ = lean_unsigned_to_nat(32u);
v___x_91_ = lean_mk_empty_array_with_capacity(v___x_90_);
v___x_92_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_92_, 0, v___x_91_);
return v___x_92_;
}
}
static lean_object* _init_lp_M202_M202_said___closed__1(void){
_start:
{
size_t v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_93_ = ((size_t)5ULL);
v___x_94_ = lean_unsigned_to_nat(0u);
v___x_95_ = lean_unsigned_to_nat(32u);
v___x_96_ = lean_mk_empty_array_with_capacity(v___x_95_);
v___x_97_ = lean_obj_once(&lp_M202_M202_said___closed__0, &lp_M202_M202_said___closed__0_once, _init_lp_M202_M202_said___closed__0);
v___x_98_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_98_, 0, v___x_97_);
lean_ctor_set(v___x_98_, 1, v___x_96_);
lean_ctor_set(v___x_98_, 2, v___x_94_);
lean_ctor_set(v___x_98_, 3, v___x_94_);
lean_ctor_set_usize(v___x_98_, 4, v___x_93_);
return v___x_98_;
}
}
static lean_object* _init_lp_M202_M202_said___closed__2(void){
_start:
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_99_ = lean_box(1);
v___x_100_ = lean_obj_once(&lp_M202_M202_said___closed__1, &lp_M202_M202_said___closed__1_once, _init_lp_M202_M202_said___closed__1);
v___x_101_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_101_, 0, v___x_100_);
lean_ctor_set(v___x_101_, 1, v___x_100_);
lean_ctor_set(v___x_101_, 2, v___x_99_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* lp_M202_M202_said(lean_object* v_s_102_, lean_object* v_e_103_, lean_object* v_a_104_, lean_object* v_a_105_){
_start:
{
lean_object* v___f_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v_env_110_; lean_object* v_scopes_111_; lean_object* v_usedQuotCtxts_112_; lean_object* v_nextMacroScope_113_; lean_object* v_maxRecDepth_114_; lean_object* v_ngen_115_; lean_object* v_auxDeclNGen_116_; lean_object* v_infoState_117_; lean_object* v_traceState_118_; lean_object* v_snapshotTasks_119_; lean_object* v_prevLinterStates_120_; lean_object* v_codeQualityEntryTasks_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_163_; 
v___f_107_ = lean_alloc_closure((void*)(lp_M202_M202_said___lam__0___boxed), 5, 2);
lean_closure_set(v___f_107_, 0, v_s_102_);
lean_closure_set(v___f_107_, 1, v_e_103_);
v___x_108_ = lean_st_ref_get(v_a_105_);
v___x_109_ = lean_st_ref_take(v_a_105_);
v_env_110_ = lean_ctor_get(v___x_109_, 0);
v_scopes_111_ = lean_ctor_get(v___x_109_, 2);
v_usedQuotCtxts_112_ = lean_ctor_get(v___x_109_, 3);
v_nextMacroScope_113_ = lean_ctor_get(v___x_109_, 4);
v_maxRecDepth_114_ = lean_ctor_get(v___x_109_, 5);
v_ngen_115_ = lean_ctor_get(v___x_109_, 6);
v_auxDeclNGen_116_ = lean_ctor_get(v___x_109_, 7);
v_infoState_117_ = lean_ctor_get(v___x_109_, 8);
v_traceState_118_ = lean_ctor_get(v___x_109_, 9);
v_snapshotTasks_119_ = lean_ctor_get(v___x_109_, 10);
v_prevLinterStates_120_ = lean_ctor_get(v___x_109_, 11);
v_codeQualityEntryTasks_121_ = lean_ctor_get(v___x_109_, 12);
v_isSharedCheck_163_ = !lean_is_exclusive(v___x_109_);
if (v_isSharedCheck_163_ == 0)
{
lean_object* v_unused_164_; 
v_unused_164_ = lean_ctor_get(v___x_109_, 1);
lean_dec(v_unused_164_);
v___x_123_ = v___x_109_;
v_isShared_124_ = v_isSharedCheck_163_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_codeQualityEntryTasks_121_);
lean_inc(v_prevLinterStates_120_);
lean_inc(v_snapshotTasks_119_);
lean_inc(v_traceState_118_);
lean_inc(v_infoState_117_);
lean_inc(v_auxDeclNGen_116_);
lean_inc(v_ngen_115_);
lean_inc(v_maxRecDepth_114_);
lean_inc(v_nextMacroScope_113_);
lean_inc(v_usedQuotCtxts_112_);
lean_inc(v_scopes_111_);
lean_inc(v_env_110_);
lean_dec(v___x_109_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_163_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v___x_125_; lean_object* v___x_127_; 
v___x_125_ = lean_obj_once(&lp_M202_M202_said___closed__2, &lp_M202_M202_said___closed__2_once, _init_lp_M202_M202_said___closed__2);
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 1, v___x_125_);
v___x_127_ = v___x_123_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v_env_110_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v___x_125_);
lean_ctor_set(v_reuseFailAlloc_162_, 2, v_scopes_111_);
lean_ctor_set(v_reuseFailAlloc_162_, 3, v_usedQuotCtxts_112_);
lean_ctor_set(v_reuseFailAlloc_162_, 4, v_nextMacroScope_113_);
lean_ctor_set(v_reuseFailAlloc_162_, 5, v_maxRecDepth_114_);
lean_ctor_set(v_reuseFailAlloc_162_, 6, v_ngen_115_);
lean_ctor_set(v_reuseFailAlloc_162_, 7, v_auxDeclNGen_116_);
lean_ctor_set(v_reuseFailAlloc_162_, 8, v_infoState_117_);
lean_ctor_set(v_reuseFailAlloc_162_, 9, v_traceState_118_);
lean_ctor_set(v_reuseFailAlloc_162_, 10, v_snapshotTasks_119_);
lean_ctor_set(v_reuseFailAlloc_162_, 11, v_prevLinterStates_120_);
lean_ctor_set(v_reuseFailAlloc_162_, 12, v_codeQualityEntryTasks_121_);
v___x_127_ = v_reuseFailAlloc_162_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_128_ = lean_st_ref_put(v_a_105_, v___x_127_);
v___x_129_ = lp_M202_M146_timed___at___00M146_said_spec__0___redArg(v___f_107_, v_a_104_, v_a_105_);
if (lean_obj_tag(v___x_129_) == 0)
{
lean_object* v_a_130_; lean_object* v_snd_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_152_; 
v_a_130_ = lean_ctor_get(v___x_129_, 0);
lean_inc(v_a_130_);
lean_dec_ref_known(v___x_129_, 1);
v_snd_131_ = lean_ctor_get(v_a_130_, 1);
v_isSharedCheck_152_ = !lean_is_exclusive(v_a_130_);
if (v_isSharedCheck_152_ == 0)
{
lean_object* v_unused_153_; 
v_unused_153_ = lean_ctor_get(v_a_130_, 0);
lean_dec(v_unused_153_);
v___x_133_ = v_a_130_;
v_isShared_134_ = v_isSharedCheck_152_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_snd_131_);
lean_dec(v_a_130_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_152_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
lean_object* v___x_135_; lean_object* v_messages_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v_a_140_; lean_object* v___x_142_; uint8_t v_isShared_143_; uint8_t v_isSharedCheck_151_; 
v___x_135_ = lean_st_ref_get(v_a_105_);
v_messages_136_ = lean_ctor_get(v___x_135_, 1);
lean_inc_ref(v_messages_136_);
lean_dec(v___x_135_);
v___x_137_ = l_Lean_MessageLog_toList(v_messages_136_);
lean_dec_ref(v_messages_136_);
v___x_138_ = lean_box(0);
v___x_139_ = lp_M202_List_mapM_loop___at___00M146_said_spec__1___redArg(v___x_137_, v___x_138_);
v_a_140_ = lean_ctor_get(v___x_139_, 0);
v_isSharedCheck_151_ = !lean_is_exclusive(v___x_139_);
if (v_isSharedCheck_151_ == 0)
{
v___x_142_ = v___x_139_;
v_isShared_143_ = v_isSharedCheck_151_;
goto v_resetjp_141_;
}
else
{
lean_inc(v_a_140_);
lean_dec(v___x_139_);
v___x_142_ = lean_box(0);
v_isShared_143_ = v_isSharedCheck_151_;
goto v_resetjp_141_;
}
v_resetjp_141_:
{
lean_object* v___x_144_; lean_object* v___x_146_; 
v___x_144_ = lean_st_ref_swap(v_a_105_, v___x_108_);
lean_dec(v___x_144_);
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 1, v_a_140_);
lean_ctor_set(v___x_133_, 0, v_snd_131_);
v___x_146_ = v___x_133_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_150_; 
v_reuseFailAlloc_150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_150_, 0, v_snd_131_);
lean_ctor_set(v_reuseFailAlloc_150_, 1, v_a_140_);
v___x_146_ = v_reuseFailAlloc_150_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
lean_object* v___x_148_; 
if (v_isShared_143_ == 0)
{
lean_ctor_set(v___x_142_, 0, v___x_146_);
v___x_148_ = v___x_142_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v___x_146_);
v___x_148_ = v_reuseFailAlloc_149_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
return v___x_148_;
}
}
}
}
}
else
{
lean_object* v_a_154_; lean_object* v___x_156_; uint8_t v_isShared_157_; uint8_t v_isSharedCheck_161_; 
lean_dec(v___x_108_);
v_a_154_ = lean_ctor_get(v___x_129_, 0);
v_isSharedCheck_161_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_161_ == 0)
{
v___x_156_ = v___x_129_;
v_isShared_157_ = v_isSharedCheck_161_;
goto v_resetjp_155_;
}
else
{
lean_inc(v_a_154_);
lean_dec(v___x_129_);
v___x_156_ = lean_box(0);
v_isShared_157_ = v_isSharedCheck_161_;
goto v_resetjp_155_;
}
v_resetjp_155_:
{
lean_object* v___x_159_; 
if (v_isShared_157_ == 0)
{
v___x_159_ = v___x_156_;
goto v_reusejp_158_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v_a_154_);
v___x_159_ = v_reuseFailAlloc_160_;
goto v_reusejp_158_;
}
v_reusejp_158_:
{
return v___x_159_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_M202_said___boxed(lean_object* v_s_165_, lean_object* v_e_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_){
_start:
{
lean_object* v_res_170_; 
v_res_170_ = lp_M202_M202_said(v_s_165_, v_e_166_, v_a_167_, v_a_168_);
lean_dec(v_a_168_);
lean_dec_ref(v_a_167_);
return v_res_170_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg(lean_object* v_e_232_, lean_object* v_key_233_, lean_object* v_as_x27_234_, lean_object* v_b_235_, lean_object* v___y_236_, lean_object* v___y_237_){
_start:
{
if (lean_obj_tag(v_as_x27_234_) == 0)
{
lean_object* v___x_239_; 
lean_dec(v_e_232_);
v___x_239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_239_, 0, v_b_235_);
return v___x_239_;
}
else
{
lean_object* v_head_240_; lean_object* v_tail_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; 
v_head_240_ = lean_ctor_get(v_as_x27_234_, 0);
v_tail_241_ = lean_ctor_get(v_as_x27_234_, 1);
v___x_242_ = lean_box(0);
lean_inc(v_e_232_);
lean_inc(v_head_240_);
v___x_243_ = lean_alloc_closure((void*)(lp_M202_M202_said___boxed), 5, 2);
lean_closure_set(v___x_243_, 0, v_head_240_);
lean_closure_set(v___x_243_, 1, v_e_232_);
v___x_244_ = lp_M202_M146_alone___redArg(v___x_243_, v___y_236_, v___y_237_);
if (lean_obj_tag(v___x_244_) == 0)
{
lean_object* v_a_245_; lean_object* v_fst_246_; lean_object* v_snd_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_306_; 
v_a_245_ = lean_ctor_get(v___x_244_, 0);
lean_inc(v_a_245_);
lean_dec_ref_known(v___x_244_, 1);
v_fst_246_ = lean_ctor_get(v_a_245_, 0);
v_snd_247_ = lean_ctor_get(v_a_245_, 1);
v_isSharedCheck_306_ = !lean_is_exclusive(v_a_245_);
if (v_isSharedCheck_306_ == 0)
{
v___x_249_ = v_a_245_;
v_isShared_250_ = v_isSharedCheck_306_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_snd_247_);
lean_inc(v_fst_246_);
lean_dec(v_a_245_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_306_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v_micros_251_; lean_object* v_beats_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_305_; 
v_micros_251_ = lean_ctor_get(v_fst_246_, 0);
v_beats_252_ = lean_ctor_get(v_fst_246_, 1);
v_isSharedCheck_305_ = !lean_is_exclusive(v_fst_246_);
if (v_isSharedCheck_305_ == 0)
{
v___x_254_ = v_fst_246_;
v_isShared_255_ = v_isSharedCheck_305_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_beats_252_);
lean_inc(v_micros_251_);
lean_dec(v_fst_246_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_305_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_256_ = lean_box(0);
v___x_257_ = lp_M202_List_mapTR_loop___at___00__aux__Names______elabRules__commandM146__time__________1_spec__0(v_snd_247_, v___x_256_);
v___x_258_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__0));
v___x_259_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__1));
v___x_260_ = l_Lean_TSyntax_getString(v_key_233_);
v___x_261_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_261_, 0, v___x_260_);
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 1, v___x_261_);
lean_ctor_set(v___x_249_, 0, v___x_259_);
v___x_263_ = v___x_249_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v___x_259_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v___x_261_);
v___x_263_ = v_reuseFailAlloc_304_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_267_; 
v___x_264_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__2));
lean_inc(v_head_240_);
v___x_265_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_265_, 0, v_head_240_);
if (v_isShared_255_ == 0)
{
lean_ctor_set(v___x_254_, 1, v___x_265_);
lean_ctor_set(v___x_254_, 0, v___x_264_);
v___x_267_ = v___x_254_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v___x_264_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v___x_265_);
v___x_267_ = v_reuseFailAlloc_303_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_268_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__3));
v___x_269_ = l_Lean_JsonNumber_fromNat(v_micros_251_);
v___x_270_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
v___x_271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_271_, 0, v___x_268_);
lean_ctor_set(v___x_271_, 1, v___x_270_);
v___x_272_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__4));
v___x_273_ = l_Lean_JsonNumber_fromNat(v_beats_252_);
v___x_274_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_274_, 0, v___x_273_);
v___x_275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_275_, 0, v___x_272_);
lean_ctor_set(v___x_275_, 1, v___x_274_);
v___x_276_ = ((lean_object*)(lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___closed__5));
v___x_277_ = lean_array_mk(v___x_257_);
v___x_278_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_278_, 0, v___x_277_);
v___x_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_279_, 0, v___x_276_);
lean_ctor_set(v___x_279_, 1, v___x_278_);
v___x_280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_280_, 0, v___x_279_);
lean_ctor_set(v___x_280_, 1, v___x_256_);
v___x_281_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_281_, 0, v___x_275_);
lean_ctor_set(v___x_281_, 1, v___x_280_);
v___x_282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_282_, 0, v___x_271_);
lean_ctor_set(v___x_282_, 1, v___x_281_);
v___x_283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_283_, 0, v___x_267_);
lean_ctor_set(v___x_283_, 1, v___x_282_);
v___x_284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_284_, 0, v___x_263_);
lean_ctor_set(v___x_284_, 1, v___x_283_);
v___x_285_ = l_Lean_Json_mkObj(v___x_284_);
lean_dec_ref_known(v___x_284_, 2);
v___x_286_ = l_Lean_Json_compress(v___x_285_);
v___x_287_ = lean_string_append(v___x_258_, v___x_286_);
lean_dec_ref(v___x_286_);
v___x_288_ = l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(v___x_287_);
if (lean_obj_tag(v___x_288_) == 0)
{
lean_dec_ref_known(v___x_288_, 1);
v_as_x27_234_ = v_tail_241_;
v_b_235_ = v___x_242_;
goto _start;
}
else
{
lean_object* v_a_290_; lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_302_; 
lean_dec(v_e_232_);
v_a_290_ = lean_ctor_get(v___x_288_, 0);
v_isSharedCheck_302_ = !lean_is_exclusive(v___x_288_);
if (v_isSharedCheck_302_ == 0)
{
v___x_292_ = v___x_288_;
v_isShared_293_ = v_isSharedCheck_302_;
goto v_resetjp_291_;
}
else
{
lean_inc(v_a_290_);
lean_dec(v___x_288_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_302_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v_ref_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_300_; 
v_ref_294_ = lean_ctor_get(v___y_236_, 7);
v___x_295_ = lean_io_error_to_string(v_a_290_);
v___x_296_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
v___x_297_ = l_Lean_MessageData_ofFormat(v___x_296_);
lean_inc(v_ref_294_);
v___x_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_298_, 0, v_ref_294_);
lean_ctor_set(v___x_298_, 1, v___x_297_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 0, v___x_298_);
v___x_300_ = v___x_292_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v___x_298_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
return v___x_300_;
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
lean_object* v_a_307_; lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_314_; 
lean_dec(v_e_232_);
v_a_307_ = lean_ctor_get(v___x_244_, 0);
v_isSharedCheck_314_ = !lean_is_exclusive(v___x_244_);
if (v_isSharedCheck_314_ == 0)
{
v___x_309_ = v___x_244_;
v_isShared_310_ = v_isSharedCheck_314_;
goto v_resetjp_308_;
}
else
{
lean_inc(v_a_307_);
lean_dec(v___x_244_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_314_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
lean_object* v___x_312_; 
if (v_isShared_310_ == 0)
{
v___x_312_ = v___x_309_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_a_307_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
return v___x_312_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg___boxed(lean_object* v_e_315_, lean_object* v_key_316_, lean_object* v_as_x27_317_, lean_object* v_b_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg(v_e_315_, v_key_316_, v_as_x27_317_, v_b_318_, v___y_319_, v___y_320_);
lean_dec(v___y_320_);
lean_dec_ref(v___y_319_);
lean_dec(v_as_x27_317_);
lean_dec(v_key_316_);
return v_res_322_;
}
}
LEAN_EXPORT lean_object* lp_M202___aux__Before______elabRules__commandTrial____________1(lean_object* v_x_326_, lean_object* v_a_327_, lean_object* v_a_328_){
_start:
{
lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_330_ = ((lean_object*)(lp_M202_commandTrial___________00__closed__1));
lean_inc(v_x_326_);
v___x_331_ = l_Lean_Syntax_isOfKind(v_x_326_, v___x_330_);
if (v___x_331_ == 0)
{
lean_object* v___x_332_; 
lean_dec(v_x_326_);
v___x_332_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabStoreTraceAs_spec__0___redArg();
return v___x_332_;
}
else
{
lean_object* v___x_333_; lean_object* v_key_334_; lean_object* v___x_335_; lean_object* v_turn_336_; lean_object* v___x_337_; lean_object* v_sides_338_; lean_object* v___x_339_; lean_object* v_e_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v_k_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_333_ = lean_unsigned_to_nat(1u);
v_key_334_ = l_Lean_Syntax_getArg(v_x_326_, v___x_333_);
v___x_335_ = lean_unsigned_to_nat(2u);
v_turn_336_ = l_Lean_Syntax_getArg(v_x_326_, v___x_335_);
v___x_337_ = lean_unsigned_to_nat(4u);
v_sides_338_ = l_Lean_Syntax_getArg(v_x_326_, v___x_337_);
v___x_339_ = lean_unsigned_to_nat(5u);
v_e_340_ = l_Lean_Syntax_getArg(v_x_326_, v___x_339_);
lean_dec(v_x_326_);
v___x_341_ = l_Lean_TSyntax_getString(v_sides_338_);
lean_dec(v_sides_338_);
v___x_342_ = ((lean_object*)(lp_M202___aux__Before______elabRules__commandTrial____________1___closed__0));
v___x_343_ = lean_unsigned_to_nat(0u);
v___x_344_ = lean_box(0);
v___x_345_ = l_String_splitOnAux(v___x_341_, v___x_342_, v___x_343_, v___x_343_, v___x_343_, v___x_344_);
lean_dec_ref(v___x_341_);
v___x_346_ = l_Lean_TSyntax_getNat(v_turn_336_);
lean_dec(v_turn_336_);
v___x_347_ = l_List_lengthTR___redArg(v___x_345_);
v_k_348_ = lean_nat_mod(v___x_346_, v___x_347_);
lean_dec(v___x_347_);
lean_dec(v___x_346_);
lean_inc(v_k_348_);
v___x_349_ = l_List_drop___redArg(v_k_348_, v___x_345_);
v___x_350_ = ((lean_object*)(lp_M202___aux__Before______elabRules__commandTrial____________1___closed__1));
lean_inc(v___x_345_);
v___x_351_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v___x_345_, v___x_345_, v_k_348_, v___x_350_);
lean_dec(v___x_345_);
v___x_352_ = l_List_appendTR___redArg(v___x_349_, v___x_351_);
v___x_353_ = lean_box(0);
v___x_354_ = lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg(v_e_340_, v_key_334_, v___x_352_, v___x_353_, v_a_327_, v_a_328_);
lean_dec(v___x_352_);
lean_dec(v_key_334_);
if (lean_obj_tag(v___x_354_) == 0)
{
lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_361_; 
v_isSharedCheck_361_ = !lean_is_exclusive(v___x_354_);
if (v_isSharedCheck_361_ == 0)
{
lean_object* v_unused_362_; 
v_unused_362_ = lean_ctor_get(v___x_354_, 0);
lean_dec(v_unused_362_);
v___x_356_ = v___x_354_;
v_isShared_357_ = v_isSharedCheck_361_;
goto v_resetjp_355_;
}
else
{
lean_dec(v___x_354_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_361_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
lean_object* v___x_359_; 
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 0, v___x_353_);
v___x_359_ = v___x_356_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v___x_353_);
v___x_359_ = v_reuseFailAlloc_360_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
return v___x_359_;
}
}
}
else
{
return v___x_354_;
}
}
}
}
LEAN_EXPORT lean_object* lp_M202___aux__Before______elabRules__commandTrial____________1___boxed(lean_object* v_x_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = lp_M202___aux__Before______elabRules__commandTrial____________1(v_x_363_, v_a_364_, v_a_365_);
lean_dec(v_a_365_);
lean_dec_ref(v_a_364_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0(lean_object* v_e_368_, lean_object* v_key_369_, lean_object* v_as_370_, lean_object* v_as_x27_371_, lean_object* v_b_372_, lean_object* v_a_373_, lean_object* v___y_374_, lean_object* v___y_375_){
_start:
{
lean_object* v___x_377_; 
v___x_377_ = lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___redArg(v_e_368_, v_key_369_, v_as_x27_371_, v_b_372_, v___y_374_, v___y_375_);
return v___x_377_;
}
}
LEAN_EXPORT lean_object* lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0___boxed(lean_object* v_e_378_, lean_object* v_key_379_, lean_object* v_as_380_, lean_object* v_as_x27_381_, lean_object* v_b_382_, lean_object* v_a_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = lp_M202_List_forIn_x27_loop___at___00__aux__Before______elabRules__commandTrial____________1_spec__0(v_e_378_, v_key_379_, v_as_380_, v_as_x27_381_, v_b_382_, v_a_383_, v___y_384_, v___y_385_);
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
lean_dec(v_as_x27_381_);
lean_dec(v_as_380_);
lean_dec(v_key_379_);
return v_res_387_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_KicsLean_Cleap_Bridge_M202Find(uint8_t builtin);
lean_object* initialize_M202_Named(uint8_t builtin);
lean_object* initialize_M202_Names(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_M202_Before(uint8_t builtin) {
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
res = initialize_KicsLean_Cleap_Bridge_M202Find(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_M202_Named(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_M202_Names(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
