(* Inline assembly the compiler runs but the source model leaves out: an
 * enum local written past its last member. *)
Theory solidityAssemblyLibraryFormsTest
Ancestors solidityCoreWf solidityDifferentialCorpus_assembly_library_forms
Libs solidityBytecodeLib cv_transLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps [
  "../SOLIDITY_PIN",
  "../profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/unoptimized.json",
  "../testdata/differential/assembly_library_forms.sol",
  "../testdata/differential/expected/assembly_library_forms.json",
  "../testdata/differential/fail_closed/assembly_library_forms.json"
]

val () = solidityBytecodeLib.run_suite_file
  {root = "..", suite_file = "testdata/differential/fail_closed/assembly_library_forms.json"}

fun rejected_case name =
  let
    open solidityBytecodeLib
    val suite = JSONParser.parseFile
      "../testdata/differential/fail_closed/assembly_library_forms.json"
    val c = valOf (List.find (fn c => string_field c "name" = name)
                    (array_field suite "cases"))
  in
    case_term {peer = “[] : byte list”, libraries = “[] : (address # byte list) list”}
      {names = [], refs = “[] : (num # num list) list”}
      (call_input (fn () => “[] : byte list”) c) c
  end;

Theorem enum_past_last_member:
  source_execution bytecode_rejected_assembly_library_forms_code
    corpus_assembly_library_forms_unit corpus_assembly_library_forms_program 1000
    ^(rejected_case "enum_past_last_member") =
  (Diagnostic InvalidCompletion, NONE, [])
Proof
  CONV_TAC cv_eval
QED
