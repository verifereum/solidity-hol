signature yulImportLib =
sig
  include Abbrev

  (* Which of the artifact's two Yul ASTs to read: irAst (the code generator's
   * output) or irOptimizedAst (after the Yul transformations, including the
   * ones solc runs with the optimizer off).
   *)
  datatype stage = Ir | IrOptimized

  (* An unknown node kind, an unknown builtin, or an object form the Yul
   * semantics does not read, naming the offending node.
   *)
  exception ImportError of string
  (* Missing or ill-typed required JSON fields. *)
  exception MalformedInput of string

  (* The runtime object's code as a yul_stmt list term, ready for run_yul,
   * from the irAst (Ir) or irOptimizedAst (IrOptimized) output of one
   * contract of a parsed Standard JSON output.
   *)
  val import_runtime : JSON.value -> string -> string -> stage -> term

  (* Root name, runtime subobject name, and creation code. *)
  val import_creation : JSON.value -> string -> string -> stage ->
                        string * string * term

  (* The compiler's creation and deployed nodes, and an object's children
   * in backend sub-assembly order. Data sections are omitted.
   *)
  val contract_objects : JSON.value -> string -> string -> stage -> JSON.value * JSON.value
  val child_objects : JSON.value -> JSON.value list

  (* An object or inline assembly block, with lexically resolved functions
   * hoisted to the top level.
   *)
  val import_code : JSON.value -> term

  (* Resolve unshadowed linkersymbol calls to 160-bit addresses. The caller
   * supplies the link evidence. NONE rejects an unresolved name. *)
  type resolver = string -> term option
  val import_code_with : resolver -> JSON.value -> term
  val import_runtime_with : resolver -> JSON.value -> string -> string -> stage -> term
  val import_creation_with : resolver -> JSON.value -> string -> string -> stage ->
                             string * string * term

  (* The same, from an artifact file written by tools/export_solc_artifacts.py.
   *)
  val import_runtime_artifact : string -> string -> string -> stage -> term
end
