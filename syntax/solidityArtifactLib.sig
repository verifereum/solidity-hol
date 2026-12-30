signature solidityArtifactLib =
sig
  exception ArtifactError of string

  val read : {root : string, path : string} -> JSON.value
  val read_for_pin : {root : string, path : string, pin : string} -> JSON.value
  (* Validate a compiler record and join its analyzed source view.
   * Corpus preflight checks the selected pin and exact profile. *)
  val read_output : string -> JSON.value
  val skipped_codegen_source : JSON.value -> string option
end
