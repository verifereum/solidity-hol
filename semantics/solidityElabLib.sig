signature solidityElabLib =
sig
  val rule_ss : unit -> Thm.thm list
  val cv_rule : Thm.thm -> unit
  val elab_size_ss : unit -> simpLib.simpset
end
