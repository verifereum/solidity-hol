Theory solidityLink
Ancestors solidityImport solidityScalar list
Libs cv_transLib

Definition link_image_from_def:
  (link_image_from addresses pos code [] = SOME code) ∧
  (link_image_from addresses pos code ((offset, key : library_key) :: rest) =
    if offset < pos ∨ offset - pos + 20 > LENGTH code then NONE
    else
      case (ALOOKUP addresses key,
            link_image_from addresses (offset + 20) (DROP (offset - pos + 20) code) rest) of
        (SOME (addr : address), SOME suffix) =>
          SOME (TAKE (offset - pos) code ++ num_to_bytes 20 (w2n addr) ++ suffix)
      | _ => NONE)
End

Definition materialize_link_image_def:
  materialize_link_image addresses (LinkImage code sites) =
    link_image_from addresses 0 code sites
End

Theorem link_image_from_length[local]:
  ∀sites pos code linked.
    link_image_from addresses pos code sites = SOME linked ⇒ LENGTH linked = LENGTH code
Proof
  Induct_on ‘sites’ >- simp[link_image_from_def] >>
  Cases_on ‘h’ >> rename1 ‘(offset,key)::sites’ >>
  simp[link_image_from_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> first_x_assum drule >>
  simp[num_to_bytes_length, LENGTH_TAKE_EQ] >>
  decide_tac
QED

Theorem materialize_link_image_length:
  materialize_link_image addresses (LinkImage code sites) = SOME linked ⇒
  LENGTH linked = LENGTH code
Proof
  rw[materialize_link_image_def] >> drule link_image_from_length >> simp[]
QED

Definition link_operation_def:
  (link_operation addresses (LinkAddressOperation key) =
    OPTION_MAP (λa. ConvertOperation (AddressT NonpayableAddress)
      (ConstantAtom (AddressValue a))) (ALOOKUP addresses key)) ∧
  (link_operation addresses (LinkCodeCopyOperation image) =
    OPTION_MAP CodeCopyOperation (materialize_link_image addresses image)) ∧
  (link_operation addresses (LinkCreateContractOperation catching image params value salt args) =
    OPTION_MAP (λcode. if catching then TryCreateContractOperation code params value salt args
                       else CreateContractOperation code params value salt args)
      (materialize_link_image addresses image)) ∧
  (link_operation addresses op = SOME op)
End

Definition link_statements_def:
  (link_stmt addresses (DefineStmt id ty op) =
    OPTION_MAP (DefineStmt id ty) (link_operation addresses op)) ∧
  (link_stmt addresses (IfStmt test yes no) =
    (case (link_block addresses yes, link_block addresses no) of
       (SOME ys, SOME ns) => SOME (IfStmt test ys ns)
     | _ => NONE)) ∧
  (link_stmt addresses (WhileStmt prelude test body) =
    (case (link_block addresses prelude, link_block addresses body) of
       (SOME ps, SOME bs) => SOME (WhileStmt ps test bs)
     | _ => NONE)) ∧
  (link_stmt addresses stmt = SOME stmt) ∧
  (link_block addresses [] = SOME []) ∧
  (link_block addresses (stmt :: rest) =
    (case (link_stmt addresses stmt, link_block addresses rest) of
       (SOME s, SOME ss) => SOME (s :: ss)
     | _ => NONE))
End

Definition link_procedure_def:
  link_procedure addresses (p : core_procedure) =
    OPTION_MAP (λbody. p with body := body) (link_block addresses p.body)
End

Definition link_program_def:
  link_program addresses (prog : core_program) =
    OPTION_MAP (λprocs. prog with procedures := procs)
      (all_some (MAP (link_procedure addresses) prog.procedures))
End

val () = cv_auto_trans link_image_from_def;
val () = cv_auto_trans materialize_link_image_def;
val () = cv_auto_trans link_operation_def;
val () = cv_auto_trans link_statements_def;
val () = cv_auto_trans link_procedure_def;
val () = cv_auto_trans link_program_def;
