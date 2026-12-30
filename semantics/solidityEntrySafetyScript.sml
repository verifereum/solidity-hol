Theory solidityEntrySafety
Ancestors
  solidityEntry solidityMemory solidityMemorySafety

Theorem entry_memory_heap_header:
  st.memory = FEMPTY ∧ 128 ≤ st.band.base ∧
  st.band.base + st.band.reserve < 2 ** 64 ⇒
  (∃st'. entry_memory copy st = INL st' ∧ core_heap_header st') ∨
  entry_memory copy st = INR (PanicCompletion 65)
Proof
  strip_tac >>
  ‘st.band.base + st.band.reserve < 2 ** 256’ by (fs[] >> decide_tac) >>
  drule_all initial_memory_heap_header >> strip_tac >>
  Cases_on ‘copy’ >> gvs[entry_memory_def] >>
  rename1 ‘LENGTH bs’ >>
  qpat_x_assum ‘core_heap_header _’
    (mp_tac o MATCH_MP (Q.INST [‘bytes_needed’ |-> ‘LENGTH (bs :8 word list)’]
      allocate_memory_heap_header)) >>
  strip_tac >> simp[] >> irule memory_write_heap_header >>
  ‘st.band.base + st.band.reserve < 2 ** 256’ by (fs[] >> decide_tac) >>
  simp[memory_store_load, arithmeticTheory.LESS_MOD] >> decide_tac
QED
