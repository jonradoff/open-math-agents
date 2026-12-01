import OMAStatements.S_mo_70548

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_70548.main := by
  (try unfold OMA.S_mo_70548.a)
  (try unfold OMA.S_mo_70548.a)
  decide +kernel

