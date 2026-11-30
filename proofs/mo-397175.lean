import OMAStatements.S_mo_397175

namespace OMA.P_mo_397175

open OMA.S_mo_397175

theorem tp_cont (d k : ℕ) :
    Continuous (fun V : unitaries d => tensorPower k V.val) := by
  apply continuous_matrix
  intro a b
  unfold tensorPower
  apply continuous_finsetProd
  intro r _
  exact (continuous_subtype_val.matrix_elem (a r) (b r))

end OMA.P_mo_397175

open OMA.P_mo_397175 in
theorem OMA.solution : type_of% @OMA.S_mo_397175.main := by
  intro d k A D hD hiff
  rw [← hiff]
  constructor
  · intro hDc V
    have hclosed : IsClosed {V : OMA.S_mo_397175.unitaries d |
        A * OMA.S_mo_397175.tensorPower k V.val = OMA.S_mo_397175.tensorPower k V.val * A} :=
      isClosed_eq (continuous_const.matrix_mul (tp_cont d k))
        ((tp_cont d k).matrix_mul continuous_const)
    exact hclosed.closure_subset_iff.mpr (fun W hW => hDc W hW) (hD V)
  · intro h V _
    exact h V
