import OMAStatements.S_mo_485328

namespace OMA.S_mo_485328.Pf

theorem joinG_self {V : Type} (G : Graph V) : joinG G G = G := by
  unfold joinG
  ext x
  simp

/-- Union is idempotent, so `[G] = [G ∪ G] = [G] + [G]` forces `[G] = 0`. -/
theorem gen_eq_zero {V : Type} (G : Graph V) : gen ℝ G = 0 := by
  unfold gen
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hz : Finsupp.single (joinG G G) (1 : ℝ) - Finsupp.single G 1 - Finsupp.single G 1 ∈
      relations ℝ V := by
    unfold relations
    apply Submodule.subset_span
    exact ⟨G, G, rfl⟩
  rw [joinG_self] at hz
  have e : Finsupp.single G (1 : ℝ) =
      -(Finsupp.single G 1 - Finsupp.single G 1 - Finsupp.single G 1) := by abel
  rw [e]
  exact Submodule.neg_mem _ hz

/-- A single directed edge `false → true` (not a loop). -/
theorem deg_false : deg ({(false, true)} : Graph Bool) false = 1 := by
  unfold deg
  rw [Finset.filter_singleton, Finset.filter_singleton]
  simp

theorem deg_true : deg ({(false, true)} : Graph Bool) true = 1 := by
  unfold deg
  rw [Finset.filter_singleton, Finset.filter_singleton]
  simp

theorem weight_edge : weight 1 ({(false, true)} : Graph Bool) = 2 := by
  unfold weight
  rw [Finset.sum_singleton]
  simp only [deg_false, deg_true, Nat.cast_one, div_one, Real.rpow_one]
  norm_num

end OMA.S_mo_485328.Pf

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485328.main) := by
  intro h
  obtain ⟨N, _, hN⟩ := h ℝ Bool 1 one_ne_zero
  have h1 := hN ({(false, true)} : OMA.S_mo_485328.Graph Bool)
  rw [OMA.S_mo_485328.Pf.gen_eq_zero, map_zero, OMA.S_mo_485328.Pf.weight_edge] at h1
  norm_num at h1
