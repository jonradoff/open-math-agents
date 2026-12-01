import OMAStatements.S_mo_347176

namespace OMA.P_mo_347176

open OMA.S_mo_347176

abbrev E6 := EuclideanSpace ℝ (Fin 6)

noncomputable abbrev h1 : E6 := !₂[1, 0, 2, 0, 3, 0]
noncomputable abbrev h2 : E6 := !₂[0, 1, 0, 2, 0, 3]
noncomputable abbrev K : Submodule ℝ E6 := Submodule.span ℝ {h1, h2}

lemma K_finrank : Module.finrank ℝ K = 2 := by
  have hli : LinearIndependent ℝ ![h1, h2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e0 := congrArg (fun v : E6 => v 0) hst
    have e1 := congrArg (fun v : E6 => v 1) hst
    simp at e0 e1
    exact ⟨e0, e1⟩
  have := finrank_span_eq_card hli
  rw [Matrix.range_cons_cons_empty] at this
  simpa using this

lemma top_of {u1 u2 w1 w2 : E6} (c : E6 → Fin 6 → ℝ)
    (h : ∀ x, (c x 0 • u1 + c x 1 • u2) + (c x 2 • w1 + c x 3 • w2) +
      (c x 4 • h1 + c x 5 • h2) = x) :
    Submodule.span ℝ {u1, u2} ⊔ Submodule.span ℝ {w1, w2} ⊔ K = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← h x]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (Submodule.mem_span_pair.2 ⟨_, _, rfl⟩)
      (Submodule.mem_span_pair.2 ⟨_, _, rfl⟩))
    (Submodule.mem_span_pair.2 ⟨_, _, rfl⟩)

lemma t01 : planes 0 ⊔ planes 1 ⊔ K = ⊤ := by
  apply top_of (fun x => ![x 0 - x 4 / 3, x 1 - x 5 / 3, x 2 - 2 * x 4 / 3, x 3 - 2 * x 5 / 3,
    x 4 / 3, x 5 / 3])
  intro x
  ext k
  fin_cases k <;> simp <;> ring

lemma t02 : planes 0 ⊔ planes 2 ⊔ K = ⊤ := by
  apply top_of (fun x => ![x 0 - x 2 / 2, x 1 - x 3 / 2, x 4 - 3 * x 2 / 2, x 5 - 3 * x 3 / 2,
    x 2 / 2, x 3 / 2])
  intro x
  ext k
  fin_cases k <;> simp <;> ring

lemma t12 : planes 1 ⊔ planes 2 ⊔ K = ⊤ := by
  apply top_of (fun x => ![x 2 - 2 * x 0, x 3 - 2 * x 1, x 4 - 3 * x 0, x 5 - 3 * x 1, x 0, x 1])
  intro x
  ext k
  fin_cases k <;> simp <;> ring

lemma t03 : planes 0 ⊔ planes 3 ⊔ K = ⊤ := by
  apply top_of (fun x => ![x 0 - 2 * x 2 + x 4, x 1 - 2 * x 3 + x 5, 3 * x 2 - 2 * x 4,
    3 * x 3 - 2 * x 5, x 4 - x 2, x 5 - x 3])
  intro x
  ext k
  fin_cases k <;> simp <;> ring

lemma t13 : planes 1 ⊔ planes 3 ⊔ K = ⊤ := by
  apply top_of (fun x => ![x 2 - (x 0 + x 4) / 2, x 3 - (x 1 + x 5) / 2, (3 * x 0 - x 4) / 2,
    (3 * x 1 - x 5) / 2, (x 4 - x 0) / 2, (x 5 - x 1) / 2])
  intro x
  ext k
  fin_cases k <;> simp <;> ring

lemma t23 : planes 2 ⊔ planes 3 ⊔ K = ⊤ := by
  apply top_of (fun x => ![x 4 + x 0 - 2 * x 2, x 5 + x 1 - 2 * x 3, 2 * x 0 - x 2,
    2 * x 1 - x 3, x 2 - x 0, x 3 - x 1])
  intro x
  ext k
  fin_cases k <;> simp <;> ring

lemma pair_top (i j : Fin 4) (hij : i ≠ j) : planes i ⊔ planes j ⊔ K = ⊤ := by
  have sw : ∀ a b : Fin 4, planes a ⊔ planes b ⊔ K = ⊤ → planes b ⊔ planes a ⊔ K = ⊤ := by
    intro a b h
    rwa [sup_comm (planes b) (planes a)]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact t01 | exact t02 | exact t03 | exact t12 | exact t13 | exact t23
    | exact sw _ _ t01 | exact sw _ _ t02 | exact sw _ _ t03
    | exact sw _ _ t12 | exact sw _ _ t13 | exact sw _ _ t23

end OMA.P_mo_347176

open OMA.P_mo_347176 in
theorem OMA.solution : type_of% @OMA.S_mo_347176.main := by
  refine ⟨fun _ => 0, fun _ => 0, Kᗮ, differentiable_const _, differentiable_const _, ?_, ?_, ?_⟩
  · apply Submodule.finrank_add_finrank_orthogonal'
    rw [K_finrank, finrank_euclideanSpace_fin]
  · rw [Submodule.orthogonal_orthogonal]
    exact pair_top
  · intro z
    simp only [Complex.exp_zero]
    intro hv
    have := (Submodule.mem_orthogonal _ _).1 hv h1 (Submodule.subset_span (by simp))
    simp [PiLp.inner_apply, Fin.sum_univ_six] at this
    norm_num at this
