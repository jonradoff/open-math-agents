import OMAStatements.S_mo_404545

namespace OMA.Sol404545

open OMA.S_mo_404545

lemma finrank_pair (a b : G) (h : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0) :
    Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set G)) = 2 := by
  have hli : LinearIndependent ℝ ![a, b] := LinearIndependent.pair_iff.mpr h
  have := finrank_span_eq_card hli
  rw [Matrix.range_cons_cons_empty] at this
  simpa using this

lemma li1 : ∀ s t : ℝ, s • coordVec 0 + t • coordVec 1 = 0 → s = 0 ∧ t = 0 := by
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [coordVec] at h0 h1
  exact ⟨h0, h1⟩

lemma li2 (c : ℝ) : ∀ s t : ℝ, s • (coordVec 2 + c • coordVec 4) + t • coordVec 3 = 0 →
    s = 0 ∧ t = 0 := by
  intro s t h
  have h0 := congrFun h 2
  have h1 := congrFun h 3
  simp [coordVec] at h0 h1
  exact ⟨h0, h1⟩

lemma inf_bot (c : ℝ) : Submodule.span ℝ ({coordVec 0, coordVec 1} : Set G) ⊓
    Submodule.span ℝ {coordVec 2 + c • coordVec 4, coordVec 3} = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx1
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp hx2
  have ha : a = 0 := by
    have h0 := congrFun hst 0
    simp [coordVec] at h0
    linarith
  have hb : b = 0 := by
    have h1 := congrFun hst 1
    simp [coordVec] at h1
    linarith
  rw [ha, hb]
  simp

lemma dot_zero (c : ℝ) : ∀ u ∈ Submodule.span ℝ ({coordVec 0, coordVec 1} : Set G),
    ∀ v ∈ Submodule.span ℝ ({coordVec 2 + c • coordVec 4, coordVec 3} : Set G), dot u v = 0 := by
  intro u hu v hv
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hv
  simp [dot, Fin.sum_univ_five, coordVec]

noncomputable def Lq (q : H) : H →L[ℝ] G :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1,
    ContinuousLinearMap.proj 2, ContinuousLinearMap.proj 3,
    (2 * q 2) • ContinuousLinearMap.proj 2]

lemma hasFDerivAt_F (q : H) : HasFDerivAt F (Lq q) q := by
  rw [hasFDerivAt_pi']
  intro i
  rw [Lq, ContinuousLinearMap.proj_pi]
  fin_cases i
  · exact hasFDerivAt_apply (0 : Fin 4) q
  · exact hasFDerivAt_apply (1 : Fin 4) q
  · exact hasFDerivAt_apply (2 : Fin 4) q
  · exact hasFDerivAt_apply (3 : Fin 4) q
  · refine ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) q).pow 2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp

lemma range_Lq (q : H) : LinearMap.range (Lq q).toLinearMap =
    Submodule.span ℝ ({coordVec 0, coordVec 1} : Set G) ⊔
      Submodule.span ℝ ({coordVec 2 + (2 * q 2) • coordVec 4, coordVec 3} : Set G) := by
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    have hv : (Lq q).toLinearMap v = (v 0 • coordVec 0 + v 1 • coordVec 1) +
        (v 2 • (coordVec 2 + (2 * q 2) • coordVec 4) + v 3 • coordVec 3) := by
      funext i
      fin_cases i <;> simp [Lq, coordVec] <;> ring
    rw [hv]
    exact Submodule.add_mem_sup (Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩)
      (Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩)
  · apply sup_le
    · rw [Submodule.span_le]
      rintro w (rfl | rfl)
      · exact LinearMap.mem_range.mpr ⟨Pi.single 0 1, by
          funext i; fin_cases i <;> simp [Lq, coordVec]⟩
      · exact LinearMap.mem_range.mpr ⟨Pi.single 1 1, by
          funext i; fin_cases i <;> simp [Lq, coordVec]⟩
    · rw [Submodule.span_le]
      rintro w (rfl | rfl)
      · exact LinearMap.mem_range.mpr ⟨Pi.single 2 1, by
          funext i; fin_cases i <;> simp [Lq, coordVec]⟩
      · exact LinearMap.mem_range.mpr ⟨Pi.single 3 1, by
          funext i; fin_cases i <;> simp [Lq, coordVec]⟩

end OMA.Sol404545

open OMA.Sol404545 OMA.S_mo_404545 in
theorem OMA.solution : type_of% @OMA.S_mo_404545.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [F] <;> fun_prop
  · rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [P] <;> fun_prop
  · intro q
    funext i
    fin_cases i <;> rfl
  · exact ⟨0, by funext i; fin_cases i <;> simp [F]⟩
  · refine ⟨F ![0, 0, 1, 0], ⟨_, rfl⟩, ?_⟩
    rintro ⟨q, hq⟩
    have h2 := congrFun hq 2
    have h4 := congrFun hq 4
    simp [F] at h2 h4
    have e2 : q 2 = 2 := by linarith
    have e4 : q 2 ^ 2 = 2 := by linarith
    rw [e2] at e4
    norm_num at e4
  · intro q
    have hF2 : F q 2 = q 2 := rfl
    refine ⟨finrank_pair _ _ li1, finrank_pair _ _ (li2 _), inf_bot _, ?_, dot_zero _⟩
    rw [(hasFDerivAt_F q).fderiv, Sigma₁, Sigma₂, hF2]
    exact range_Lq q
  · intro γ _ _ _ _ t _
    rfl
  · intro γ hγ h0 _ hd t ht
    have hdiff : DifferentiableOn ℝ γ (Set.Icc 0 1) := hγ.differentiableOn (by simp)
    have hcomp : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ x 2 = γ 0 2 := by
      apply constant_of_derivWithin_zero (differentiableOn_pi.mp hdiff 2)
      intro x hx
      have hxI : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hx
      have hD : HasDerivWithinAt γ (derivWithin γ (Set.Icc 0 1) x) (Set.Icc 0 1) x :=
        (hdiff x hxI).hasDerivWithinAt
      have hD2 := (hasDerivWithinAt_pi.mp hD) 2
      rw [hD2.derivWithin (uniqueDiffOn_Icc zero_lt_one x hxI)]
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hd x hxI)
      rw [← hab]
      simp [coordVec]
    have h2 : γ t 2 = 0 := by
      rw [hcomp t ht, h0]
      rfl
    simp only [Sigma₂, h2, Pi.zero_apply]
