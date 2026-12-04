import OMAStatements.S_mo_290624

open MeasureTheory Set

namespace OMA.P_mo_290624

open OMA.S_mo_290624

instance sfU : SigmaFinite uniform01 := by
  unfold uniform01; infer_instance

lemma key (upper : Bool) (P : Prop) [Decidable P] (t a b : ℝ) :
    uniform01 {r : ℝ | passes upper t (a + if P then 1 else r) ∧
      passes upper t (b + if P then 1 else r)} = factor upper (decide P) t a b := by
  unfold uniform01 factor
  rw [Measure.restrict_apply' measurableSet_Ioc]
  by_cases hP : P
  · simp only [hP, if_true, decide_true]
    split_ifs with h
    · have hs : {r : ℝ | passes upper t (a + 1) ∧ passes upper t (b + 1)} = Set.univ := by
        ext r; simp [h]
      rw [hs, Set.univ_inter, Real.volume_Ioc]; simp
    · have hs : {r : ℝ | passes upper t (a + 1) ∧ passes upper t (b + 1)} = ∅ := by
        ext r; simp [h]
      rw [hs, Set.empty_inter, measure_empty]
  · simp only [hP, if_false, decide_false]
    cases upper
    · simp only [passes, Bool.false_eq_true, if_false]
      have hs : {r : ℝ | t < a + r ∧ t < b + r} ∩ Ioc 0 1 =
          Ioc (max 0 (max (t - a) (t - b))) 1 := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, max_lt_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          exact ⟨⟨h3, by linarith, by linarith⟩, h4⟩
        · rintro ⟨⟨h3, h1, h2⟩, h4⟩
          exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
      rw [hs, Real.volume_Ioc]
    · simp only [passes, if_true, Bool.false_eq_true, if_false]
      have hs : {r : ℝ | a + r ≤ t ∧ b + r ≤ t} ∩ Ioc 0 1 =
          Ioc 0 (min 1 (min (t - a) (t - b))) := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, le_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          exact ⟨h3, h4, by linarith, by linarith⟩
        · rintro ⟨h3, h4, h1, h2⟩
          exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
      rw [hs, Real.volume_Ioc, sub_zero]

end OMA.P_mo_290624

open Classical OMA.S_mo_290624 in
theorem OMA.solution : type_of% @OMA.S_mo_290624.main := by
  intro p q k _ _ upper t
  congr 1
  funext H y
  have hset : {x : Fin p → ℝ | ∀ v, passes upper t (rowSum H y x v)} =
      if (∀ j : Fin q, passes upper t (otherSum H y (.inr (.inr j)))) then
        Set.univ.pi (fun j : Fin p => {r : ℝ |
          passes upper t (otherSum H y (.inl j) + if paired j ∈ H then 1 else r) ∧
          passes upper t (otherSum H y (.inr (.inl j)) + if paired j ∈ H then 1 else r)})
      else ∅ := by
    split_ifs with hC
    · ext x
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Sum.forall, rowSum,
        add_zero]
      constructor
      · rintro ⟨h1, h2, _⟩ j
        exact ⟨h1 j, h2 j⟩
      · intro h
        exact ⟨fun j => (h j).1, fun j => (h j).2, hC⟩
    · ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hC
      intro j
      have := h (.inr (.inr j))
      simpa [rowSum] using this
  rw [hset]
  split_ifs with hC
  · rw [Measure.pi_pi]
    exact Finset.prod_congr rfl fun j _ => OMA.P_mo_290624.key _ _ _ _ _
  · simp
