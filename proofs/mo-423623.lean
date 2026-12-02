import OMAStatements.S_mo_423623

open OMA.S_mo_423623

lemma hull_mem_of_weights {n : ℕ} (b s : ℝ) (w : Option (Fin n) → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) :
    (∑ i, w i • vertices n b s i) ∈ convexHull ℝ (Set.range (vertices n b s)) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => hw0 i) hw1
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

lemma coord_sum {n : ℕ} (b s : ℝ) (w : Option (Fin n) → ℝ) (k : Fin n) :
    (∑ i, w i • vertices n b s i) k = (∑ i, w i) * b + w (some k) * s := by
  rw [Finset.sum_apply, Fintype.sum_option, Fintype.sum_option]
  simp only [Pi.smul_apply, smul_eq_mul, vertices, mul_add, Finset.sum_add_distrib, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [add_mul, Finset.sum_mul]
  ring

lemma mem_hull_of_weights {n : ℕ} (b s : ℝ) (x : Fin n → ℝ) (w : Option (Fin n) → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hx : ∀ k, x k = b + w (some k) * s) :
    x ∈ convexHull ℝ (Set.range (vertices n b s)) := by
  have hxe : x = ∑ i, w i • vertices n b s i := by
    funext k
    rw [coord_sum, hw1, one_mul, hx k]
  rw [hxe]
  exact hull_mem_of_weights b s w hw0 hw1

theorem OMA.solution : type_of% @OMA.S_mo_423623.main := by
  intro n hn r
  have hr : r = (n : ℝ) / 2 := rfl
  clear_value r
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1 : 1 ≤ r := by rw [hr]; linarith
  have hr0 : 0 < r := by linarith
  refine ⟨?_, ?_⟩
  · intro v j
    cases v with
    | none =>
      show |(0 : ℝ)| ≤ r ∧ |(1 : ℝ)| ≤ r
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    | some i =>
      show |0 + (if i = j then r else 0)| ≤ r ∧ |1 + (if i = j then -r else 0)| ≤ r
      by_cases h : i = j
      · simp only [if_pos h]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · simp only [if_neg h]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · intro x hx
    have hx0 : ∀ j, 0 ≤ x j := fun j => (hx j).1
    have hx1 : ∀ j, x j ≤ 1 := fun j => (hx j).2
    by_cases hS : ∑ j, x j ≤ r
    · left
      refine mem_hull_of_weights 0 r x
        (fun o => Option.elim o (1 - (∑ j, x j) / r) (fun j => x j / r)) ?_ ?_ ?_
      · intro o
        cases o with
        | none =>
          show 0 ≤ 1 - (∑ j, x j) / r
          have : (∑ j, x j) / r ≤ 1 := (div_le_one hr0).mpr hS
          linarith
        | some j =>
          show 0 ≤ x j / r
          exact div_nonneg (hx0 j) hr0.le
      · rw [Fintype.sum_option]
        show 1 - (∑ j, x j) / r + ∑ j, x j / r = 1
        rw [← Finset.sum_div]
        ring
      · intro k
        show x k = 0 + x k / r * r
        rw [zero_add, div_mul_cancel₀ _ hr0.ne']
    · right
      have hS' : r < ∑ j, x j := lt_of_not_ge hS
      have hsum1 : ∑ j, (1 - x j) = (n : ℝ) - ∑ j, x j := by
        rw [Finset.sum_sub_distrib]
        simp
      refine mem_hull_of_weights 1 (-r) x
        (fun o => Option.elim o (1 - (∑ j, (1 - x j)) / r) (fun j => (1 - x j) / r)) ?_ ?_ ?_
      · intro o
        cases o with
        | none =>
          show 0 ≤ 1 - (∑ j, (1 - x j)) / r
          have h2 : ∑ j, (1 - x j) ≤ r := by
            rw [hsum1]
            have : (n : ℝ) = 2 * r := by rw [hr]; ring
            linarith
          have : (∑ j, (1 - x j)) / r ≤ 1 := (div_le_one hr0).mpr h2
          linarith
        | some j =>
          show 0 ≤ (1 - x j) / r
          exact div_nonneg (by linarith [hx1 j]) hr0.le
      · rw [Fintype.sum_option]
        show 1 - (∑ j, (1 - x j)) / r + ∑ j, (1 - x j) / r = 1
        rw [← Finset.sum_div]
        ring
      · intro k
        show x k = 1 + (1 - x k) / r * -r
        rw [mul_neg, div_mul_cancel₀ _ hr0.ne']
        ring
