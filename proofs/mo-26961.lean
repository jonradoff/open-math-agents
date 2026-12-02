import OMAStatements.S_mo_26961

namespace Sol26961

open OMA.S_mo_26961 Filter Topology Finset

theorem visits_succ (L : ℕ) (p : ℕ → ℝ) (n j : ℕ) :
    visits L p (n+1) j = if j < L then
      (if j = 0 then 1 + (1 - p 0) * visits L p n 0
       else p (j-1) * visits L p n (j-1)) +
      (1 - p (j+1)) * visits L p n (j+1)
    else 0 := by
  rw [visits]

theorem visits_zero (L : ℕ) (p : ℕ → ℝ) (j : ℕ) : visits L p 0 j = 0 := by
  rw [visits]

theorem visits_ge (L : ℕ) (p : ℕ → ℝ) (n j : ℕ) (hj : L ≤ j) : visits L p n j = 0 := by
  cases n with
  | zero => exact visits_zero L p j
  | succ n => rw [visits_succ, if_neg (by omega)]

/-- Flow balance on the block of sites `0, …, j`: one step adds the new start, removes what jumps
right out of `j` and adds what jumps left into `j` from `j+1`. -/
theorem block_step (L : ℕ) (p : ℕ → ℝ) : ∀ j, j < L → ∀ n,
    ∑ i ∈ range (j+1), visits L p (n+1) i =
      1 + ∑ i ∈ range (j+1), visits L p n i - p j * visits L p n j +
        (1 - p (j+1)) * visits L p n (j+1) := by
  intro j
  induction j with
  | zero =>
    intro h n
    rw [sum_range_one, sum_range_one, visits_succ, if_pos h, if_pos rfl]
    ring
  | succ j ih =>
    intro h n
    rw [sum_range_succ, ih (by omega) n, sum_range_succ (fun i => visits L p n i) (j+1), visits_succ,
      if_pos h, if_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    ring

end Sol26961

open Sol26961 OMA.S_mo_26961 Filter Topology Finset in
theorem OMA.solution : type_of% @OMA.S_mo_26961.main := by
  intro L p m hp hm j hj
  have hnn : ∀ n i, 0 ≤ visits L p n i := by
    intro n
    induction n with
    | zero => intro i; rw [visits_zero]
    | succ n ih =>
      intro i
      have ht : ∀ k, 0 ≤ (1 - p k) * visits L p n k := by
        intro k
        by_cases hk : k < L
        · exact mul_nonneg (by linarith [(hp k hk).2]) (ih k)
        · rw [visits_ge L p n k (by omega), mul_zero]
      rw [visits_succ]
      split_ifs with h1 h2
      · have := ht 0
        have := ht (i+1)
        linarith
      · have := mul_nonneg (hp (i-1) (by omega)).1.le (ih (i-1))
        have := ht (i+1)
        linarith
      · exact le_refl 0
  have hterm : ∀ n k, 0 ≤ (1 - p k) * visits L p n k := by
    intro n k
    by_cases hk : k < L
    · exact mul_nonneg (by linarith [(hp k hk).2]) (hnn n k)
    · rw [visits_ge L p n k (by omega), mul_zero]
  have hS : Tendsto (fun n => ∑ i ∈ range (j+1), visits L p n i) atTop
      (𝓝 (∑ i ∈ range (j+1), m i)) :=
    tendsto_finsetSum _ (fun i _ => hm i)
  have h1 : Tendsto (fun n => ∑ i ∈ range (j+1), visits L p (n+1) i) atTop
      (𝓝 (∑ i ∈ range (j+1), m i)) :=
    hS.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => ∑ i ∈ range (j+1), visits L p (n+1) i) atTop
      (𝓝 (1 + ∑ i ∈ range (j+1), m i - p j * m j + (1 - p (j+1)) * m (j+1))) := by
    refine Tendsto.congr (fun n => (block_step L p j hj n).symm) ?_
    exact ((tendsto_const_nhds.add hS).sub ((hm j).const_mul _)).add ((hm (j+1)).const_mul _)
  have heq := tendsto_nhds_unique h1 h2
  have hm1 : 0 ≤ (1 - p (j+1)) * m (j+1) :=
    ge_of_tendsto' ((hm (j+1)).const_mul _) (fun n => hterm n (j+1))
  have hprod : p j * m j = 1 + (1 - p (j+1)) * m (j+1) := by linarith
  have hpos : m j ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    linarith
  rw [eq_div_iff hpos]
  linarith
