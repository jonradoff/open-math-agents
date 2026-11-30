import OMAStatements.S_mo_156106

open Finset

namespace OMA.P_mo_156106

open OMA.S_mo_156106

/-- Total count: every nondecreasing tuple has sum at most `r * n`. -/
lemma total_ge (r n m : ℕ) (hm : r * m ≤ n + 1) :
    m ^ r ≤ ∑ w ∈ range (r * n + 1), p w n r := by
  classical
  set S := (Fintype.piFinset fun _ : Fin r => range (n + 1)).filter
    (fun f => ∀ i j : Fin r, i ≤ j → f i ≤ f j) with hS
  have hsum : S.card = ∑ w ∈ range (r * n + 1), p w n r := by
    rw [card_eq_sum_card_fiberwise (f := fun f => ∑ i, f i) (t := range (r * n + 1))]
    · refine sum_congr rfl fun w _ => ?_
      unfold p
      rw [hS, filter_filter]
    · intro f hf
      have hf' : f ∈ S := hf
      rw [hS, mem_filter, Fintype.mem_piFinset] at hf'
      simp only [coe_range, Set.mem_Iio]
      have : ∑ i, f i ≤ ∑ _i : Fin r, n :=
        sum_le_sum fun i _ => Nat.lt_succ_iff.1 (mem_range.1 (hf'.1 i))
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
      omega
  have hc : m ^ r = (Fintype.piFinset fun _ : Fin r => range m).card := by
    rw [Fintype.card_piFinset_const, card_range]
  rw [← hsum, hc]
  refine card_le_card_of_injOn (fun g i => i.val * m + g i) ?_ ?_
  · intro g hg
    have hg' := Fintype.mem_piFinset.1 hg
    have hlt : ∀ i : Fin r, g i < m := fun i => mem_range.1 (hg' i)
    simp only [hS, coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset, mem_range]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h1 := hlt i
      have h2 : (i.val + 1) * m ≤ r * m := Nat.mul_le_mul_right m i.isLt
      nlinarith
    · rcases eq_or_lt_of_le hij with h | h
      · rw [h]
      · have h1 := hlt i
        have h3 : i.val + 1 ≤ j.val := h
        have h2 : (i.val + 1) * m ≤ j.val * m := Nat.mul_le_mul_right m h3
        nlinarith
  · intro g _ g' _ h
    funext i
    have := congrFun h i
    simp only at this
    omega

/-- A nondecreasing tuple with fixed sum is fixed by all entries but the last. -/
lemma fiber_le (k w n : ℕ) : p w n (k + 1) ≤ (n + 1) ^ k := by
  classical
  unfold p
  have hc : (n + 1) ^ k = (Fintype.piFinset fun _ : Fin k => range (n + 1)).card := by
    rw [Fintype.card_piFinset_const, card_range]
  rw [hc]
  refine card_le_card_of_injOn (fun f i => f (Fin.castSucc i)) ?_ ?_
  · intro f hf
    simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hf
    rw [mem_coe, Fintype.mem_piFinset]
    exact fun i => hf.1 _
  · intro f hf g hg h
    simp only [coe_filter, Set.mem_ofPred_eq] at hf hg
    have hfg : ∀ i : Fin k, f (Fin.castSucc i) = g (Fin.castSucc i) := fun i => congrFun h i
    have hs1 := hf.2.2
    have hs2 := hg.2.2
    rw [Fin.sum_univ_castSucc] at hs1 hs2
    have hsame : ∑ i : Fin k, f (Fin.castSucc i) = ∑ i : Fin k, g (Fin.castSucc i) :=
      sum_congr rfl fun i _ => hfg i
    have hlast : f (Fin.last k) = g (Fin.last k) := by omega
    funext i
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast i => exact hfg i

/-- The middle count is positive: half the entries 0, half equal to n. -/
lemma mid_pos (s n : ℕ) : 0 < p (n * s) n (2 * s) := by
  classical
  unfold p
  refine card_pos.2 ⟨fun i => if i.val < s then 0 else n, ?_⟩
  simp only [mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨fun i => by split_ifs <;> omega, fun i j hij => ?_, ?_⟩
  · have : i.val ≤ j.val := hij
    split_ifs <;> omega
  · rw [Fin.sum_univ_eq_sum_range (fun i => if i < s then 0 else n) (2 * s), two_mul,
      sum_range_add]
    rw [sum_eq_zero fun x hx => if_pos (mem_range.1 hx)]
    simp [mul_comm]

end OMA.P_mo_156106

open OMA.S_mo_156106 OMA.P_mo_156106 in
theorem OMA.solution : type_of% @OMA.S_mo_156106.main := by
  intro s hs
  obtain ⟨k, hk⟩ : ∃ k, 2 * s = k + 1 := ⟨2 * s - 1, by omega⟩
  set r := 2 * s with hr
  have hr0 : 0 < r := by omega
  have hC : (0 : ℝ) < ((2 * r : ℕ) : ℝ) ^ k := by positivity
  have hlow : Filter.Tendsto (fun n : ℕ => (((n + 1) / r : ℕ) : ℝ) / ((2 * r : ℕ) : ℝ) ^ k)
      Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.atTop_div_const hC (tendsto_natCast_atTop_atTop.comp ?_)
    refine Filter.tendsto_atTop_atTop.2 fun b => ⟨b * r, fun n hn => ?_⟩
    rw [Nat.le_div_iff_mul_le hr0]
    omega
  refine Filter.tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [Filter.eventually_ge_atTop r] with n hn
  set m := (n + 1) / r with hmdef
  have hm1 : 1 ≤ m := by rw [hmdef, Nat.le_div_iff_mul_le hr0]; omega
  have hrm : r * m ≤ n + 1 := Nat.mul_div_le (n + 1) r
  have hup : n + 1 < r * (m + 1) := Nat.lt_mul_div_succ (n + 1) hr0
  have hnum := total_ge r n m hrm
  have hrn : 2 * n * s = r * n := by rw [hr]; ring
  rw [hrn]
  have hDpos : 0 < p (n * s) n r := mid_pos s n
  have hDle : p (n * s) n r ≤ (n + 1) ^ k := by rw [hk]; exact fiber_le k (n * s) n
  have hnm : n + 1 ≤ 2 * r * m := by nlinarith
  have key : m * p (n * s) n r ≤ (∑ w ∈ range (r * n + 1), p w n r) * (2 * r) ^ k := by
    calc m * p (n * s) n r ≤ m * (n + 1) ^ k := Nat.mul_le_mul_left m hDle
      _ ≤ m * (2 * r * m) ^ k := Nat.mul_le_mul_left m (Nat.pow_le_pow_left hnm k)
      _ = m ^ (k + 1) * (2 * r) ^ k := by ring
      _ ≤ (∑ w ∈ range (r * n + 1), p w n r) * (2 * r) ^ k := by
          rw [← hk]
          exact Nat.mul_le_mul_right _ hnum
  have hDr : (0 : ℝ) < (p (n * s) n r : ℝ) := by exact_mod_cast hDpos
  rw [← Nat.cast_sum, div_le_div_iff₀ (by positivity) hDr]
  exact_mod_cast key
