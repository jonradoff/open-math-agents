import OMAStatements.S_mo_346628

/-!
# mo-346628: the explicit occupancy bound holds

Write `F` for the outcomes with fewer than `k` bins holding at least `r` balls, and
`X = m * 2^(r-1) / (m - k + 1)`.

* An outcome in `F` has at least `m - k + 1` bins with load below `r`, so
  `(m - k + 1) * |F|` is at most the number of pairs `(a, b)` with `load a b < r` (Markov).
* `1[l < r] <= 2^(r-1) * (1/2)^l` for every `l` (`indicator_le`).
* `(1/2)^(load a b)` is the product over throws of `w (a i)` with `w b = 1/2` and `w c = 1`
  otherwise, so summing over all outcomes gives `(m - 1/2)^N` (`sum_half_pow`).
* Hence `|F| <= X * m^N * (1 - 1/(2m))^N <= X * m^N * exp(-N/(2m)) <= δ * m^N`, the last step
  because `N >= 2 m log(X/δ)` by the ceiling.
-/

namespace Sol346628

open Finset OMA.S_mo_346628

lemma half_pow_eq_prod {m N : ℕ} (a : Fin N → Fin m) (b : Fin m) :
    ((1:ℝ)/2) ^ (load a b) = ∏ i, (if a i = b then (1:ℝ)/2 else 1) := by
  rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
  rfl

lemma sum_weight (m : ℕ) (b : Fin m) :
    ∑ c : Fin m, (if c = b then (1:ℝ)/2 else 1) = (m:ℝ) - 1/2 := by
  have h : ∀ c : Fin m, (if c = b then (1:ℝ)/2 else 1) = 1 - (if c = b then (1:ℝ)/2 else 0) := by
    intro c; split_ifs <;> norm_num
  simp_rw [h]
  rw [sum_sub_distrib, sum_ite_eq']
  simp

lemma sum_half_pow (m N : ℕ) (b : Fin m) :
    ∑ a : Fin N → Fin m, ((1:ℝ)/2) ^ (load a b) = ((m:ℝ) - 1/2) ^ N := by
  simp_rw [half_pow_eq_prod]
  rw [← sum_weight m b, Fintype.sum_pow]

lemma indicator_le (r l : ℕ) :
    (if l < r then (1:ℝ) else 0) ≤ 2 ^ (r - 1) * ((1:ℝ)/2) ^ l := by
  split_ifs with h
  · have h1 : l ≤ r - 1 := by omega
    have h2 : ((1:ℝ)/2) ^ (r-1) ≤ ((1:ℝ)/2) ^ l :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
    calc (1:ℝ) = 2 ^ (r-1) * ((1:ℝ)/2) ^ (r-1) := by
          rw [← mul_pow]; norm_num
      _ ≤ 2 ^ (r - 1) * ((1:ℝ)/2) ^ l := by
          apply mul_le_mul_of_nonneg_left h2; positivity
  · positivity

lemma fail_bound (m k r N : ℕ) (hk : k ≤ m) :
    ((univ.filter fun a : Fin N → Fin m => ¬ k ≤ occupied r a).card : ℝ) * ((m:ℝ) - k + 1)
      ≤ m * 2 ^ (r - 1) * ((m:ℝ) - 1/2) ^ N := by
  set F := univ.filter fun a : Fin N → Fin m => ¬ k ≤ occupied r a with hF
  have key : ∀ a ∈ F, ((m:ℝ) - k + 1) ≤ ∑ b : Fin m, (if load a b < r then (1:ℝ) else 0) := by
    intro a ha
    simp only [F, mem_filter, mem_univ, true_and, not_le] at ha
    rw [sum_boole]
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun b => r ≤ load a b)
    simp only [card_univ, Fintype.card_fin, not_le] at hc
    unfold occupied at ha
    have h1 : m - k + 1 ≤ (univ.filter fun b => load a b < r).card := by omega
    have h2 : ((m - k + 1 : ℕ) : ℝ) ≤ ((univ.filter fun b => load a b < r).card : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one] at h2
    exact h2
  calc (F.card : ℝ) * ((m:ℝ) - k + 1) = ∑ a ∈ F, ((m:ℝ) - k + 1) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ F, ∑ b : Fin m, (if load a b < r then (1:ℝ) else 0) := sum_le_sum key
    _ ≤ ∑ a, ∑ b : Fin m, (if load a b < r then (1:ℝ) else 0) := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intros
        apply sum_nonneg
        intros
        split_ifs <;> norm_num
    _ = ∑ b : Fin m, ∑ a, (if load a b < r then (1:ℝ) else 0) := sum_comm
    _ ≤ ∑ b : Fin m, ∑ a : Fin N → Fin m, 2 ^ (r - 1) * ((1:ℝ)/2) ^ (load a b) := by
        apply sum_le_sum; intro b _; apply sum_le_sum; intro a _; exact indicator_le _ _
    _ = ∑ b : Fin m, 2 ^ (r-1) * ((m:ℝ) - 1/2) ^ N := by
        apply sum_congr rfl; intro b _; rw [← mul_sum, sum_half_pow]
    _ = m * 2 ^ (r - 1) * ((m:ℝ) - 1/2) ^ N := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma pow_le_exp (m N : ℕ) (hm : 0 < m) :
    ((m:ℝ) - 1/2) ^ N ≤ (m:ℝ) ^ N * Real.exp (-(N:ℝ) / (2 * m)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0:ℝ) < m := by linarith
  have e1 : (m:ℝ) - 1/2 = m * (-(1 / (2 * m)) + 1) := by field_simp; ring
  have e2 : 0 ≤ -(1 / (2 * (m:ℝ))) + 1 := by
    have : 1 / (2 * (m:ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have e3 : Real.exp (-(N:ℝ) / (2 * m)) = Real.exp (-(1 / (2 * m))) ^ N := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e1, mul_pow, e3]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ e2 (Real.add_one_le_exp _) N

end Sol346628

open Finset OMA.S_mo_346628 Sol346628 in
theorem OMA.solution : type_of% @OMA.S_mo_346628.main := by
  intro m k r δ hm hk hδ hδ1 N hN
  set F := univ.filter fun a : Fin N → Fin m => ¬ k ≤ occupied r a with hF
  set S := univ.filter fun a : Fin N → Fin m => k ≤ occupied r a with hS
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0:ℝ) < m := by linarith
  have hkm : (0:ℝ) < (m:ℝ) - k + 1 := by
    have : (k:ℝ) ≤ m := by exact_mod_cast hk
    linarith
  have hcard : (S.card : ℝ) + F.card = (m:ℝ) ^ N := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N → Fin m)))
      (fun a => k ≤ occupied r a)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast this
  -- the threshold
  set X : ℝ := (m:ℝ) * 2 ^ (r - 1) / ((m:ℝ) - k + 1) with hX
  have hXpos : 0 < X := by positivity
  have hcast : ((↑(m - k + 1) : ℝ)) = (m:ℝ) - k + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]
  have hL : 2 * (m:ℝ) * Real.log (X / δ) ≤ N := by
    have h1 := Nat.le_ceil (2 * (m : ℝ) * Real.log (((m : ℝ) * 2 ^ (r - 1)) /
      ((↑(m - k + 1) : ℝ) * δ)))
    have h2 : ((sufficientThrows m k r δ : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    unfold sufficientThrows at h2
    rw [hcast] at h1 h2
    rw [hX, div_div]
    linarith
  have hexp : Real.exp (-(N:ℝ) / (2 * m)) ≤ δ / X := by
    have h1 : Real.log (X / δ) ≤ (N:ℝ) / (2 * m) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc Real.exp (-(N:ℝ) / (2 * m)) ≤ Real.exp (-Real.log (X / δ)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_div]; linarith
      _ = δ / X := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hfail := fail_bound m k r N hk
  have hpe := pow_le_exp m N hm
  have hFle : (F.card : ℝ) ≤ δ * (m:ℝ) ^ N := by
    have hmN : (0:ℝ) < (m:ℝ) ^ N := by positivity
    have step : (F.card : ℝ) * ((m:ℝ) - k + 1) ≤ δ * (m:ℝ) ^ N * ((m:ℝ) - k + 1) := by
      calc (F.card : ℝ) * ((m:ℝ) - k + 1) ≤ m * 2 ^ (r - 1) * ((m:ℝ) - 1/2) ^ N := hfail
        _ ≤ m * 2 ^ (r - 1) * ((m:ℝ) ^ N * Real.exp (-(N:ℝ) / (2 * m))) := by
            apply mul_le_mul_of_nonneg_left hpe; positivity
        _ ≤ m * 2 ^ (r - 1) * ((m:ℝ) ^ N * (δ / X)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hexp hmN.le
        _ = δ * (m:ℝ) ^ N * ((m:ℝ) - k + 1) := by
            rw [hX]; field_simp
    exact le_of_mul_le_mul_right step hkm
  unfold successProbability
  have hmN : (0:ℝ) < (m:ℝ) ^ N := by positivity
  rw [le_div_iff₀ hmN]
  change (1 - δ) * (m:ℝ) ^ N ≤ (S.card : ℝ)
  linarith
