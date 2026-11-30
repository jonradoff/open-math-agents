import OMAStatements.S_mo_338236

namespace OMA.P_mo_338236

/-- Bertrand's postulate, iterated: the `j`-th prime (0-indexed) is at most `2 ^ (j + 1)`. -/
lemma nth_prime_le_two_pow (j : ℕ) : Nat.nth Nat.Prime j ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ j ih =>
    have hpos : Nat.nth Nat.Prime j ≠ 0 := (Nat.prime_nth_prime j).ne_zero
    obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hpos
    have hq' : Nat.nth Nat.Prime (j + 1) ≤ q := by
      by_contra hcon
      have := Nat.le_nth_of_lt_nth_succ (not_le.mp hcon) hq
      omega
    calc Nat.nth Nat.Prime (j + 1) ≤ q := hq'
      _ ≤ 2 * Nat.nth Nat.Prime j := hle
      _ ≤ 2 * 2 ^ (j + 1) := by omega
      _ = 2 ^ (j + 1 + 1) := by ring

/-- The reciprocals of the primes, listed by `Nat.nth`, are not summable. -/
lemma not_summable_inv_nth_prime :
    ¬ Summable (fun j : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)) := by
  intro h
  apply not_summable_one_div_on_primes
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    Nat.nth_injective Nat.infinite_setOfPred_prime
  rw [← hinj.summable_iff]
  · convert h using 1
    funext j
    simp [Set.indicator, Nat.prime_nth_prime]
  · intro x hx
    rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime] at hx
    exact Set.indicator_of_notMem hx _

/-- The key pointwise bound: `1 / p_j ≤ (j + 2) * p_j ^ (-(j + 2) / (j + 1))`. -/
lemma term_lower (j : ℕ) :
    (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) ≤
      ((j + 2 : ℕ) : ℝ) * ((Nat.nth Nat.Prime j : ℝ) ^ (-((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) := by
  set x : ℝ := (Nat.nth Nat.Prime j : ℝ) with hx
  have hx2 : (2 : ℝ) ≤ x := by
    have := (Nat.prime_nth_prime j).two_le
    rw [hx]; exact_mod_cast this
  have hxpos : 0 < x := by linarith
  have hxle : x ≤ (2 : ℝ) ^ (j + 1) := by
    rw [hx]; exact_mod_cast nth_prime_le_two_pow j
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  -- exponent split
  have hexp : -((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) = (-1 : ℝ) + -(((j + 1 : ℕ) : ℝ)⁻¹) := by
    field_simp
    push_cast
    ring
  rw [hexp, Real.rpow_add hxpos, Real.rpow_neg_one, Real.rpow_neg hxpos.le]
  -- x ^ (1/(j+1)) ≤ 2
  have hroot : x ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ 2 := by
    have h1 : x ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ ((2 : ℝ) ^ (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow hxpos.le hxle (by positivity)
    rwa [Real.pow_rpow_inv_natCast (by norm_num) (by omega)] at h1
  have hrootpos : 0 < x ^ (((j + 1 : ℕ) : ℝ)⁻¹) := Real.rpow_pos_of_pos hxpos _
  have hjr : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  rw [one_div]
  have hinv : (2 : ℝ)⁻¹ ≤ (x ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹ := by
    rw [inv_le_inv₀ (by norm_num) hrootpos]; exact hroot
  have hxinv : 0 < x⁻¹ := inv_pos.mpr hxpos
  calc x⁻¹ = 2 * x⁻¹ * (2 : ℝ)⁻¹ := by ring
    _ ≤ ((j + 2 : ℕ) : ℝ) * x⁻¹ * (x ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹ := by
      apply mul_le_mul _ hinv (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_right hjr hxinv.le
    _ = ((j + 2 : ℕ) : ℝ) * (x⁻¹ * (x ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹) := by ring

end OMA.P_mo_338236

open OMA.P_mo_338236 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338236.main) := by
  rintro ⟨-, hs⟩
  apply not_summable_inv_nth_prime
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hs.abs
  show (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) ≤
    |(-1 : ℝ) ^ (j + 2) * ((j + 2 : ℕ) : ℝ) *
      ((Nat.nth Nat.Prime (j + 2 - 1 - 1) : ℝ) ^ (-((j + 2 : ℕ) : ℝ) / ((j + 2 - 1 : ℕ) : ℝ)))|
  have e1 : j + 2 - 1 - 1 = j := by omega
  have e2 : j + 2 - 1 = j + 1 := by omega
  rw [e1, e2, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ)),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact term_lower j
