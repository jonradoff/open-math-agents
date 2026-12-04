import OMAStatements.S_mo_463464

/-!
The Mexican hat wavelet with Addison's constant has unit energy.
Expand (1 - t^2)^2 exp(-t^2) into the Gaussian moments of degrees 0, 2, 4, which equal
Gamma(1/2), Gamma(3/2), Gamma(5/2) (Mathlib: integral_rpow_mul_exp_neg_rpow and
Real.Gamma_nat_add_half), so the integral is 3 sqrt(pi)/4, and the squared constant is
4/(3 sqrt(pi)).
-/

open Real MeasureTheory Set

namespace OMA.S_mo_463464.Pf

/-- Gaussian even moments on the positive half-line. -/
theorem half_moment (n : ℕ) :
    ∫ x in Ioi (0:ℝ), (x ^ 2) ^ n * Real.exp (-x ^ 2) = (1 / 2) * Real.Gamma (n + 1 / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((2 * n : ℕ) : ℝ)) two_pos
    (by have : (0:ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith)
  have e1 : ∀ x : ℝ, x ^ (((2 * n : ℕ)) : ℝ) * Real.exp (-x ^ (2:ℝ)) =
      (x ^ 2) ^ n * Real.exp (-x ^ 2) := by
    intro x
    rw [Real.rpow_natCast, Real.rpow_two, pow_mul]
  simp only [e1] at h
  rw [h]
  congr 2
  push_cast
  ring

/-- Gaussian even moments on the whole line. -/
theorem full_moment (n : ℕ) :
    ∫ x : ℝ, (x ^ 2) ^ n * Real.exp (-x ^ 2) = Real.Gamma (n + 1 / 2) := by
  have h := integral_comp_abs (f := fun x : ℝ => (x ^ 2) ^ n * Real.exp (-x ^ 2))
  simp only [sq_abs] at h
  rw [h, half_moment]
  ring

theorem moment_integrable (n : ℕ) :
    Integrable (fun x : ℝ => (x ^ 2) ^ n * Real.exp (-x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := ((2 * n : ℕ) : ℝ))
    (by have : (0:ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_natCast, pow_mul, neg_mul, one_mul]

theorem pointwise (t : ℝ) :
    (normConst * mexicanHat t) ^ 2 =
      normConst ^ 2 * ((t ^ 2) ^ 0 * Real.exp (-t ^ 2) - 2 * ((t ^ 2) ^ 1 * Real.exp (-t ^ 2))
        + (t ^ 2) ^ 2 * Real.exp (-t ^ 2)) := by
  unfold mexicanHat
  have hx : Real.exp (-t ^ 2 / 2) ^ 2 = Real.exp (-t ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, mul_pow, hx]
  ring

theorem expand :
    ∫ t : ℝ, ((t ^ 2) ^ 0 * Real.exp (-t ^ 2) - 2 * ((t ^ 2) ^ 1 * Real.exp (-t ^ 2))
        + (t ^ 2) ^ 2 * Real.exp (-t ^ 2)) =
      (∫ t : ℝ, (t ^ 2) ^ 0 * Real.exp (-t ^ 2)) - 2 * (∫ t : ℝ, (t ^ 2) ^ 1 * Real.exp (-t ^ 2))
        + ∫ t : ℝ, (t ^ 2) ^ 2 * Real.exp (-t ^ 2) := by
  rw [integral_add, integral_sub, integral_const_mul]
  · exact moment_integrable 0
  · exact (moment_integrable 1).const_mul 2
  · exact (moment_integrable 0).sub ((moment_integrable 1).const_mul 2)
  · exact moment_integrable 2

theorem gamma_values :
    Real.Gamma ((0:ℕ) + 1 / 2) = Real.sqrt Real.pi ∧
    Real.Gamma ((1:ℕ) + 1 / 2) = Real.sqrt Real.pi / 2 ∧
    Real.Gamma ((2:ℕ) + 1 / 2) = 3 * Real.sqrt Real.pi / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.Gamma_nat_add_half]; simp [Nat.doubleFactorial]
  · rw [Real.Gamma_nat_add_half]; simp [Nat.doubleFactorial]
  · rw [Real.Gamma_nat_add_half]; norm_num [Nat.doubleFactorial]

end OMA.S_mo_463464.Pf

open OMA.S_mo_463464 OMA.S_mo_463464.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_463464.main := by
  show ∫ t : ℝ, (normConst * mexicanHat t) ^ 2 = 1
  simp only [pointwise]
  rw [integral_const_mul, expand, full_moment, full_moment, full_moment]
  obtain ⟨g0, g1, g2⟩ := gamma_values
  rw [g0, g1, g2]
  have hq : (Real.pi ^ ((1:ℝ) / 4)) ^ 2 = Real.sqrt Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, Real.sqrt_eq_rpow]
    norm_num
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  unfold normConst
  rw [div_pow, mul_pow, hq, hs3]
  field_simp
  ring
