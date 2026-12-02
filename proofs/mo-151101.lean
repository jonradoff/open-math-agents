import OMAStatements.S_mo_151101

open MeasureTheory
open scoped Pointwise

namespace OMA.Sol151101

/-- Pointwise bound away from the half-size copy (only `n ≤ R` is used). -/
theorem ptOff (a b R n t : ℝ) (hn0 : 0 ≤ n) (hnR : n ≤ R) (ht : 0 ≤ t) :
    a * t + b * n * t ^ 2 ≤ (max b 0 * R + max a 0 / 2) * t ^ 2 + max a 0 / 2 := by
  have hA : 0 ≤ max a 0 := le_max_right _ _
  have hB : 0 ≤ max b 0 := le_max_right _ _
  have h1 : a * t ≤ max a 0 * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht
  have h2 : b * n * t ^ 2 ≤ max b 0 * n * t ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0) (sq_nonneg t)
  have h3 : max b 0 * n * t ^ 2 ≤ max b 0 * R * t ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnR hB) (sq_nonneg t)
  have h4 : max a 0 * t ≤ max a 0 / 2 * t ^ 2 + max a 0 / 2 := by
    have : 0 ≤ max a 0 * (t - 1) ^ 2 := mul_nonneg hA (sq_nonneg _)
    nlinarith [this]
  nlinarith [h1, h2, h3, h4]

/-- Pointwise bound on the half-size copy (`2 n ≤ R`): completing the square. -/
theorem ptOn (a b R n t : ℝ) (hR : 0 ≤ R) (hn0 : 0 ≤ n) (hnR : 2 * n ≤ R) (ht : 0 ≤ t) :
    a * t + b * n * t ^ 2 ≤ (max b 0 * R + max a 0 / 2) * t ^ 2 + max a 0 / 2
      - 4 * (max a 0 * (max b 0 * R) / (8 * (max a 0 + max b 0 * R))) := by
  have hA : 0 ≤ max a 0 := le_max_right _ _
  have hB : 0 ≤ max b 0 := le_max_right _ _
  have hBR : 0 ≤ max b 0 * R := mul_nonneg hB hR
  have h1 : a * t ≤ max a 0 * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht
  have h2 : b * n * t ^ 2 ≤ max b 0 * n * t ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0) (sq_nonneg t)
  have h3 : max b 0 * n * t ^ 2 ≤ max b 0 * (R / 2) * t ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hB) (sq_nonneg t)
  rcases eq_or_lt_of_le (add_nonneg hA hBR) with hs | hs
  · have hA0 : max a 0 = 0 := by linarith
    have hBR0 : max b 0 * R = 0 := by linarith
    have h5 : max b 0 * (R / 2) * t ^ 2 = 0 := by
      rw [show max b 0 * (R / 2) * t ^ 2 = (max b 0 * R) * t ^ 2 / 2 by ring, hBR0]; ring
    rw [← hs]
    simp only [mul_zero, div_zero, sub_zero]
    rw [hA0] at h1 ⊢
    rw [hBR0]
    nlinarith [h1, h2, h3, h5]
  · have hsne : max a 0 + max b 0 * R ≠ 0 := ne_of_gt hs
    have key : 4 * (max a 0 * (max b 0 * R) / (8 * (max a 0 + max b 0 * R)))
        = max a 0 / 2 - max a 0 ^ 2 / (2 * (max a 0 + max b 0 * R)) := by
      field_simp
      ring
    have hsq : 0 ≤ ((max a 0 + max b 0 * R) * t - max a 0) ^ 2 / (2 * (max a 0 + max b 0 * R)) := by
      positivity
    have hexp : ((max a 0 + max b 0 * R) * t - max a 0) ^ 2 / (2 * (max a 0 + max b 0 * R))
        = (max a 0 + max b 0 * R) / 2 * t ^ 2 - max a 0 * t
          + max a 0 ^ 2 / (2 * (max a 0 + max b 0 * R)) := by
      field_simp
      ring
    rw [key]
    nlinarith [h1, h2, h3, hsq, hexp]

end OMA.Sol151101

open OMA.Sol151101 in
theorem OMA.solution : type_of% @OMA.S_mo_151101.main := by
  intro C hCc hCv h0 hC1 R hR hCR a b f hf0 hfi hf1
  have hA : 0 ≤ max a 0 := le_max_right _ _
  have hB : 0 ≤ max b 0 := le_max_right _ _
  have hBR : 0 ≤ max b 0 * R := mul_nonneg hB hR
  -- the right-hand side is nonnegative (needed when the integrand is not integrable)
  have hRHS : 0 ≤ max a 0 + max b 0 * R
      - max a 0 * (max b 0 * R) / (8 * (max a 0 + max b 0 * R)) := by
    rcases eq_or_lt_of_le (add_nonneg hA hBR) with hs | hs
    · rw [← hs]; simp
    · have h8 : 0 < 8 * (max a 0 + max b 0 * R) := by positivity
      have : max a 0 * (max b 0 * R) / (8 * (max a 0 + max b 0 * R))
          ≤ (max a 0 + max b 0 * R) / 8 := by
        rw [div_le_iff₀ h8]
        nlinarith [mul_nonneg hA hBR, sq_nonneg (max a 0), sq_nonneg (max b 0 * R)]
      linarith
  have hfi' : Integrable f (volume.restrict C) := hfi
  have hCm : MeasurableSet C := hCc.isClosed.measurableSet
  have : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr (by rw [hC1]; exact ENNReal.one_ne_top)
  -- the half-size copy
  have hSC : (1 / 2 : ℝ) • C ⊆ C := by
    rintro x ⟨y, hy, rfl⟩
    exact hCv.smul_mem_of_zero_mem h0 hy ⟨by norm_num, by norm_num⟩
  have hSm : MeasurableSet ((1 / 2 : ℝ) • C) := (hCc.smul (1 / 2 : ℝ)).isClosed.measurableSet
  have hSvol : volume ((1 / 2 : ℝ) • C) = ENNReal.ofReal (1 / 4) := by
    rw [Measure.addHaar_smul, hC1, mul_one, finrank_euclideanSpace_fin]
    norm_num
  have hSreal : (volume.restrict C).real ((1 / 2 : ℝ) • C) = 1 / 4 := by
    rw [measureReal_restrict_apply hSm, Set.inter_eq_left.mpr hSC, measureReal_def, hSvol]
    norm_num
  have hCreal : (volume.restrict C).real Set.univ = 1 := by
    rw [measureReal_restrict_apply_univ, measureReal_def, hC1]
    norm_num
  -- the comparison function
  have hgi : Integrable (fun x => (max b 0 * R + max a 0 / 2) * f x + max a 0 / 2
      - ((1 / 2 : ℝ) • C).indicator
          (fun _ => 4 * (max a 0 * (max b 0 * R) / (8 * (max a 0 + max b 0 * R)))) x)
      (volume.restrict C) :=
    ((hfi'.const_mul _).add (integrable_const _)).sub ((integrable_const _).indicator hSm)
  have hpt : ∀ᵐ x ∂(volume.restrict C), a * Real.sqrt (f x) + b * ‖x‖ * f x ≤
      (max b 0 * R + max a 0 / 2) * f x + max a 0 / 2
      - ((1 / 2 : ℝ) • C).indicator
          (fun _ => 4 * (max a 0 * (max b 0 * R) / (8 * (max a 0 + max b 0 * R)))) x := by
    filter_upwards [hf0, ae_restrict_mem hCm] with x hfx hxC
    have hsq : f x = Real.sqrt (f x) ^ 2 := (Real.sq_sqrt hfx).symm
    have ht : 0 ≤ Real.sqrt (f x) := Real.sqrt_nonneg _
    by_cases hxS : x ∈ (1 / 2 : ℝ) • C
    · rw [Set.indicator_of_mem hxS]
      have hn : 2 * ‖x‖ ≤ R := by
        obtain ⟨y, hyC, hyx⟩ := hxS
        rw [← hyx, norm_smul]
        have := hCR y hyC
        norm_num
        linarith
      have := ptOn a b R ‖x‖ (Real.sqrt (f x)) hR (norm_nonneg x) hn ht
      rw [← hsq] at this
      exact this
    · rw [Set.indicator_of_notMem hxS, sub_zero]
      have := ptOff a b R ‖x‖ (Real.sqrt (f x)) (norm_nonneg x) (hCR x hxC) ht
      rw [← hsq] at this
      exact this
  by_cases hint : Integrable (fun x => a * Real.sqrt (f x) + b * ‖x‖ * f x) (volume.restrict C)
  swap
  · rw [integral_undef hint]
    exact hRHS
  refine (integral_mono_ae hint hgi hpt).trans (le_of_eq ?_)
  have i1 : Integrable (fun x => (max b 0 * R + max a 0 / 2) * f x) (volume.restrict C) :=
    hfi'.const_mul _
  have i2 : Integrable (fun _ : S_mo_151101.Plane => max a 0 / 2) (volume.restrict C) :=
    integrable_const _
  have i12 : Integrable (fun x => (max b 0 * R + max a 0 / 2) * f x + max a 0 / 2)
      (volume.restrict C) := i1.add i2
  have i3 : Integrable (fun x => ((1 / 2 : ℝ) • C).indicator
      (fun _ => 4 * (max a 0 * (max b 0 * R) / (8 * (max a 0 + max b 0 * R)))) x)
      (volume.restrict C) := (integrable_const _).indicator hSm
  rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const,
    integral_indicator hSm, setIntegral_const, hSreal, hCreal, hf1, smul_eq_mul, smul_eq_mul]
  ring
