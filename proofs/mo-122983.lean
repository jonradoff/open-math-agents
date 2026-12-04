import OMAStatements.S_mo_122983

/-!
Capacity of the Bernoulli-parameter channel under the constraint `E[X] = a`.

Proof. For `x ∈ [0,1]` and any `a ∈ [0,1]` (with Mathlib's `log 0 = 0`, `t / 0 = 0`):
`x log (x/a) ≤ -x log a` and `(1-x) log ((1-x)/(1-a)) ≤ -(1-x) log (1-a)` because `log x ≤ 0`.
So `klBern x a ≤ x (-log a) + (1-x) (-log (1-a))`, an affine function of `x` whose integral
against an admissible law (mean `a`) is `h(a)`. The two-point law `(1-a) δ₀ + a δ₁` attains `h(a)`.
-/

namespace OMA.S_mo_122983.Pf

open MeasureTheory

/-- `x log (x/a) ≤ -x log a` on `[0,1]`, for every real `a`. -/
lemma term_le (x a : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * Real.log (x / a) ≤ x * (-Real.log a) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [Real.log_div hx ha]
  have h1 : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
  nlinarith

/-- Pointwise affine upper bound for the Bernoulli divergence. -/
lemma klBern_le (x a : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    klBern x a ≤ x * (-Real.log a) + (1 - x) * (-Real.log (1 - a)) := by
  unfold klBern
  have h1 := term_le x a hx0 hx1
  have h2 := term_le (1 - x) (1 - a) (by linarith) (by linarith)
  linarith

/-- The binary entropy in the form used below. -/
lemma binEntropy_eq (a : ℝ) :
    Real.binEntropy a = a * (-Real.log a) + (1 - a) * (-Real.log (1 - a)) := by
  simp [Real.binEntropy, Real.log_inv]

/-- Upper bound: every admissible law has mutual information at most `h(a)`. -/
lemma upper (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (μ : Measure ℝ) (hμ : Admissible a μ) :
    mutualInfo μ ≤ Real.binEntropy a := by
  obtain ⟨hprob, hsupp, hmean⟩ := hμ
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact hsupp
  have hint : Integrable (fun x : ℝ => x) μ := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hm : ∫ x, x ∂μ = a := hmean
  have e : (fun x : ℝ => x * (-Real.log a) + (1 - x) * (-Real.log (1 - a))) =
      fun x => x * (Real.log (1 - a) - Real.log a) + (-Real.log (1 - a)) := by
    funext x
    ring
  have hgi : Integrable (fun x : ℝ => x * (-Real.log a) + (1 - x) * (-Real.log (1 - a))) μ := by
    rw [e]
    exact (hint.mul_const _).add (integrable_const _)
  have hg : ∫ x, (x * (-Real.log a) + (1 - x) * (-Real.log (1 - a))) ∂μ =
      Real.binEntropy a := by
    rw [e, integral_add (hint.mul_const _) (integrable_const _), integral_mul_const,
      integral_const, hm, binEntropy_eq]
    simp
    ring
  unfold mutualInfo
  rw [hmean]
  by_cases hi : Integrable (fun x => klBern x a) μ
  · calc ∫ x, klBern x a ∂μ
        ≤ ∫ x, (x * (-Real.log a) + (1 - x) * (-Real.log (1 - a))) ∂μ := by
          refine integral_mono_ae hi hgi ?_
          filter_upwards [hae] with x hx
          exact klBern_le x a hx.1 hx.2
      _ = Real.binEntropy a := hg
  · rw [integral_undef hi]
    exact Real.binEntropy_nonneg ha.1 ha.2

/-- The two-point law `(1-a) δ₀ + a δ₁`. -/
noncomputable def twoPt (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - a) • Measure.dirac (0 : ℝ) + ENNReal.ofReal a • Measure.dirac (1 : ℝ)

lemma integral_twoPt (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(twoPt a) = (1 - a) * f 0 + a * f 1 := by
  have h0 : 0 ≤ a := ha.1
  have h1 : 0 ≤ 1 - a := by linarith [ha.2]
  unfold twoPt
  rw [integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]

lemma twoPt_admissible (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) : Admissible a (twoPt a) := by
  have h0 : 0 ≤ a := ha.1
  have h1 : 0 ≤ 1 - a := by linarith [ha.2]
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp only [twoPt, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h1 h0]
    simp
  · simp [twoPt]
  · unfold mean
    rw [integral_twoPt a ha]
    ring

lemma twoPt_mutualInfo (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    mutualInfo (twoPt a) = Real.binEntropy a := by
  have hm : mean (twoPt a) = a := (twoPt_admissible a ha).2.2
  unfold mutualInfo
  rw [hm, integral_twoPt a ha (fun x => klBern x a), binEntropy_eq]
  simp [klBern, Real.log_inv]
  ring

end OMA.S_mo_122983.Pf

open OMA.S_mo_122983 OMA.S_mo_122983.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_122983.main := by
  intro a ha
  refine ⟨⟨twoPt a, twoPt_admissible a ha, twoPt_mutualInfo a ha⟩, ?_⟩
  rintro I ⟨μ, hμ, rfl⟩
  exact upper a ha μ hμ
