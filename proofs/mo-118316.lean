import OMAStatements.S_mo_118316

open MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace OMA.P_mo_118316

abbrev V := EuclideanSpace ℝ (Fin 1)

/-- The unit frequency. -/
noncomputable def ξ₀ : V := EuclideanSpace.single 0 1

lemma norm_ξ₀ : ‖ξ₀‖ = 1 := by
  simp [ξ₀]

/-- The plane wave with frequency `ξ₀`. -/
noncomputable def wave : V → ℂ := fun x => ((Real.fourierChar (⟪x, ξ₀⟫)) : ℂ)

lemma wave_continuous : Continuous wave := by
  unfold wave
  fun_prop

lemma norm_wave (x : V) : ‖wave x‖ = 1 := by
  simp only [wave]
  exact Circle.norm_coe _

lemma wave_pairing (φ : SchwartzMap V ℂ) :
    (∫ x, wave x * (𝓕 (φ : V → ℂ)) x) = φ ξ₀ := by
  have hint : Integrable (𝓕 (φ : V → ℂ)) := by
    have := (𝓕 φ).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe] at this
  have key := φ.continuous.fourierInv_fourier_eq (φ.integrable (μ := volume)) hint
  have := congrFun key ξ₀
  rw [Real.fourierInv_eq] at this
  rw [← this]
  apply integral_congr_ae
  filter_upwards with x
  simp [wave, Circle.smul_def]

end OMA.P_mo_118316

open OMA.P_mo_118316 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118316.main) := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 1 0 ⊤ 1 one_pos le_top le_rfl
  have hmem : MemLp wave ⊤ volume :=
    memLp_top_of_bound wave_continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (norm_wave x).le)
  have hsupp : ∀ φ : SchwartzMap V ℂ, HasCompactSupport (φ : _ → ℂ) →
      Disjoint (tsupport (φ : _ → ℂ))
        {ξ : V | (2 : ℝ) ^ ((0 : ℤ) - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ ((0 : ℤ) + 1)} →
      (∫ x, wave x * (𝓕 (φ : _ → ℂ)) x) = 0 := by
    intro φ _ hdisj
    rw [wave_pairing]
    apply image_eq_zero_of_notMem_tsupport
    intro hmemξ
    have hin : ξ₀ ∈ {ξ : V | (2 : ℝ) ^ ((0 : ℤ) - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ ((0 : ℤ) + 1)} := by
      simp only [Set.mem_ofPred_eq, norm_ξ₀]
      norm_num
    exact (Set.disjoint_left.mp hdisj) hmemξ hin
  have hle := hbound wave hmem hsupp
  have hone : eLpNorm wave 1 volume = ⊤ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have : (fun x => ‖wave x‖ₑ) = fun _ => (1 : ℝ≥0∞) := by
      funext x
      rw [← ofReal_norm, norm_wave]
      simp
    rw [this, lintegral_const, one_mul]
    exact measure_univ_of_isAddLeftInvariant volume
  have htop : eLpNorm wave ⊤ volume ≤ 1 := by
    rw [eLpNorm_exponent_top]
    have := eLpNormEssSup_le_of_ae_bound (μ := volume) (f := wave) (C := 1)
      (Filter.Eventually.of_forall fun x => (norm_wave x).le)
    simpa using this
  rw [hone] at hle
  have hfin : ENNReal.ofReal C * eLpNorm wave ⊤ volume < ⊤ := by
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt htop ENNReal.one_lt_top
  exact (lt_irrefl _ (lt_of_le_of_lt hle hfin))
