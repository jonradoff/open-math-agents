import OMAStatements.S_mo_438284

namespace OMA.P_mo_438284

open MeasureTheory Set Filter Topology OMA.S_mo_438284

/-- The sampled set lies in `[-1,1]`, so the mean is at most `1`. -/
theorem le_one (t s : ℝ) : ballMean t s ≤ 1 := by
  unfold ballMean
  have hsub : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s^2 + 2*s*t*u + t^2 ≤ 1} ⊆ Icc (-1) 1 :=
    fun u hu => ⟨hu.1, hu.2.1⟩
  have h := measureReal_mono (μ := volume) hsub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  rw [Real.volume_real_Icc_of_le (by norm_num)] at h
  linarith

/-- At `s = 1 - t` the whole of `[-1,1]` qualifies, since `(s+t)^2 = 1`. -/
theorem at_s0 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : ballMean t (1 - t) = 1 := by
  unfold ballMean
  have hset : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ (1-t)^2 + 2*(1-t)*t*u + t^2 ≤ 1} = Icc (-1) 1 := by
    ext u
    simp only [Set.mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      have hp : 0 < (1 - t) * t := mul_pos (by linarith) ht0
      nlinarith
  rw [hset, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

/-- Just to the right of `1 - t` the mean drops at a linear rate. -/
theorem right_drop (t s : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hs : 1 - t < s) (hs1 : s < 1) :
    ballMean t s ≤ 1 - (s - (1 - t)) / 4 := by
  unfold ballMean
  have hs0 : 0 < s := by linarith
  have hst : 0 < 2*s*t := by positivity
  have hsub : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s^2 + 2*s*t*u + t^2 ≤ 1} ⊆
      Icc (-1) ((1 - s^2 - t^2) / (2*s*t)) := by
    intro u hu
    refine ⟨hu.1, ?_⟩
    rw [le_div_iff₀ hst]
    nlinarith [hu.2.2]
  have hc1 : -1 ≤ (1 - s^2 - t^2) / (2*s*t) := by
    rw [le_div_iff₀ hst]
    nlinarith
  have hc2 : (1 - s^2 - t^2) / (2*s*t) ≤ 1 - (s + t - 1) / 2 := by
    rw [div_le_iff₀ hst]
    have ha : 0 < s + t - 1 := by linarith
    have hb : 0 < s + t + 1 - s * t := by nlinarith
    nlinarith [mul_pos ha hb]
  have h := measureReal_mono (μ := volume) hsub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  rw [Real.volume_real_Icc_of_le hc1] at h
  linarith

end OMA.P_mo_438284

theorem OMA.solution : type_of% @OMA.S_mo_438284.main := by
  intro t ht0 ht1 hd
  have hmax : IsLocalMax (OMA.S_mo_438284.ballMean t) (1 - t) :=
    Filter.Eventually.of_forall (fun s => by
      rw [OMA.P_mo_438284.at_s0 t ht0 ht1]
      exact OMA.P_mo_438284.le_one t s)
  have hderiv : HasDerivAt (OMA.S_mo_438284.ballMean t) 0 (1 - t) := by
    have h := hd.hasDerivAt
    rwa [hmax.deriv_eq_zero] at h
  have hev := (hasDerivAt_iff_isLittleO.mp hderiv).def (show (0:ℝ) < 1/8 by norm_num)
  have h1 := hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (1 - t)))
  have h2 : ∀ᶠ x in nhdsWithin (1 - t) (Set.Ioi (1 - t)), x ∈ Set.Ioo (1 - t) 1 :=
    Ioo_mem_nhdsGT (by linarith)
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  have hdrop := OMA.P_mo_438284.right_drop t x ht0 ht1 hx2.1 hx2.2
  rw [OMA.P_mo_438284.at_s0 t ht0 ht1, smul_zero, sub_zero, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by linarith [hx2.1] : (0:ℝ) < x - (1 - t))] at hx1
  have hn := neg_abs_le (OMA.S_mo_438284.ballMean t x - 1)
  have hpos : 0 < x - (1 - t) := by linarith [hx2.1]
  linarith
