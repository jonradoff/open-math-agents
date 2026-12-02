import OMAStatements.S_mo_475915

open MeasureTheory Filter Set

namespace OMA.MO475915X

open OMA.S_mo_475915

lemma cyl_one_eq (r h : ℝ) : cyl 1 r h = {x : E 1 | |x 0| < r ∧ |x 1| < h} := by
  ext x
  simp [cyl, Real.sqrt_sq_eq_abs]

lemma box_vol (S0 S1 : Set ℝ) :
    volume {x : E 1 | x 0 ∈ S0 ∧ x 1 ∈ S1} = volume S0 * volume S1 := by
  have hp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hs : {x : E 1 | x 0 ∈ S0 ∧ x 1 ∈ S1} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        (Set.pi univ (fun i : Fin 2 => if i = 0 then S0 else S1)) := by
    ext x
    simp [Set.mem_pi, Fin.forall_fin_two]
  rw [hs, hp.measure_preimage_equiv, volume_pi_pi, Fin.prod_univ_two]
  simp

lemma cyl_meas (r h : ℝ) : MeasurableSet (cyl 1 r h) := by
  rw [cyl_one_eq]
  have h0 : Measurable (fun x : E 1 => |x 0|) :=
    (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2) : E 1 →L[ℝ] ℝ).continuous).measurable
  have h1 : Measurable (fun x : E 1 => |x 1|) :=
    (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2) : E 1 →L[ℝ] ℝ).continuous).measurable
  exact (measurableSet_lt h0 measurable_const).inter (measurableSet_lt h1 measurable_const)

lemma cyl_vol (r h : ℝ) :
    volume (cyl 1 r h) = ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * h) := by
  have hs : cyl 1 r h = {x : E 1 | x 0 ∈ Ioo (-r) r ∧ x 1 ∈ Ioo (-h) h} := by
    rw [cyl_one_eq]; ext x; simp [abs_lt]
  rw [hs, box_vol, Real.volume_Ioo, Real.volume_Ioo, show r - -r = 2 * r by ring,
    show h - -h = 2 * h by ring]

lemma cap_lower : ∃ c : ℝ, 0 < c ∧ ∀ U : Set (E 1), ∀ v : E 1 → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → tsupport v ⊆ U →
    (∀ x ∈ Metric.closedBall (0 : E 1) 1, 1 ≤ v x) →
    ENNReal.ofReal c ≤ ∫⁻ x in U, ENNReal.ofReal (‖fderiv ℝ v x‖ ^ (3/2 : ℝ)) := by
  set C : NNReal := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E 1)) (3/2 : NNReal)
    with hC
  set a : ENNReal := volume (Metric.closedBall (0 : E 1) 1) ^ (1/6 : ℝ) with ha
  have hA0 : 0 < volume (Metric.closedBall (0 : E 1) 1) :=
    Metric.measure_closedBall_pos volume 0 one_pos
  have hAt : volume (Metric.closedBall (0 : E 1) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have ha0 : 0 < a := ENNReal.rpow_pos hA0 hAt
  set c0 : ENNReal := (a / C) ^ (3/2 : ℝ) with hc0
  have hc0pos : 0 < c0 :=
    ENNReal.rpow_pos_of_nonneg (ENNReal.div_pos ha0.ne' ENNReal.coe_ne_top) (by norm_num)
  have hm0 : min c0 1 ≠ 0 := (lt_min hc0pos one_pos).ne'
  have hm1 : min c0 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨(min c0 1).toReal, ENNReal.toReal_pos hm0 hm1, ?_⟩
  intro U v hv hvc hvU hvA
  rw [ENNReal.ofReal_toReal hm1]
  refine le_trans (min_le_left _ _) ?_
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast le_top)
  have hfin : Module.finrank ℝ (E 1) = 2 := finrank_euclideanSpace_fin
  have hg := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure (E 1)) hv1 hvc
    (p := 3/2) (p' := 6) (by rw [← NNReal.coe_le_coe]; norm_num) (by rw [hfin]; norm_num) (by rw [hfin]; norm_num)
  have h6 : a ≤ eLpNorm v ((6 : NNReal) : ENNReal) volume := by
    rw [eLpNorm_nnreal_eq_lintegral (by norm_num)]
    have hle : volume (Metric.closedBall (0 : E 1) 1) ≤
        ∫⁻ x, ‖v x‖ₑ ^ ((6 : NNReal) : ℝ) := by
      calc volume (Metric.closedBall (0 : E 1) 1)
          = ∫⁻ x in Metric.closedBall (0 : E 1) 1, 1 := (setLIntegral_one _).symm
        _ ≤ ∫⁻ x in Metric.closedBall (0 : E 1) 1, ‖v x‖ₑ ^ ((6 : NNReal) : ℝ) := by
            apply setLIntegral_mono ((hv1.continuous.measurable.enorm).pow_const _)
            intro x hx
            apply ENNReal.one_le_rpow _ (by norm_num)
            have := hvA x hx
            rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (le_trans this (le_abs_self _))
        _ ≤ ∫⁻ x, ‖v x‖ₑ ^ ((6 : NNReal) : ℝ) := setLIntegral_le_lintegral _ _
    rw [ha]
    have e6 : (1/6 : ℝ) = 1 / ((6 : NNReal) : ℝ) := by norm_num
    rw [e6]
    exact ENNReal.rpow_le_rpow hle (by norm_num)
  have hI := le_trans h6 hg
  rw [eLpNorm_nnreal_eq_lintegral (by norm_num)] at hI
  have hdiv : a / C ≤
      (∫⁻ x, ‖fderiv ℝ v x‖ₑ ^ ((3/2 : NNReal) : ℝ)) ^ (1 / ((3/2 : NNReal) : ℝ)) :=
    ENNReal.div_le_of_le_mul' hI
  have hc0le : c0 ≤ ∫⁻ x, ‖fderiv ℝ v x‖ₑ ^ ((3/2 : NNReal) : ℝ) := by
    have := ENNReal.rpow_le_rpow hdiv (by norm_num : (0:ℝ) ≤ 3/2)
    rw [← ENNReal.rpow_mul] at this
    have e : 1 / ((3/2 : NNReal) : ℝ) * (3/2) = 1 := by norm_num
    rw [e, ENNReal.rpow_one] at this
    exact this
  refine le_trans hc0le (le_of_eq ?_)
  have e32 : ((3/2 : NNReal) : ℝ) = 3/2 := by norm_num
  rw [setLIntegral_eq_of_support_subset]
  · apply lintegral_congr
    intro x
    rw [e32, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  · intro x hx
    apply hvU
    by_contra hxs
    apply hx
    show ENNReal.ofReal (‖fderiv ℝ v x‖ ^ (3/2 : ℝ)) = 0
    rw [fderiv_of_notMem_tsupport ℝ hxs]
    simp [Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0)]

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

lemma bump_rIn : bump.rIn = 1 := rfl
lemma bump_rOut : bump.rOut = 2 := rfl

lemma bump_one {t : ℝ} (ht : |t| ≤ 1) : bump t = 1 := by
  apply bump.one_of_mem_closedBall
  rw [bump_rIn, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact ht

lemma bump_zero {t : ℝ} (ht : 2 ≤ |t|) : bump t = 0 := by
  have : t ∉ Function.support bump := by
    rw [bump.support_eq, bump_rOut, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact not_lt.2 ht
  simpa using this

lemma bump_deriv_bound : ∃ M : ℝ, ∀ t, ‖fderiv ℝ bump t‖ ≤ M :=
  ((bump.contDiff (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (bump.hasCompactSupport.fderiv (𝕜 := ℝ))

noncomputable def P : E 1 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

lemma P_apply (L : ℝ) (y : E 1) : (L⁻¹ • P) y = L⁻¹ * y 1 := by
  simp [P]

noncomputable def uu (L : ℝ) : E 1 → ℝ := fun y => bump ((L⁻¹ • P) y)

lemma uu_fderiv (L : ℝ) (x : E 1) :
    fderiv ℝ (uu L) x = (fderiv ℝ bump ((L⁻¹ • P) x)).comp (L⁻¹ • P) := by
  have hd : DifferentiableAt ℝ bump ((L⁻¹ • P) x) :=
    ((bump.contDiff (n := 1)).differentiable one_ne_zero) _
  exact (hd.hasFDerivAt.comp x (L⁻¹ • P).hasFDerivAt).fderiv

lemma uu_deriv_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ L : ℝ, 0 < L → ∀ x : E 1,
    ‖fderiv ℝ (uu L) x‖ ≤ B / L ∧ (2 * L < |x 1| → fderiv ℝ (uu L) x = 0) := by
  obtain ⟨M, hM⟩ := bump_deriv_bound
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hPM : 0 ≤ M * ‖P‖ := mul_nonneg hM0 (norm_nonneg P)
  refine ⟨M * ‖P‖ + 1, by linarith, ?_⟩
  intro L hL x
  constructor
  · rw [uu_fderiv]
    calc ‖(fderiv ℝ bump ((L⁻¹ • P) x)).comp (L⁻¹ • P)‖
        ≤ ‖fderiv ℝ bump ((L⁻¹ • P) x)‖ * ‖L⁻¹ • P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (L⁻¹ * ‖P‖) := by
          apply mul_le_mul (hM _) _ (norm_nonneg _) hM0
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL)]
      _ ≤ (M * ‖P‖ + 1) / L := by
          rw [div_eq_mul_inv]
          have hi : 0 < L⁻¹ := inv_pos.2 hL
          nlinarith
  · intro hx
    rw [uu_fderiv]
    have hn : (L⁻¹ • P) x ∉ tsupport bump := by
      rw [bump.tsupport_eq, bump_rOut, Metric.mem_closedBall, dist_zero_right,
        Real.norm_eq_abs, P_apply, not_le, abs_mul, abs_of_pos (inv_pos.2 hL), inv_mul_eq_div,
        lt_div_iff₀ hL]
      linarith
    rw [fderiv_of_notMem_tsupport ℝ hn]
    simp

lemma uu_one (L : ℝ) (hL : 1 ≤ L) (x : E 1) (hx : |x 1| ≤ 1) : uu L x = 1 := by
  apply bump_one
  rw [P_apply, abs_mul, abs_of_pos (inv_pos.2 (by linarith)), inv_mul_eq_div,
    div_le_one (by linarith)]
  linarith

lemma uu_zero (L : ℝ) (hL : 0 < L) (x : E 1) (hx : 2 * L ≤ |x 1|) : uu L x = 0 := by
  apply bump_zero
  rw [P_apply, abs_mul, abs_of_pos (inv_pos.2 hL), inv_mul_eq_div, le_div_iff₀ hL]
  linarith

lemma uu_abs_le (L : ℝ) (x : E 1) : |uu L x| ≤ 1 := by
  show |bump ((L⁻¹ • P) x)| ≤ 1
  rw [abs_of_nonneg (bump.nonneg)]
  exact bump.le_one

lemma uu_smooth (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (uu L) :=
  bump.contDiff.comp (L⁻¹ • P).contDiff

noncomputable def Lseq (B D : ℝ) (k : ℕ) : ℝ := B * (D * ((k : ℝ) + 2)) ^ 2

lemma energy_real (B D c : ℝ) (hB : 1 ≤ B) (hc : 0 < c) (hD : D = 16 * B / c + 1) (k : ℕ) :
    (B / Lseq B D k) ^ (3/2 : ℝ) * ((2 * ((k : ℝ) + 2)) * (2 * (2 * Lseq B D k))) ≤
      1/2 * c := by
  have hD1 : 1 ≤ D := by
    have : 0 ≤ 16 * B / c := div_nonneg (by linarith) hc.le
    linarith
  have hk0 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have htpos : 0 < D * ((k : ℝ) + 2) := mul_pos (by linarith) hk0
  have hL : Lseq B D k = B * (D * ((k : ℝ) + 2)) ^ 2 := rfl
  rw [hL]
  have hB0 : 0 < B := by linarith
  have hD0 : D ≠ 0 := by linarith
  have e1 : B / (B * (D * ((k : ℝ) + 2)) ^ 2) = ((D * ((k : ℝ) + 2)) ^ 2)⁻¹ := by
    field_simp
  have e4 : (B / (B * (D * ((k : ℝ) + 2)) ^ 2)) ^ (3/2 : ℝ) = ((D * ((k : ℝ) + 2)) ^ 3)⁻¹ := by
    rw [e1, Real.inv_rpow (by positivity), ← Real.rpow_natCast (D * ((k : ℝ) + 2)) 2,
      ← Real.rpow_mul htpos.le,
      show ((2 : ℕ) : ℝ) * (3/2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e4]
  have e2 : ((D * ((k : ℝ) + 2)) ^ 3)⁻¹ * ((2 * ((k : ℝ) + 2)) *
      (2 * (2 * (B * (D * ((k : ℝ) + 2)) ^ 2)))) = 8 * B / D := by
    field_simp
    ring
  rw [e2, div_le_iff₀ (by linarith), hD]
  have e3 : 1/2 * c * (16 * B / c + 1) = 8 * B + c / 2 := by
    field_simp
    ring
  rw [e3]
  linarith

end OMA.MO475915X

open OMA.MO475915X OMA.S_mo_475915
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475915.main) := by
  intro H
  obtain ⟨c, hc, hcap⟩ := cap_lower
  obtain ⟨B, hB1, hB⟩ := uu_deriv_bound
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 16 * B / c + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    have : 0 ≤ 16 * B / c := div_nonneg (by linarith) hc.le
    linarith
  set L : ℕ → ℝ := Lseq B D with hL
  have hLk : ∀ k, L k = B * (D * ((k : ℝ) + 2)) ^ 2 := fun k => rfl
  have hL1 : ∀ k, 1 ≤ L k := by
    intro k
    rw [hLk]
    have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    have h3 : 2 ≤ D * ((k : ℝ) + 2) := by nlinarith
    nlinarith
  have hLpos : ∀ k, 0 < L k := fun k => lt_of_lt_of_le one_pos (hL1 k)
  have hLmono : Monotone L := by
    intro a b hab
    rw [hLk, hLk]
    have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h1 : D * ((a : ℝ) + 2) ≤ D * ((b : ℝ) + 2) := by nlinarith
    have h0 : 0 ≤ D * ((a : ℝ) + 2) := by nlinarith
    have h2 : (D * ((a : ℝ) + 2)) ^ 2 ≤ (D * ((b : ℝ) + 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith
  have q0 : (0 : ℝ) < (((1 : ℕ) : ℝ) + 1) * (3/2) / (((1 : ℕ) : ℝ) + 1 - 3/2) := by norm_num
  have hcapk : ∀ k : ℕ, ENNReal.ofReal c ≤ cap 1 (3/2) (Metric.closedBall 0 1)
      (cyl 1 ((k : ℝ) + 2) (2 * ((k : ℝ) + 1) * L k)) := by
    intro k
    unfold cap
    refine le_iInf₂ (fun v hv => ?_)
    exact hcap _ v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  have hnorm : ∀ x : E 1, |x 0| ≤ ‖x‖ ∧ |x 1| ≤ ‖x‖ := fun x =>
    ⟨by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0,
     by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1⟩
  have hlim := H 1 (3/2) (by norm_num) (by norm_num) (1/2) (by norm_num) (by norm_num)
    (Metric.closedBall 0 1) (isCompact_closedBall 0 1) ⟨0, by simp⟩
    (fun k => (k : ℝ) + 2) (fun k => 2 * ((k : ℝ) + 1) * L k)
    (by
      intro a b hab
      have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
      show (a : ℝ) + 2 ≤ (b : ℝ) + 2
      linarith)
    (by
      intro a b hab
      have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
      have h1 := hLmono hab
      have h2 := hLpos a
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      show 2 * ((a : ℝ) + 1) * L a ≤ 2 * ((b : ℝ) + 1) * L b
      nlinarith)
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    (by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
      have := hL1 k
      have ha0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      show (k : ℝ) ≤ 2 * ((k : ℝ) + 1) * L k
      nlinarith)
    (by
      intro k x hx
      rw [cyl_one_eq]
      have hx1 : ‖x‖ ≤ 1 := by simpa using hx
      have := hnorm x
      have := hL1 k
      have ha0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine ⟨by linarith, by nlinarith⟩)
    (fun k => uu (L k))
    (fun k => (uu_smooth (L k)).contDiffOn)
    (by
      intro k x hx
      have hx1 : ‖x‖ ≤ 1 := by simpa using hx
      rw [uu_one (L k) (hL1 k) x (le_trans (hnorm x).2 hx1)])
    (by
      intro k
      have hLk0 := hLpos k
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcapk k) (by positivity))
      calc ∫⁻ x in cyl 1 ((k : ℝ) + 2) (2 * ((k : ℝ) + 1) * L k),
            ENNReal.ofReal (‖fderiv ℝ (uu (L k)) x‖ ^ (3/2 : ℝ))
          ≤ ∫⁻ x in cyl 1 ((k : ℝ) + 2) (2 * ((k : ℝ) + 1) * L k),
            {x : E 1 | |x 1| ≤ 2 * L k}.indicator
              (fun _ => ENNReal.ofReal ((B / L k) ^ (3/2 : ℝ))) x := by
            apply lintegral_mono
            intro x
            beta_reduce
            by_cases hx : |x 1| ≤ 2 * L k
            · rw [indicator_of_mem (by exact hx)]
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow (norm_nonneg _) (hB (L k) hLk0 x).1 (by norm_num))
            · rw [(hB (L k) hLk0 x).2 (lt_of_not_ge hx)]
              simp [Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0)]
        _ ≤ ENNReal.ofReal ((B / L k) ^ (3/2 : ℝ)) *
              (volume.restrict (cyl 1 ((k : ℝ) + 2) (2 * ((k : ℝ) + 1) * L k)))
                {x : E 1 | |x 1| ≤ 2 * L k} := lintegral_indicator_const_le _ _
        _ ≤ ENNReal.ofReal ((B / L k) ^ (3/2 : ℝ)) *
              (ENNReal.ofReal (2 * ((k : ℝ) + 2)) * ENNReal.ofReal (2 * (2 * L k))) := by
            gcongr
            rw [Measure.restrict_apply' (cyl_meas _ _)]
            calc volume ({x : E 1 | |x 1| ≤ 2 * L k} ∩
                    cyl 1 ((k : ℝ) + 2) (2 * ((k : ℝ) + 1) * L k))
                ≤ volume {x : E 1 | x 0 ∈ Ioo (-((k : ℝ) + 2)) ((k : ℝ) + 2) ∧
                    x 1 ∈ Icc (-(2 * L k)) (2 * L k)} := by
                  apply measure_mono
                  intro x hx
                  rw [cyl_one_eq] at hx
                  exact ⟨abs_lt.1 hx.2.1, abs_le.1 hx.1⟩
              _ = _ := by
                  rw [box_vol, Real.volume_Ioo, Real.volume_Icc]
                  congr 2 <;> ring
        _ = ENNReal.ofReal ((B / L k) ^ (3/2 : ℝ) *
              ((2 * ((k : ℝ) + 2)) * (2 * (2 * L k)))) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (by linarith) hLk0.le) _),
              ENNReal.ofReal_mul (p := 2 * ((k : ℝ) + 2)) (by positivity)]
        _ ≤ ENNReal.ofReal (1/2 * c) := ENNReal.ofReal_le_ofReal (energy_real B D c hB1 hc hD k)
        _ = ENNReal.ofReal (1/2) * ENNReal.ofReal c := ENNReal.ofReal_mul (by norm_num))
  have havg : ∀ k : ℕ, (∫⁻ x in cyl 1 ((k : ℝ) + 2) (2 * ((k : ℝ) + 1) * L k),
      ENNReal.ofReal (|uu (L k) x| ^ ((((1 : ℕ) : ℝ) + 1) * (3/2) / (((1 : ℕ) : ℝ) + 1 - 3/2)))) /
      volume (cyl 1 ((k : ℝ) + 2) (2 * ((k : ℝ) + 1) * L k)) ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    have hLk0 := hLpos k
    have hr0 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hnum : (∫⁻ x in cyl 1 ((k : ℝ) + 2) (2 * ((k : ℝ) + 1) * L k),
        ENNReal.ofReal (|uu (L k) x| ^
          ((((1 : ℕ) : ℝ) + 1) * (3/2) / (((1 : ℕ) : ℝ) + 1 - 3/2)))) ≤
        ENNReal.ofReal (2 * ((k : ℝ) + 2)) * ENNReal.ofReal (2 * (2 * L k)) := by
      calc (∫⁻ x in cyl 1 ((k : ℝ) + 2) (2 * ((k : ℝ) + 1) * L k),
            ENNReal.ofReal (|uu (L k) x| ^
              ((((1 : ℕ) : ℝ) + 1) * (3/2) / (((1 : ℕ) : ℝ) + 1 - 3/2))))
          ≤ ∫⁻ x in cyl 1 ((k : ℝ) + 2) (2 * ((k : ℝ) + 1) * L k),
              {x : E 1 | |x 1| < 2 * L k}.indicator (fun _ => (1 : ENNReal)) x := by
            apply lintegral_mono
            intro x
            beta_reduce
            by_cases hx : |x 1| < 2 * L k
            · rw [indicator_of_mem (by exact hx)]
              exact ENNReal.ofReal_le_one.2
                (Real.rpow_le_one (abs_nonneg _) (uu_abs_le _ _) q0.le)
            · rw [uu_zero (L k) hLk0 x (not_lt.1 hx)]
              rw [abs_zero, Real.zero_rpow q0.ne']
              simp
        _ ≤ 1 * (volume.restrict (cyl 1 ((k : ℝ) + 2) (2 * ((k : ℝ) + 1) * L k)))
                {x : E 1 | |x 1| < 2 * L k} := lintegral_indicator_const_le _ _
        _ ≤ ENNReal.ofReal (2 * ((k : ℝ) + 2)) * ENNReal.ofReal (2 * (2 * L k)) := by
            rw [one_mul, Measure.restrict_apply' (cyl_meas _ _)]
            calc volume ({x : E 1 | |x 1| < 2 * L k} ∩
                    cyl 1 ((k : ℝ) + 2) (2 * ((k : ℝ) + 1) * L k))
                ≤ volume {x : E 1 | x 0 ∈ Ioo (-((k : ℝ) + 2)) ((k : ℝ) + 2) ∧
                    x 1 ∈ Ioo (-(2 * L k)) (2 * L k)} := by
                  apply measure_mono
                  intro x hx
                  rw [cyl_one_eq] at hx
                  exact ⟨abs_lt.1 hx.2.1, abs_lt.1 hx.1⟩
              _ = _ := by
                  rw [box_vol, Real.volume_Ioo, Real.volume_Ioo]
                  congr 2 <;> ring
    rw [cyl_vol]
    have hpos2 : 0 < 2 * (2 * ((k : ℝ) + 1) * L k) := mul_pos (by norm_num) (mul_pos (by positivity) hLk0)
    calc _ ≤ (ENNReal.ofReal (2 * ((k : ℝ) + 2)) * ENNReal.ofReal (2 * (2 * L k))) /
          (ENNReal.ofReal (2 * ((k : ℝ) + 2)) *
            ENNReal.ofReal (2 * (2 * ((k : ℝ) + 1) * L k))) :=
          ENNReal.div_le_div_right hnum _
      _ = ENNReal.ofReal (2 * (2 * L k)) / ENNReal.ofReal (2 * (2 * ((k : ℝ) + 1) * L k)) :=
          ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
            ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_div_of_pos hpos2]
          congr 1
          field_simp
  have hb : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hle := liminf_le_liminf (f := atTop) (Eventually.of_forall havg)
  rw [hb.liminf_eq] at hle
  exact absurd hlim (not_lt.2 hle)
