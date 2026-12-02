import OMAStatements.S_mo_157888

open Set Filter MeasureTheory

namespace OMA.Refute157888

/-- The triangle kernel. -/
noncomputable def kf (u : ℝ) : ℝ := max 0 (1 - u)

/-- The squared triangle kernel. -/
noncomputable def kg (u : ℝ) : ℝ := (max 0 (1 - u)) ^ 2

/-- Zero on `(0, 1]`, and `sin (log t) / t` for `t ≥ 1`. -/
noncomputable def aa (t : ℝ) : ℝ := Real.sin (Real.log (max 1 t)) / max 1 t

lemma kf_cont : Continuous kf := by
  unfold kf; fun_prop

lemma kg_cont : Continuous kg := by
  unfold kg; fun_prop

lemma aa_cont : Continuous aa := by
  have h1 : ∀ t : ℝ, max 1 t ≠ 0 := fun t => (lt_of_lt_of_le one_pos (le_max_left 1 t)).ne'
  have hm : Continuous (fun t : ℝ => max 1 t) := continuous_const.max continuous_id
  exact (Real.continuous_sin.comp (hm.log h1)).div hm h1

lemma aa_le (t : ℝ) (ht : t ≤ 1) : aa t = 0 := by
  unfold aa; rw [max_eq_left ht]; simp

lemma aa_ge (t : ℝ) (ht : 1 ≤ t) : aa t = Real.sin (Real.log t) / t := by
  unfold aa; rw [max_eq_right ht]

lemma kf_ker : OMA.S_mo_157888.IsKernel kf := by
  refine ⟨kf_cont.continuousOn, ?_, ?_, ?_, ?_⟩
  · intro u _ v _ huv
    unfold kf
    exact max_le_max le_rfl (by linarith)
  · intro t _; unfold kf; exact le_max_left _ _
  · unfold kf; norm_num
  · refine (kf_cont.integrableOn_Icc (a := 0) (b := 1)).of_forall_sdiff_eq_zero measurableSet_Ioi ?_
    intro u hu
    simp only [Set.mem_sdiff, mem_Ioi, mem_Icc, not_and, not_le] at hu
    unfold kf
    exact max_eq_left (by linarith [hu.2 hu.1.le])

lemma kg_ker : OMA.S_mo_157888.IsKernel kg := by
  refine ⟨kg_cont.continuousOn, ?_, ?_, ?_, ?_⟩
  · intro u _ v _ huv
    unfold kg
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) 2
  · intro t _; unfold kg; positivity
  · unfold kg; norm_num
  · refine (kg_cont.integrableOn_Icc (a := 0) (b := 1)).of_forall_sdiff_eq_zero measurableSet_Ioi ?_
    intro u hu
    simp only [Set.mem_sdiff, mem_Ioi, mem_Icc, not_and, not_le] at hu
    unfold kg
    rw [max_eq_left (by linarith [hu.2 hu.1.le])]
    norm_num

lemma kf_big (u : ℝ) (hu : 1 ≤ u) : kf u = 0 := by
  unfold kf; exact max_eq_left (by linarith)

lemma kg_big (u : ℝ) (hu : 1 ≤ u) : kg u = 0 := by
  unfold kg; rw [max_eq_left (by linarith)]; norm_num

lemma kf_small (u : ℝ) (hu : u ≤ 1) : kf u = 1 - u := by
  unfold kf; exact max_eq_right (by linarith)

lemma kg_small (u : ℝ) (hu : u ≤ 1) : kg u = (1 - u) ^ 2 := by
  unfold kg; rw [max_eq_right (by linarith)]

lemma outside_big (x : ℝ) (hx : 0 < x) (t : ℝ) (ht : t ∈ Ioi (0:ℝ) \ Ioc 1 (1 / x)) :
    t ≤ 1 ∨ 1 ≤ x * t := by
  simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht
  by_cases h1 : t ≤ 1
  · exact Or.inl h1
  · push Not at h1
    have h2 : 1 / x < t := ht.2 h1
    have h3 : 1 < t * x := (div_lt_iff₀ hx).1 h2
    exact Or.inr (by linarith [mul_comm t x])

lemma hasT_f (x : ℝ) (hx : 0 < x) : IntegrableOn (fun t => kf (x * t) * aa t) (Ioi 0) := by
  refine (((kf_cont.comp (continuous_const.mul continuous_id)).mul aa_cont).integrableOn_Icc
    (a := 1) (b := 1 / x)).of_forall_sdiff_eq_zero measurableSet_Ioi ?_
  intro t ht
  have ht' : t ∈ Ioi (0:ℝ) \ Ioc 1 (1 / x) := ⟨ht.1, fun h => ht.2 ⟨h.1.le, h.2⟩⟩
  rcases outside_big x hx t ht' with h | h
  · simp [aa_le t h]
  · simp [kf_big _ h]

lemma hasT_g (x : ℝ) (hx : 0 < x) : IntegrableOn (fun t => kg (x * t) * aa t) (Ioi 0) := by
  refine (((kg_cont.comp (continuous_const.mul continuous_id)).mul aa_cont).integrableOn_Icc
    (a := 1) (b := 1 / x)).of_forall_sdiff_eq_zero measurableSet_Ioi ?_
  intro t ht
  have ht' : t ∈ Ioi (0:ℝ) \ Ioc 1 (1 / x) := ⟨ht.1, fun h => ht.2 ⟨h.1.le, h.2⟩⟩
  rcases outside_big x hx t ht' with h | h
  · simp [aa_le t h]
  · simp [kg_big _ h]

lemma derivF (x t : ℝ) (hx : 0 < x) (ht1 : 1 ≤ t) (ht2 : t ≤ 1 / x) :
    HasDerivAt (fun t => -Real.cos (Real.log t)
        - x * t * (Real.sin (Real.log t) - Real.cos (Real.log t)) / 2)
      (kf (x * t) * aa t) t := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have ht0' : t ≠ 0 := ht0.ne'
  have hxt : x * t ≤ 1 := by
    have := (le_div_iff₀ hx).1 ht2; linarith [mul_comm x t]
  have hl : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0'
  have hm : HasDerivAt (fun y : ℝ => x * y) (x * 1) t := (hasDerivAt_id' (x := t)).const_mul x
  have key := ((hl.cos).neg).sub ((hm.mul ((hl.sin).sub (hl.cos))).div_const 2)
  refine key.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [aa_ge t ht1, kf_small _ hxt]
  field_simp
  ring

lemma derivG (x t : ℝ) (hx : 0 < x) (ht1 : 1 ≤ t) (ht2 : t ≤ 1 / x) :
    HasDerivAt (fun t => -Real.cos (Real.log t)
        - x * t * (Real.sin (Real.log t) - Real.cos (Real.log t))
        + x * t * (x * t) * (2 * Real.sin (Real.log t) - Real.cos (Real.log t)) / 5)
      (kg (x * t) * aa t) t := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have ht0' : t ≠ 0 := ht0.ne'
  have hxt : x * t ≤ 1 := by
    have := (le_div_iff₀ hx).1 ht2; linarith [mul_comm x t]
  have hl : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0'
  have hm : HasDerivAt (fun y : ℝ => x * y) (x * 1) t := (hasDerivAt_id' (x := t)).const_mul x
  have key := (((hl.cos).neg).sub (hm.mul ((hl.sin).sub (hl.cos)))).add
    (((hm.mul hm).mul (((hl.sin).const_mul 2).sub (hl.cos))).div_const 5)
  refine key.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [aa_ge t ht1, kg_small _ hxt]
  field_simp
  ring

lemma tf_eq (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    OMA.S_mo_157888.transform kf aa x =
      1 - x / 2 - (Real.cos (Real.log (1 / x)) + Real.sin (Real.log (1 / x))) / 2 := by
  have hT : 1 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
  have hint : IntervalIntegrable (fun t => kf (x * t) * aa t) volume 1 (1 / x) :=
    ((kf_cont.comp (continuous_const.mul continuous_id)).mul aa_cont).intervalIntegrable _ _
  unfold OMA.S_mo_157888.transform
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 1 (1 / x)) measurableSet_Ioi
      (fun t ht => lt_trans one_pos ht.1) ?_, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -Real.cos (Real.log t)
        - x * t * (Real.sin (Real.log t) - Real.cos (Real.log t)) / 2) ?_
      hint]
  · simp only [Real.log_one, Real.sin_zero, Real.cos_zero]
    rw [mul_one_div_cancel hx.ne']
    ring
  · intro t ht
    rw [uIcc_of_le hT] at ht
    exact derivF x t hx ht.1 ht.2
  · intro t ht
    rcases outside_big x hx t ht with h | h
    · simp [aa_le t h]
    · simp [kf_big _ h]

lemma tg_eq (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    OMA.S_mo_157888.transform kg aa x =
      1 - x + x ^ 2 / 5
        - (3 * Real.sin (Real.log (1 / x)) + Real.cos (Real.log (1 / x))) / 5 := by
  have hT : 1 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
  have hint : IntervalIntegrable (fun t => kg (x * t) * aa t) volume 1 (1 / x) :=
    ((kg_cont.comp (continuous_const.mul continuous_id)).mul aa_cont).intervalIntegrable _ _
  unfold OMA.S_mo_157888.transform
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 1 (1 / x)) measurableSet_Ioi
      (fun t ht => lt_trans one_pos ht.1) ?_, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -Real.cos (Real.log t)
        - x * t * (Real.sin (Real.log t) - Real.cos (Real.log t))
        + x * t * (x * t) * (2 * Real.sin (Real.log t) - Real.cos (Real.log t)) / 5) ?_
      hint]
  · simp only [Real.log_one, Real.sin_zero, Real.cos_zero]
    rw [mul_one_div_cancel hx.ne']
    ring
  · intro t ht
    rw [uIcc_of_le hT] at ht
    exact derivG x t hx ht.1 ht.2
  · intro t ht
    rcases outside_big x hx t ht with h | h
    · simp [aa_le t h]
    · simp [kg_big _ h]

lemma tf_zero (x : ℝ) (hx : 1 ≤ x) : OMA.S_mo_157888.transform kf aa x = 0 := by
  unfold OMA.S_mo_157888.transform
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  by_cases h1 : t ≤ 1
  · simp [aa_le t h1]
  · push Not at h1
    simp [kf_big (x * t) (by nlinarith)]

lemma tg_zero (x : ℝ) (hx : 1 ≤ x) : OMA.S_mo_157888.transform kg aa x = 0 := by
  unfold OMA.S_mo_157888.transform
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  by_cases h1 : t ≤ 1
  · simp [aa_le t h1]
  · push Not at h1
    simp [kg_big (x * t) (by nlinarith)]

lemma tf_bdd : ∀ x : ℝ, 0 < x → |OMA.S_mo_157888.transform kf aa x| ≤ 3 := by
  intro x hx
  rcases le_or_gt x 1 with h | h
  · rw [tf_eq x hx h]
    have h1 := Real.cos_le_one (Real.log (1 / x))
    have h2 := Real.neg_one_le_cos (Real.log (1 / x))
    have h3 := Real.sin_le_one (Real.log (1 / x))
    have h4 := Real.neg_one_le_sin (Real.log (1 / x))
    rw [abs_le]; constructor <;> nlinarith
  · rw [tf_zero x h.le]; norm_num

lemma tg_bdd : ∀ x : ℝ, 0 < x → |OMA.S_mo_157888.transform kg aa x| ≤ 3 := by
  intro x hx
  rcases le_or_gt x 1 with h | h
  · rw [tg_eq x hx h]
    have h1 := Real.cos_le_one (Real.log (1 / x))
    have h2 := Real.neg_one_le_cos (Real.log (1 / x))
    have h3 := Real.sin_le_one (Real.log (1 / x))
    have h4 := Real.neg_one_le_sin (Real.log (1 / x))
    rw [abs_le]; constructor <;> nlinarith
  · rw [tg_zero x h.le]; norm_num

lemma liminf_f_le :
    Filter.liminf (OMA.S_mo_157888.transform kf aa) (nhdsWithin 0 (Ioi 0)) ≤ 3 / 10 := by
  set u : ℕ → ℝ := fun k => Real.exp (-(Real.pi / 4 + (k : ℝ) * (2 * Real.pi))) with hu
  have hpi := Real.pi_pos
  have hlim : Tendsto u atTop (nhdsWithin 0 (Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall (fun k => Real.exp_pos _)⟩
    have h1 : Tendsto (fun k : ℕ => Real.pi / 4 + (k : ℝ) * (2 * Real.pi)) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_)
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : (0:ℝ) < 2 * Real.pi))
      linarith
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have hval : ∀ k : ℕ, OMA.S_mo_157888.transform kf aa (u k) ≤ 3 / 10 := by
    intro k
    have hpos : 0 < u k := Real.exp_pos _
    have hle : u k ≤ 1 := by
      rw [hu]; apply Real.exp_le_one_iff.mpr
      have : (0:ℝ) ≤ (k : ℝ) * (2 * Real.pi) := by positivity
      linarith
    rw [tf_eq (u k) hpos hle]
    have hL : Real.log (1 / u k) = Real.pi / 4 + (k : ℝ) * (2 * Real.pi) := by
      rw [hu, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [hL, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have hs0 := Real.sqrt_nonneg 2
    nlinarith
  refine Filter.liminf_le_of_frequently_le (hlim.frequently (Frequently.of_forall hval)) ?_
  exact isBoundedUnder_of_eventually_ge (a := -3)
    (eventually_nhdsWithin_of_forall (s := Ioi (0:ℝ)) (a := 0) (fun x hx => (abs_le.mp (tf_bdd x hx)).1))

lemma liminf_g_ge :
    7 / 20 ≤ Filter.liminf (OMA.S_mo_157888.transform kg aa) (nhdsWithin 0 (Ioi 0)) := by
  have hco : IsCoboundedUnder (· ≥ ·) (nhdsWithin (0:ℝ) (Ioi 0))
      (OMA.S_mo_157888.transform kg aa) :=
    (isBoundedUnder_of_eventually_le (a := 3)
      (eventually_nhdsWithin_of_forall (s := Ioi (0:ℝ)) (a := 0) (fun x hx => (abs_le.mp (tg_bdd x hx)).2))).isCoboundedUnder_ge
  refine Filter.le_liminf_of_le hco ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1 / 100)] with x hx
  rw [tg_eq x hx.1 (by linarith [hx.2])]
  have hsc := Real.sin_sq_add_cos_sq (Real.log (1 / x))
  have hb : 3 * Real.sin (Real.log (1 / x)) + Real.cos (Real.log (1 / x)) ≤ 317 / 100 := by
    nlinarith [sq_nonneg (Real.sin (Real.log (1 / x)) - 3 * Real.cos (Real.log (1 / x)))]
  nlinarith [hx.1, hx.2, sq_nonneg x]

end OMA.Refute157888

open OMA.Refute157888 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157888.main) := by
  intro h
  have hmain := h kf kg aa kf_ker kg_ker aa_cont.continuousOn
    (aa_cont.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (fun x hx => hasT_f x hx) (fun x hx => hasT_g x hx) ⟨3, tf_bdd⟩ ⟨3, tg_bdd⟩
  have h1 := liminf_f_le
  have h2 := liminf_g_ge
  linarith
