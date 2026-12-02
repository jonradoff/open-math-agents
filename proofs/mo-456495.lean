import OMAStatements.S_mo_456495

open Set Filter Topology Real

namespace OMA.Sol456495

open OMA.S_mo_456495

/-- The first-order linear field: position and velocity. -/
noncomputable def F (C t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.2, -potential C t * z.1)

/-- Clamp a real number to the interval from -ρ to ρ. -/
noncomputable def clampR (ρ a : ℝ) : ℝ := max (-ρ) (min ρ a)

/-- The truncated field (globally bounded and Lipschitz on each compact time interval). -/
noncomputable def Ftr (C ρ t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (clampR ρ z.2, -potential C t * clampR ρ z.1)

/-- A bound for the potential (and a Lipschitz constant) on the time interval from 0 to T. -/
noncomputable def LT (C T : ℝ) : ℝ := 1 + 4 * π ^ 2 + |C| / (1 - T) ^ 2

lemma LT_ge_one (C T : ℝ) : 1 ≤ LT C T := by
  unfold LT
  have h1 : 0 ≤ 4 * π ^ 2 := by positivity
  have h2 : 0 ≤ |C| / (1 - T) ^ 2 := by positivity
  linarith

lemma potential_bound (C T t : ℝ) (hT : T < 1) (ht : t ∈ Icc 0 T) :
    |potential C t| ≤ LT C T := by
  obtain ⟨ht0, htT⟩ := ht
  unfold potential LT
  have h1 : 0 < 1 - T := by linarith
  have h2 : 1 - T ≤ 1 - t := by linarith
  have h3 : (1 - T) ^ 2 ≤ (1 - t) ^ 2 := by nlinarith
  have h4 : 0 < (1 - T) ^ 2 := by positivity
  have h4' : (0:ℝ) < (1 - t) ^ 2 := pow_pos (by linarith) 2
  have h5 : |C * t / (1 - t) ^ 2| ≤ |C| / (1 - T) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg ht0, abs_of_pos h4']
    rw [div_le_div_iff₀ h4' h4]
    have : |C| * t * (1 - T) ^ 2 ≤ |C| * 1 * (1 - t) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)) h3 (by positivity)
        (by positivity)
    linarith
  have h6 := abs_le.mp h5
  have hp : 0 ≤ 4 * π ^ 2 := by positivity
  rw [abs_le]; constructor <;> linarith [h6.1, h6.2]

lemma potential_cont (C T : ℝ) (hT : T < 1) : ContinuousOn (potential C) (Icc 0 T) := by
  have hne : ∀ t ∈ Icc 0 T, (1 - t) ^ 2 ≠ 0 := fun t ht => pow_ne_zero 2 (by linarith [ht.2])
  show ContinuousOn (fun t => 4 * π ^ 2 - C * t / (1 - t) ^ 2) (Icc 0 T)
  exact ContinuousOn.sub continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) hne)

lemma clampR_abs_le (ρ a : ℝ) (hρ : 0 ≤ ρ) : |clampR ρ a| ≤ |a| := by
  unfold clampR
  rcases le_total ρ a with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg hρ, abs_of_nonneg (by linarith)]
    exact h
  · rw [min_eq_right h]
    rcases le_total (-ρ) a with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

lemma clampR_abs_le_rho (ρ a : ℝ) (hρ : 0 ≤ ρ) : |clampR ρ a| ≤ ρ := by
  unfold clampR
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clampR_lip (ρ a b : ℝ) : |clampR ρ a - clampR ρ b| ≤ |a - b| := by
  unfold clampR
  have h1 := abs_max_sub_max_le_max (-ρ) (min ρ a) (-ρ) (min ρ b)
  have h2 := abs_min_sub_min_le_max ρ a ρ b
  simp only [sub_self, abs_zero] at h1 h2
  have h3 : max 0 |a - b| = |a - b| := max_eq_right (abs_nonneg _)
  have h4 : max 0 |min ρ a - min ρ b| = |min ρ a - min ρ b| := max_eq_right (abs_nonneg _)
  rw [h4] at h1
  rw [h3] at h2
  linarith

lemma clampR_of_abs_le (ρ a : ℝ) (h : |a| ≤ ρ) : clampR ρ a = a := by
  unfold clampR
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

/-- Existence for the truncated system on the time interval from 0 to T (Picard–Lindelöf). -/
lemma trunc_exists (C ρ T : ℝ) (hρ : 0 ≤ ρ) (hT0 : 0 < T) (hT1 : T < 1) :
    ∃ z : ℝ → ℝ × ℝ, z 0 = (0, 1) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt z (Ftr C ρ t (z t)) (Icc 0 T) t := by
  have hK : 0 ≤ LT C T := le_trans (by norm_num) (LT_ge_one C T)
  let K : NNReal := ⟨LT C T, hK⟩
  have hM : 0 ≤ LT C T * ρ + ρ := add_nonneg (mul_nonneg hK hρ) hρ
  let L : NNReal := ⟨LT C T * ρ + ρ, hM⟩
  let a : NNReal := ⟨(LT C T * ρ + ρ) * T, mul_nonneg hM hT0.le⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT0.le⟩
  have hf : IsPicardLindelof (Ftr C ρ) t₀ ((0, 1) : ℝ × ℝ) a 0 L K := by
    constructor
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      rw [dist_eq_norm, dist_eq_norm]
      apply norm_prod_le_iff.mpr
      have hfst : |z.1 - w.1| ≤ ‖z - w‖ := by
        simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (z - w)
      have hsnd : |z.2 - w.2| ≤ ‖z - w‖ := by
        simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (z - w)
      constructor
      · change |clampR ρ z.2 - clampR ρ w.2| ≤ LT C T * ‖z - w‖
        calc
          |clampR ρ z.2 - clampR ρ w.2| ≤ |z.2 - w.2| := clampR_lip ρ _ _
          _ ≤ ‖z - w‖ := hsnd
          _ ≤ LT C T * ‖z - w‖ := le_mul_of_one_le_left (norm_nonneg _) (LT_ge_one C T)
      · change |-potential C t * clampR ρ z.1 - -potential C t * clampR ρ w.1| ≤
          LT C T * ‖z - w‖
        rw [← mul_sub, abs_mul, abs_neg]
        exact mul_le_mul (potential_bound C T t hT1 ht)
          ((clampR_lip ρ _ _).trans hfst) (abs_nonneg _) hK
    · intro z hz
      exact continuousOn_const.prodMk ((potential_cont C T hT1).neg.mul continuousOn_const)
    · intro t ht z hz
      apply norm_prod_le_iff.mpr
      constructor
      · change |clampR ρ z.2| ≤ LT C T * ρ + ρ
        exact (clampR_abs_le_rho ρ _ hρ).trans (le_add_of_nonneg_left (mul_nonneg hK hρ))
      · change |-potential C t * clampR ρ z.1| ≤ LT C T * ρ + ρ
        rw [abs_mul, abs_neg]
        exact (mul_le_mul (potential_bound C T t hT1 ht)
          (clampR_abs_le_rho ρ _ hρ) (abs_nonneg _) hK).trans (le_add_of_nonneg_right hρ)
    · change (LT C T * ρ + ρ) * max (T - 0) (0 - 0) ≤
        (LT C T * ρ + ρ) * T - 0
      simp only [sub_zero, max_eq_left hT0.le, le_refl]
  exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hf

/-- Gronwall bound for solutions of the truncated system. -/
lemma trunc_bound (C ρ T : ℝ) (hρ : 0 ≤ ρ) (hT0 : 0 < T) (hT1 : T < 1) (z : ℝ → ℝ × ℝ)
    (hz0 : z 0 = (0, 1))
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (Ftr C ρ t (z t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ‖z t‖ ≤ Real.exp (LT C T * T) := by
  have hK : 0 ≤ LT C T := le_trans (by norm_num) (LT_ge_one C T)
  have hc : ContinuousOn z (Icc 0 T) := fun t ht =>
    (hz t ht).continuousWithinAt
  have hd : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt z (Ftr C ρ t (z t)) (Ici t) t := by
    intro t ht
    apply (hz t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset (Ico_mem_nhdsGE ht.2)
      (fun s hs => ⟨le_trans ht.1 hs.1, hs.2.le⟩)
  have hinit : ‖z 0‖ ≤ (1 : ℝ) := by
    simp [hz0, Prod.norm_def]
  have hb : ∀ t ∈ Ico 0 T,
      ‖Ftr C ρ t (z t)‖ ≤ LT C T * ‖z t‖ + 0 := by
    intro t ht
    have hfst : |(z t).1| ≤ ‖z t‖ := by
      simp only [Prod.norm_def, Real.norm_eq_abs]
      exact le_max_left _ _
    have hsnd : |(z t).2| ≤ ‖z t‖ := by
      simp only [Prod.norm_def, Real.norm_eq_abs]
      exact le_max_right _ _
    simp only [Ftr, Prod.norm_def, Real.norm_eq_abs, add_zero]
    apply max_le
    · calc
        |clampR ρ (z t).2| ≤ |(z t).2| := clampR_abs_le ρ _ hρ
        _ ≤ ‖z t‖ := hsnd
        _ ≤ LT C T * ‖z t‖ := by
          nlinarith [LT_ge_one C T, norm_nonneg (z t)]
    · rw [abs_mul, abs_neg]
      calc
        |potential C t| * |clampR ρ (z t).1| ≤ LT C T * |(z t).1| :=
          mul_le_mul (potential_bound C T t hT1 ⟨ht.1, ht.2.le⟩)
            (clampR_abs_le ρ _ hρ) (abs_nonneg _) hK
        _ ≤ LT C T * ‖z t‖ := mul_le_mul_of_nonneg_left hfst hK
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd hinit hb t ht
  simp only [gronwallBound_ε0, one_mul, sub_zero] at h
  exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK))

/-- Existence for the true system on the time interval from 0 to T. -/
lemma exists_Icc (C T : ℝ) (hT0 : 0 < T) (hT1 : T < 1) :
    ∃ z : ℝ → ℝ × ℝ, z 0 = (0, 1) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt z (F C t (z t)) (Icc 0 T) t := by
  set ρ := Real.exp (LT C T * T) with hρdef
  have hρ : 0 ≤ ρ := (Real.exp_pos _).le
  obtain ⟨z, hz0, hz⟩ := trunc_exists C ρ T hρ hT0 hT1
  have hb := trunc_bound C ρ T hρ hT0 hT1 z hz0 hz
  refine ⟨z, hz0, fun t ht => ?_⟩
  have h1 : |(z t).1| ≤ ρ := le_trans (by simpa using norm_fst_le (z t)) (hb t ht)
  have h2 : |(z t).2| ≤ ρ := le_trans (by simpa using norm_snd_le (z t)) (hb t ht)
  have : Ftr C ρ t (z t) = F C t (z t) := by
    unfold Ftr F
    rw [clampR_of_abs_le ρ _ h1, clampR_of_abs_le ρ _ h2]
  rw [← this]
  exact hz t ht

/-- Uniqueness: solutions on two nested intervals agree on the smaller one. -/
lemma unique_Icc (C T₁ T₂ : ℝ) (h0 : 0 ≤ T₁) (h12 : T₁ ≤ T₂) (hT2 : T₂ < 1)
    (z w : ℝ → ℝ × ℝ)
    (hz0 : z 0 = (0, 1)) (hz : ∀ t ∈ Icc 0 T₁, HasDerivWithinAt z (F C t (z t)) (Icc 0 T₁) t)
    (hw0 : w 0 = (0, 1)) (hw : ∀ t ∈ Icc 0 T₂, HasDerivWithinAt w (F C t (w t)) (Icc 0 T₂) t) :
    EqOn z w (Icc 0 T₁) := by
  have hL : 0 ≤ LT C T₂ := le_trans (by norm_num) (LT_ge_one C T₂)
  have hsub : Icc (0 : ℝ) T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right h12
  have hLip : ∀ t ∈ Ico (0 : ℝ) T₁,
      LipschitzOnWith (LT C T₂).toNNReal (F C t) (univ : Set (ℝ × ℝ)) := by
    intro t ht
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]
    apply norm_prod_le_iff.mpr
    constructor
    · change ‖a.2 - b.2‖ ≤ LT C T₂ * ‖a - b‖
      calc
        ‖a.2 - b.2‖ ≤ ‖a - b‖ := norm_snd_le (a - b)
        _ ≤ LT C T₂ * ‖a - b‖ := le_mul_of_one_le_left (norm_nonneg _) (LT_ge_one C T₂)
    · change ‖-potential C t * a.1 - -potential C t * b.1‖ ≤
        LT C T₂ * ‖a - b‖
      rw [← mul_sub, norm_mul, norm_neg, Real.norm_eq_abs]
      exact mul_le_mul (potential_bound C T₂ t hT2 ⟨ht.1, le_trans ht.2.le h12⟩)
        (norm_fst_le (a - b)) (norm_nonneg _) hL
  apply ODE_solution_unique_of_mem_Icc_right (v := F C)
    (s := fun _ => univ) hLip
  · intro t ht
    exact (hz t ht).continuousWithinAt
  · intro t ht
    apply (hz t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset (Ico_mem_nhdsGE ht.2)
      (fun u hu => ⟨le_trans ht.1 hu.1, hu.2.le⟩)
  · intro t ht
    exact mem_univ _
  · intro t ht
    exact ((hw t (hsub ht)).mono hsub).continuousWithinAt
  · intro t ht
    apply (hw t ⟨ht.1, le_trans ht.2.le h12⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset (Ico_mem_nhdsGE (lt_of_lt_of_le ht.2 h12))
      (fun u hu => ⟨le_trans ht.1 hu.1, hu.2.le⟩)
  · intro t ht
    exact mem_univ _
  · exact hz0.trans hw0.symm

/-- Global existence on the interval from 0 to 1 (excluded), by gluing. -/
lemma existence (C : ℝ) : ∃ x v : ℝ → ℝ, IsSolution C x v := by
  classical
  let Z : ℝ → ℝ → ℝ × ℝ := fun T =>
    if h : 0 < T ∧ T < 1 then Classical.choose (exists_Icc C T h.1 h.2)
    else fun _ => 0
  have hZ (T : ℝ) (hT0 : 0 < T) (hT1 : T < 1) :
      Z T 0 = (0, 1) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (Z T) (F C t (Z T t)) (Icc 0 T) t := by
    dsimp [Z]
    rw [dif_pos ⟨hT0, hT1⟩]
    exact Classical.choose_spec (exists_Icc C T hT0 hT1)
  let τ : ℝ → ℝ := fun t => (1 + t) / 2
  have hτ (t : ℝ) (ht : t ∈ Ico 0 1) :
      0 < τ t ∧ τ t < 1 ∧ t < τ t := by
    dsimp [τ]
    rcases ht with ⟨ht0, ht1⟩
    constructor
    · linarith
    constructor <;> linarith
  let z : ℝ → ℝ × ℝ := fun t => Z (τ t) t
  have hagree (T : ℝ) (hT0 : 0 < T) (hT1 : T < 1) :
      ∀ s ∈ Icc 0 T, z s = Z T s := by
    intro s hs
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 hT1
    obtain ⟨ha0, ha1, hsa⟩ := hτ s ⟨hs.1, hs1⟩
    dsimp [z]
    by_cases haT : τ s ≤ T
    · exact unique_Icc C (τ s) T ha0.le haT hT1
        (Z (τ s)) (Z T) (hZ (τ s) ha0 ha1).1 (hZ (τ s) ha0 ha1).2
        (hZ T hT0 hT1).1 (hZ T hT0 hT1).2 ⟨hs.1, hsa.le⟩
    · exact (unique_Icc C T (τ s) hT0.le (le_of_not_ge haT) ha1
        (Z T) (Z (τ s)) (hZ T hT0 hT1).1 (hZ T hT0 hT1).2
        (hZ (τ s) ha0 ha1).1 (hZ (τ s) ha0 ha1).2 hs).symm
  have hz0 : z 0 = (0, 1) := by
    exact (hZ (τ 0) (by norm_num [τ]) (by norm_num [τ])).1
  refine ⟨fun t => (z t).1, fun t => (z t).2, ?_⟩
  refine ⟨congrArg Prod.fst hz0, congrArg Prod.snd hz0, ?_⟩
  intro t ht
  obtain ⟨hT0, hT1, htT⟩ := hτ t ht
  have htcc : t ∈ Icc 0 (τ t) := ⟨ht.1, htT.le⟩
  have hlocal : HasDerivWithinAt z (F C t (z t)) (Icc 0 (τ t)) t := by
    exact ((hZ (τ t) hT0 hT1).2 t htcc).congr
      (hagree (τ t) hT0 hT1) rfl
  have hmem : Icc 0 (τ t) ∈ 𝓝[Ico 0 1] t := by
    apply mem_nhdsWithin.mpr
    refine ⟨Iio (τ t), isOpen_Iio, htT, ?_⟩
    intro s hs
    exact ⟨hs.2.1, le_of_lt hs.1⟩
  have hd : HasDerivWithinAt z (F C t (z t)) (Ico 0 1) t :=
    hlocal.mono_of_mem_nhdsWithin hmem
  constructor
  · simpa [F, Function.comp_def] using
      (hasFDerivAt_fst.comp_hasDerivWithinAt t hd)
  · simpa [F, Function.comp_def] using
      (hasFDerivAt_snd.comp_hasDerivWithinAt t hd)

lemma sol_contX (C : ℝ) (x v : ℝ → ℝ) (h : IsSolution C x v) : ContinuousOn x (Ico 0 1) := by
  exact fun t ht => (h.2.2 t ht).1.continuousWithinAt

lemma sol_contV (C : ℝ) (x v : ℝ → ℝ) (h : IsSolution C x v) : ContinuousOn v (Ico 0 1) := by
  exact fun t ht => (h.2.2 t ht).2.continuousWithinAt

/-- Phase one: the velocity stays at least one half before time 4π²/C. -/
lemma phase1 (C : ℝ) (hC : 400 * π ^ 2 < C) (x v : ℝ → ℝ) (h : IsSolution C x v) :
    ∀ t ∈ Icc 0 (4 * π ^ 2 / C), 1 / 2 ≤ v t := by
  let T : ℝ := 4 * π ^ 2 / C
  have hp : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
  have hC0 : 0 < C := by linarith
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hTsmall : T < 1 / 100 := by
    dsimp [T]
    apply (div_lt_iff₀ hC0).2
    linarith
  have hT1 : T < 1 := by linarith
  have hCT : C * T = 4 * π ^ 2 := by
    dsimp [T]
    field_simp
  have hpi : π ^ 2 < 10 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hpot : ∀ s ∈ Icc 0 T, |potential C s| ≤ 80 := by
    intro s hs
    have hs1 : s < 1 / 100 := lt_of_le_of_lt hs.2 hTsmall
    have hd : (1 : ℝ) / 2 ≤ (1 - s) ^ 2 := by nlinarith [sq_nonneg s]
    have hd0 : 0 < (1 - s) ^ 2 := by linarith
    have hcs : C * s ≤ 4 * π ^ 2 := by
      calc C * s ≤ C * T := mul_le_mul_of_nonneg_left hs.2 hC0.le
           _ = 4 * π ^ 2 := hCT
    have hq0 : 0 ≤ C * s / (1 - s) ^ 2 :=
      div_nonneg (mul_nonneg hC0.le hs.1) (sq_nonneg _)
    have hq : C * s / (1 - s) ^ 2 ≤ 8 * π ^ 2 := by
      apply (div_le_iff₀ hd0).2
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hd)]
    unfold potential
    apply abs_le.mpr
    constructor <;> nlinarith
  let e : ℝ → ℝ × ℝ := fun s => (x s - s, v s - 1)
  let d : ℝ → ℝ × ℝ := fun s => (v s - 1, -potential C s * x s)
  have hsub : Icc 0 T ⊆ Ico (0 : ℝ) 1 := by
    intro s hs
    exact ⟨hs.1, lt_of_le_of_lt hs.2 hT1⟩
  have he : ContinuousOn e (Icc 0 T) := by
    exact (((sol_contX C x v h).mono hsub).sub continuousOn_id).prodMk
      (((sol_contV C x v h).mono hsub).sub continuousOn_const)
  have hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt e (d s) (Ici s) s := by
    intro s hs
    have hs1 : s < 1 := lt_trans hs.2 hT1
    have hds := h.2.2 s ⟨hs.1, hs1⟩
    have hh : HasDerivWithinAt e (d s) (Ico 0 1) s := by
      exact (hds.1.sub (hasDerivWithinAt_id s (Ico 0 1))).prodMk
        (hds.2.sub_const 1)
    apply hh.mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Ico_mem_nhdsGE hs1)
      (fun y hy => ⟨le_trans hs.1 hy.1, hy.2⟩)
  have he0 : ‖e 0‖ ≤ (0 : ℝ) := by simp [e, h.1, h.2.1]
  have hb : ∀ s ∈ Ico 0 T, ‖d s‖ ≤ 80 * ‖e s‖ + 80 * T := by
    intro s hs
    have hv : |v s - 1| ≤ ‖e s‖ := by
      exact le_max_right _ _
    have hx : |x s - s| ≤ ‖e s‖ := by
      exact le_max_left _ _
    have hxx : |x s| ≤ ‖e s‖ + T := by
      calc |x s| = |(x s - s) + s| := by congr 1; ring
           _ ≤ |x s - s| + |s| := abs_add_le _ _
           _ ≤ ‖e s‖ + T := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
    have hpots := hpot s ⟨hs.1, hs.2.le⟩
    have hvb : |v s - 1| ≤ 80 * ‖e s‖ + 80 * T := by
      nlinarith [norm_nonneg (e s)]
    have hxb : |-potential C s * x s| ≤ 80 * ‖e s‖ + 80 * T := by
      calc |-potential C s * x s| = |potential C s| * |x s| := by rw [abs_mul, abs_neg]
           _ ≤ 80 * |x s| := mul_le_mul_of_nonneg_right hpots (abs_nonneg _)
           _ ≤ 80 * ‖e s‖ + 80 * T := by linarith
    change max |v s - 1| |-potential C s * x s| ≤ _
    exact max_le hvb hxb
  intro t ht
  have hgt := norm_le_gronwallBound_of_norm_deriv_right_le he hd he0 hb t ht
  have hexp : Real.exp (80 * t) < 3 := by
    have htT : t ≤ T := ht.2
    have hh : 80 * t ≤ 1 := by linarith
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr hh) (by linarith [Real.exp_one_lt_d9])
  have hgb : gronwallBound 0 80 (80 * T) (t - 0) ≤ 2 * T := by
    rw [gronwallBound_of_K_ne_0 (by norm_num : (80 : ℝ) ≠ 0)]
    simp only [zero_mul, zero_add, sub_zero]
    have heq : 80 * T / 80 = T := by ring
    rw [heq]
    nlinarith
  have hv : |v t - 1| ≤ ‖e t‖ := le_max_right _ _
  have hvlow := (abs_le.mp (hv.trans (hgt.trans hgb))).1
  linarith

lemma phase1_pos (C : ℝ) (hC : 400 * π ^ 2 < C) (x v : ℝ → ℝ) (h : IsSolution C x v) :
    ∀ t ∈ Ioc 0 (4 * π ^ 2 / C), 0 < x t := by
  have hpi : 0 < π ^ 2 := by positivity
  have hCpos : 0 < C := by linarith
  have ht1 : 4 * π ^ 2 / C < 1 := by rw [div_lt_one hCpos]; linarith
  have hv := phase1 C hC x v h
  have hmono : StrictMonoOn x (Icc 0 (4 * π ^ 2 / C)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := v) (convex_Icc _ _)
      ((sol_contX C x v h).mono (Icc_subset_Ico_right ht1)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le, by linarith [hs.2]⟩
      have hd : HasDerivAt x (v s) s :=
        (h.2.2 s hs').1.hasDerivAt (Ico_mem_nhds hs.1 (by linarith [hs.2]))
      exact hd.hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have := hv s ⟨hs.1.le, hs.2.le⟩
      linarith
  intro t ht
  have h0 : x 0 = 0 := h.1
  have := hmono ⟨le_refl 0, div_nonneg (by positivity) hCpos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  linarith

lemma potential_nonpos (C t : ℝ) (hC : 0 < C) (ht : 4 * π ^ 2 / C ≤ t) (ht1 : t < 1) :
    potential C t ≤ 0 := by
  unfold potential
  have h0 : 0 ≤ 4 * π ^ 2 / C := div_nonneg (by positivity) hC.le
  have ht0 : 0 ≤ t := le_trans h0 ht
  have hCt : 4 * π ^ 2 ≤ C * t := by
    have := ht
    rw [div_le_iff₀ hC] at this
    linarith [mul_comm t C]
  have hs : 0 < (1 - t) ^ 2 := pow_pos (by linarith) 2
  have hs1 : (1 - t) ^ 2 ≤ 1 := by nlinarith
  have : C * t ≤ C * t / (1 - t) ^ 2 := by
    rw [le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hs1 (mul_nonneg hC.le ht0)]
  linarith

/-- Phase two: position times velocity is nondecreasing after time 4π²/C. -/
lemma phase2 (C : ℝ) (hC : 400 * π ^ 2 < C) (x v : ℝ → ℝ) (h : IsSolution C x v) :
    ∀ t ∈ Ico (4 * π ^ 2 / C) 1,
      x (4 * π ^ 2 / C) * v (4 * π ^ 2 / C) ≤ x t * v t := by
  have hpi : 0 < π ^ 2 := by positivity
  have hCpos : 0 < C := by linarith
  have h0 : 0 ≤ 4 * π ^ 2 / C := div_nonneg (by positivity) hCpos.le
  have hsub : Ico (4 * π ^ 2 / C) 1 ⊆ Ico 0 1 := Ico_subset_Ico_left h0
  have hcont : ContinuousOn (fun s => x s * v s) (Ico (4 * π ^ 2 / C) 1) :=
    ((sol_contX C x v h).mul (sol_contV C x v h)).mono hsub
  have hmono : MonotoneOn (fun s => x s * v s) (Ico (4 * π ^ 2 / C) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => v s * v s + x s * (-potential C s * x s)) (convex_Ico _ _) hcont ?_ ?_
    · intro s hs
      rw [interior_Ico] at hs
      have hs' : s ∈ Ico (0:ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      have hn : Ico (0:ℝ) 1 ∈ 𝓝 s := Ico_mem_nhds (by linarith [hs.1]) hs.2
      have hx := (h.2.2 s hs').1.hasDerivAt hn
      have hv := (h.2.2 s hs').2.hasDerivAt hn
      exact (hx.mul hv).hasDerivWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      have hq := potential_nonpos C s hCpos hs.1.le hs.2
      have h1 : 0 ≤ -potential C s * x s ^ 2 := mul_nonneg (neg_nonneg.mpr hq) (sq_nonneg (x s))
      nlinarith [mul_self_nonneg (v s)]
  intro t ht
  exact hmono ⟨le_refl _, lt_of_le_of_lt ht.1 ht.2⟩ ht ht.1

lemma pos_main (C : ℝ) (hC : 400 * π ^ 2 < C) (x v : ℝ → ℝ) (h : IsSolution C x v) :
    ∀ t ∈ Ioo (0 : ℝ) 1, 0 < x t := by
  have hpi : 0 < π ^ 2 := by positivity
  have hCpos : 0 < C := by linarith
  have ht₁pos : 0 < 4 * π ^ 2 / C := div_pos (by positivity) hCpos
  have ht₁1 : 4 * π ^ 2 / C < 1 := by rw [div_lt_one hCpos]; linarith
  intro t ht
  rcases le_or_gt t (4 * π ^ 2 / C) with htt | htt
  · exact phase1_pos C hC x v h t ⟨ht.1, htt⟩
  · have hx1 : 0 < x (4 * π ^ 2 / C) := phase1_pos C hC x v h _ ⟨ht₁pos, le_refl _⟩
    have hv1 : 1 / 2 ≤ v (4 * π ^ 2 / C) := phase1 C hC x v h _ ⟨ht₁pos.le, le_refl _⟩
    have hP : 0 < x (4 * π ^ 2 / C) * v (4 * π ^ 2 / C) := mul_pos hx1 (by linarith)
    by_contra hneg
    rw [not_lt] at hneg
    have hcont : ContinuousOn x (Icc (4 * π ^ 2 / C) t) :=
      (sol_contX C x v h).mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)
    obtain ⟨s, hs, hxs⟩ := intermediate_value_Icc' htt.le hcont ⟨hneg, hx1.le⟩
    have := phase2 C hC x v h s ⟨hs.1, by linarith [hs.2, ht.2]⟩
    rw [hxs, zero_mul] at this
    linarith

end OMA.Sol456495

theorem OMA.solution : type_of% @OMA.S_mo_456495.main := by
  refine ⟨400 * Real.pi ^ 2, by positivity, fun C hC => ⟨OMA.Sol456495.existence C, ?_⟩⟩
  exact fun x v h => OMA.Sol456495.pos_main C hC x v h
