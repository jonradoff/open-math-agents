import OMAStatements.S_mo_503748

open Set Filter Topology

namespace OMA.Sol503748

/-- Clamp a real number to the interval from lo to hi. -/
noncomputable def clampI (lo hi x : ℝ) : ℝ := max lo (min hi x)

lemma clampI_lip (lo hi x y : ℝ) : |clampI lo hi x - clampI lo hi y| ≤ |x - y| := by
  unfold clampI
  have h1 := abs_max_sub_max_le_max lo (min hi x) lo (min hi y)
  have h2 := abs_min_sub_min_le_max hi x hi y
  simp only [sub_self, abs_zero] at h1 h2
  have h3 : max 0 |x - y| = |x - y| := max_eq_right (abs_nonneg _)
  have h4 : max 0 |min hi x - min hi y| = |min hi x - min hi y| := max_eq_right (abs_nonneg _)
  rw [h4] at h1
  rw [h3] at h2
  linarith

lemma clampI_ge (lo hi x : ℝ) : lo ≤ clampI lo hi x := le_max_left _ _

lemma clampI_le (lo hi x : ℝ) (h : lo ≤ hi) : clampI lo hi x ≤ hi :=
  max_le h (min_le_left _ _)

lemma clampI_of_mem (lo hi x : ℝ) (h1 : lo ≤ x) (h2 : x ≤ hi) : clampI lo hi x = x := by
  unfold clampI
  rw [min_eq_right h2, max_eq_right h1]

lemma lin2 (A B e₁ e₂ d : ℝ) (h1 : |e₁| ≤ d) (h2 : |e₂| ≤ d) :
    |A * e₁ + B * e₂| ≤ (|A| + |B|) * d := by
  calc |A * e₁ + B * e₂| ≤ |A * e₁| + |B * e₂| := abs_add_le _ _
    _ = |A| * |e₁| + |B| * |e₂| := by rw [abs_mul, abs_mul]
    _ ≤ |A| * d + |B| * d :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (|A| + |B|) * d := by ring

/-- Picard–Lindelöf for a globally Lipschitz, bounded autonomous field on the plane. -/
lemma exists_sol (G : ℝ × ℝ → ℝ × ℝ) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hlip : ∀ z w, ‖G z - G w‖ ≤ K * ‖z - w‖) (hb : ∀ z, ‖G z‖ ≤ L) (z₀ : ℝ × ℝ) (T : ℝ)
    (hT : 0 < T) :
    ∃ z : ℝ → ℝ × ℝ, z 0 = z₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt z (G (z t)) (Icc 0 T) t := by
  let K' : NNReal := ⟨K, hK⟩
  let L' : NNReal := ⟨L, hL⟩
  let A : NNReal := ⟨L * T, mul_nonneg hL hT.le⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hf : IsPicardLindelof (fun _ => G) t₀ z₀ A 0 L' K' := by
    constructor
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip z w
    · intro z hz
      exact continuousOn_const
    · intro t ht z hz
      exact hb z
    · change L * max (T - 0) (0 - 0) ≤ L * T - 0
      simp only [sub_zero, max_eq_left hT.le, le_refl]
  exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hf

/-- The clamped field: the state is clamped to the box from a to r times b - δ to b + δ. -/
noncomputable def fld (l₁ l₂ β₀ β₁ β₂ a b r δ C : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-l₁ * clampI a r z.1 + l₁ * (β₀ - β₁ * clampI a r z.1 + β₂ * clampI (b - δ) (b + δ) z.2) * C,
   -l₂ * clampI (b - δ) (b + δ) z.2 +
     l₂ * (β₀ - β₁ * clampI a r z.1 + β₂ * clampI (b - δ) (b + δ) z.2) ^ 2)

/-- The clamped state lies in the box, where the rate expression is between -M and φ₀/2. -/
lemma box_of (β₀ β₁ β₂ a b r δ M : ℝ) (z : ℝ × ℝ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (har : a ≤ r)
    (hδ0 : 0 ≤ δ) (hδ : 2 * (β₂ * δ) ≤ -(β₀ - β₁ * a + β₂ * b))
    (hM : -(β₀ - β₁ * a + β₂ * b) + β₁ * (r - a) + β₂ * δ ≤ M) :
    a ≤ clampI a r z.1 ∧ clampI a r z.1 ≤ r ∧ b - δ ≤ clampI (b - δ) (b + δ) z.2 ∧
      clampI (b - δ) (b + δ) z.2 ≤ b + δ ∧
      -M ≤ β₀ - β₁ * clampI a r z.1 + β₂ * clampI (b - δ) (b + δ) z.2 ∧
      β₀ - β₁ * clampI a r z.1 + β₂ * clampI (b - δ) (b + δ) z.2 ≤
        (β₀ - β₁ * a + β₂ * b) / 2 := by
  have hu1 := clampI_ge a r z.1
  have hu2 := clampI_le a r z.1 har
  have hv1 := clampI_ge (b - δ) (b + δ) z.2
  have hv2 := clampI_le (b - δ) (b + δ) z.2 (by linarith)
  generalize clampI a r z.1 = u at *
  generalize clampI (b - δ) (b + δ) z.2 = v at *
  have h1 : β₁ * a ≤ β₁ * u := mul_le_mul_of_nonneg_left hu1 hβ₁.le
  have h2 : β₁ * u ≤ β₁ * r := mul_le_mul_of_nonneg_left hu2 hβ₁.le
  have h3 : β₂ * (b - δ) ≤ β₂ * v := mul_le_mul_of_nonneg_left hv1 hβ₂.le
  have h4 : β₂ * v ≤ β₂ * (b + δ) := mul_le_mul_of_nonneg_left hv2 hβ₂.le
  refine ⟨hu1, hu2, hv1, hv2, ?_, ?_⟩ <;> nlinarith

lemma fld_lip (l₁ l₂ β₀ β₁ β₂ a b r δ M C : ℝ) (hl₂ : 0 < l₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (har : a ≤ r) (hδ0 : 0 ≤ δ) (hδ : 2 * (β₂ * δ) ≤ -(β₀ - β₁ * a + β₂ * b))
    (hM : -(β₀ - β₁ * a + β₂ * b) + β₁ * (r - a) + β₂ * δ ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z w : ℝ × ℝ,
      ‖fld l₁ l₂ β₀ β₁ β₂ a b r δ C z - fld l₁ l₂ β₀ β₁ β₂ a b r δ C w‖ ≤ K * ‖z - w‖ := by
  have hM0 : 0 ≤ M := by
    nlinarith [mul_nonneg hβ₂.le hδ0, mul_nonneg hβ₁.le (sub_nonneg.mpr har)]
  have e1 : 0 ≤ l₂ * β₁ * (2 * M) := mul_nonneg (mul_nonneg hl₂.le hβ₁.le) (by linarith)
  have e2 : 0 ≤ l₂ * β₂ * (2 * M) := mul_nonneg (mul_nonneg hl₂.le hβ₂.le) (by linarith)
  have e3 : 0 ≤ |-l₁ - l₁ * C * β₁| + |l₁ * C * β₂| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨(|-l₁ - l₁ * C * β₁| + |l₁ * C * β₂|) + (l₂ * β₁ * (2 * M) + (l₂ + l₂ * β₂ * (2 * M))),
    by linarith, fun z w => ?_⟩
  obtain ⟨hu1, hu2, hv1, hv2, hφ1, hφ2⟩ := box_of β₀ β₁ β₂ a b r δ M z hβ₁ hβ₂ har hδ0 hδ hM
  obtain ⟨hu1', hu2', hv1', hv2', hφ1', hφ2'⟩ :=
    box_of β₀ β₁ β₂ a b r δ M w hβ₁ hβ₂ har hδ0 hδ hM
  have he1 : |clampI a r z.1 - clampI a r w.1| ≤ ‖z - w‖ :=
    (clampI_lip _ _ _ _).trans
      (by simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (z - w))
  have he2 : |clampI (b - δ) (b + δ) z.2 - clampI (b - δ) (b + δ) w.2| ≤ ‖z - w‖ :=
    (clampI_lip _ _ _ _).trans
      (by simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (z - w))
  have hφ0 : (β₀ - β₁ * a + β₂ * b) / 2 ≤ 0 := by linarith [mul_nonneg hβ₂.le hδ0]
  simp only [fld]
  generalize clampI a r z.1 = u at *
  generalize clampI a r w.1 = u' at *
  generalize clampI (b - δ) (b + δ) z.2 = v at *
  generalize clampI (b - δ) (b + δ) w.2 = v' at *
  rw [norm_prod_le_iff]
  simp only [Prod.mk_sub_mk, Real.norm_eq_abs]
  constructor
  · calc _ = |(-l₁ - l₁ * C * β₁) * (u - u') + (l₁ * C * β₂) * (v - v')| := by
          congr 1; ring
      _ ≤ (|-l₁ - l₁ * C * β₁| + |l₁ * C * β₂|) * ‖z - w‖ := lin2 _ _ _ _ _ he1 he2
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have hs1 : -(2 * M) ≤ (β₀ - β₁ * u + β₂ * v) + (β₀ - β₁ * u' + β₂ * v') := by linarith
    have hs2 : (β₀ - β₁ * u + β₂ * v) + (β₀ - β₁ * u' + β₂ * v') ≤ 0 := by linarith
    have hcoef : |-l₂ * β₁ * ((β₀ - β₁ * u + β₂ * v) + (β₀ - β₁ * u' + β₂ * v'))| +
        |-l₂ + l₂ * β₂ * ((β₀ - β₁ * u + β₂ * v) + (β₀ - β₁ * u' + β₂ * v'))| ≤
        (|-l₁ - l₁ * C * β₁| + |l₁ * C * β₂|) +
          (l₂ * β₁ * (2 * M) + (l₂ + l₂ * β₂ * (2 * M))) := by
      generalize (β₀ - β₁ * u + β₂ * v) + (β₀ - β₁ * u' + β₂ * v') = s at hs1 hs2 ⊢
      have hA : |-l₂ * β₁ * s| ≤ l₂ * β₁ * (2 * M) := by
        rw [abs_le]
        constructor <;>
          nlinarith [mul_nonneg (mul_nonneg hl₂.le hβ₁.le) (show 0 ≤ 2 * M + s by linarith),
            mul_nonneg (mul_nonneg hl₂.le hβ₁.le) (show 0 ≤ -s by linarith)]
      have hB : |-l₂ + l₂ * β₂ * s| ≤ l₂ + l₂ * β₂ * (2 * M) := by
        rw [abs_le]
        constructor <;>
          nlinarith [mul_nonneg (mul_nonneg hl₂.le hβ₂.le) (show 0 ≤ 2 * M + s by linarith),
            mul_nonneg (mul_nonneg hl₂.le hβ₂.le) (show 0 ≤ -s by linarith)]
      linarith
    calc _ = |(-l₂ * β₁ * ((β₀ - β₁ * u + β₂ * v) + (β₀ - β₁ * u' + β₂ * v'))) * (u - u') +
          (-l₂ + l₂ * β₂ * ((β₀ - β₁ * u + β₂ * v) + (β₀ - β₁ * u' + β₂ * v'))) * (v - v')| := by
          congr 1; ring
      _ ≤ (|-l₂ * β₁ * ((β₀ - β₁ * u + β₂ * v) + (β₀ - β₁ * u' + β₂ * v'))| +
          |-l₂ + l₂ * β₂ * ((β₀ - β₁ * u + β₂ * v) + (β₀ - β₁ * u' + β₂ * v'))|) * ‖z - w‖ :=
          lin2 _ _ _ _ _ he1 he2
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)

lemma fld_snd_bound (l₁ l₂ β₀ β₁ β₂ a b r δ M C : ℝ) (z : ℝ × ℝ) (hl₂ : 0 < l₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (har : a ≤ r) (hδ0 : 0 ≤ δ) (hδ : 2 * (β₂ * δ) ≤ -(β₀ - β₁ * a + β₂ * b))
    (hM : -(β₀ - β₁ * a + β₂ * b) + β₁ * (r - a) + β₂ * δ ≤ M) :
    |(fld l₁ l₂ β₀ β₁ β₂ a b r δ C z).2| ≤ l₂ * (|b| + δ) + l₂ * M ^ 2 := by
  obtain ⟨hu1, hu2, hv1, hv2, hφ1, hφ2⟩ := box_of β₀ β₁ β₂ a b r δ M z hβ₁ hβ₂ har hδ0 hδ hM
  have hφ0 : (β₀ - β₁ * a + β₂ * b) / 2 ≤ 0 := by linarith [mul_nonneg hβ₂.le hδ0]
  simp only [fld]
  generalize clampI a r z.1 = u at *
  generalize clampI (b - δ) (b + δ) z.2 = v at *
  generalize β₀ - β₁ * u + β₂ * v = φ at *
  have hsq : φ ^ 2 ≤ M ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ M + φ by linarith) (show 0 ≤ M - φ by linarith)]
  have hv' : -v ≤ |b| + δ := by linarith [neg_abs_le b]
  have hv'' : v ≤ |b| + δ := by linarith [le_abs_self b]
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hv'' hl₂.le, mul_nonneg hl₂.le (sq_nonneg φ),
      mul_nonneg hl₂.le (sq_nonneg M)]
  · nlinarith [mul_le_mul_of_nonneg_left hv' hl₂.le, mul_le_mul_of_nonneg_left hsq hl₂.le]

lemma fld_bound (l₁ l₂ β₀ β₁ β₂ a b r δ M C : ℝ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (har : a ≤ r) (hδ0 : 0 ≤ δ) (hδ : 2 * (β₂ * δ) ≤ -(β₀ - β₁ * a + β₂ * b))
    (hM : -(β₀ - β₁ * a + β₂ * b) + β₁ * (r - a) + β₂ * δ ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z, ‖fld l₁ l₂ β₀ β₁ β₂ a b r δ C z‖ ≤ L := by
  have hM0 : 0 ≤ M := by
    nlinarith [mul_nonneg hβ₂.le hδ0, mul_nonneg hβ₁.le (sub_nonneg.mpr har)]
  have e1 : 0 ≤ l₁ * (|a| + |r|) := mul_nonneg hl₁.le (add_nonneg (abs_nonneg a) (abs_nonneg r))
  have e2 : 0 ≤ l₁ * M * |C| := mul_nonneg (mul_nonneg hl₁.le hM0) (abs_nonneg C)
  have e3 : 0 ≤ l₂ * (|b| + δ) := mul_nonneg hl₂.le (add_nonneg (abs_nonneg b) hδ0)
  have e4 : 0 ≤ l₂ * M ^ 2 := mul_nonneg hl₂.le (sq_nonneg M)
  refine ⟨l₁ * (|a| + |r|) + l₁ * M * |C| + (l₂ * (|b| + δ) + l₂ * M ^ 2), by linarith,
    fun z => ?_⟩
  have h2 := fld_snd_bound l₁ l₂ β₀ β₁ β₂ a b r δ M C z hl₂ hβ₁ hβ₂ har hδ0 hδ hM
  obtain ⟨hu1, hu2, hv1, hv2, hφ1, hφ2⟩ := box_of β₀ β₁ β₂ a b r δ M z hβ₁ hβ₂ har hδ0 hδ hM
  have hφ0 : (β₀ - β₁ * a + β₂ * b) / 2 ≤ 0 := by linarith [mul_nonneg hβ₂.le hδ0]
  rw [norm_prod_le_iff]
  simp only [Real.norm_eq_abs]
  refine ⟨?_, by linarith⟩
  simp only [fld]
  generalize clampI a r z.1 = u at *
  generalize clampI (b - δ) (b + δ) z.2 = v at *
  generalize β₀ - β₁ * u + β₂ * v = φ at *
  have hu : |u| ≤ |a| + |r| :=
    abs_le.mpr ⟨by linarith [neg_abs_le a, abs_nonneg r], by linarith [le_abs_self r, abs_nonneg a]⟩
  have hφ : |φ| ≤ M := abs_le.mpr ⟨hφ1, by linarith⟩
  calc |-l₁ * u + l₁ * φ * C| ≤ |-l₁ * u| + |l₁ * φ * C| := abs_add_le _ _
    _ = l₁ * |u| + l₁ * |φ| * |C| := by rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hl₁]
    _ ≤ l₁ * (|a| + |r|) + l₁ * M * |C| :=
        add_le_add (mul_le_mul_of_nonneg_left hu hl₁.le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ hl₁.le) (abs_nonneg C))
    _ ≤ _ := by linarith

lemma fld_fst_lower (l₁ l₂ β₀ β₁ β₂ a b r δ M C : ℝ) (z : ℝ × ℝ) (hl₁ : 0 < l₁) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (har : a ≤ r) (hδ0 : 0 ≤ δ) (hδ : 2 * (β₂ * δ) ≤ -(β₀ - β₁ * a + β₂ * b))
    (hM : -(β₀ - β₁ * a + β₂ * b) + β₁ * (r - a) + β₂ * δ ≤ M) (hC : C ≤ 0) :
    l₁ * ((β₀ - β₁ * a + β₂ * b) / 2 * C - (|a| + |r|)) ≤
      (fld l₁ l₂ β₀ β₁ β₂ a b r δ C z).1 := by
  obtain ⟨hu1, hu2, hv1, hv2, hφ1, hφ2⟩ := box_of β₀ β₁ β₂ a b r δ M z hβ₁ hβ₂ har hδ0 hδ hM
  simp only [fld]
  generalize clampI a r z.1 = u at *
  generalize clampI (b - δ) (b + δ) z.2 = v at *
  generalize β₀ - β₁ * u + β₂ * v = φ at *
  have h1 : (β₀ - β₁ * a + β₂ * b) / 2 * C ≤ φ * C := mul_le_mul_of_nonpos_right hφ2 hC
  have h2 : u ≤ |a| + |r| := by linarith [le_abs_self r, abs_nonneg a]
  have h3 := mul_le_mul_of_nonneg_left
    (show (β₀ - β₁ * a + β₂ * b) / 2 * C - (|a| + |r|) ≤ φ * C - u by linarith) hl₁.le
  linarith

/-- For a fixed control C, the solution reaches the target. -/
lemma reach (l₁ l₂ β₀ β₁ β₂ a b r δ M T C : ℝ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (har : a < r) (hδ0 : 0 ≤ δ) (hδ : 2 * (β₂ * δ) ≤ -(β₀ - β₁ * a + β₂ * b))
    (hM : -(β₀ - β₁ * a + β₂ * b) + β₁ * (r - a) + β₂ * δ ≤ M) (hT : 0 < T)
    (hTB : (l₂ * (|b| + δ) + l₂ * M ^ 2) * T ≤ δ) (hC : C ≤ 0)
    (hreach : r - a ≤ l₁ * ((β₀ - β₁ * a + β₂ * b) / 2 * C - (|a| + |r|)) * T) :
    ∃ t : ℝ, 0 < t ∧ ∃ R₁ R₂ : ℝ → ℝ, R₁ 0 = a ∧ R₂ 0 = b ∧
      (∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivWithinAt R₁
          (-l₁ * R₁ s + l₁ * (β₀ - β₁ * R₁ s + β₂ * R₂ s) * C) (Set.Icc 0 t) s ∧
        HasDerivWithinAt R₂
          (-l₂ * R₂ s + l₂ * (β₀ - β₁ * R₁ s + β₂ * R₂ s) ^ 2) (Set.Icc 0 t) s) ∧
      R₁ t = r := by
  obtain ⟨K, hK, hlip⟩ := fld_lip l₁ l₂ β₀ β₁ β₂ a b r δ M C hl₂ hβ₁ hβ₂ har.le hδ0 hδ hM
  obtain ⟨L, hL, hbd⟩ := fld_bound l₁ l₂ β₀ β₁ β₂ a b r δ M C hl₁ hl₂ hβ₁ hβ₂ har.le hδ0 hδ hM
  obtain ⟨z, hz0, hz⟩ :=
    exists_sol (fld l₁ l₂ β₀ β₁ β₂ a b r δ C) K L hK hL hlip hbd (a, b) T hT
  have hR₁ : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => (z s).1)
      (fld l₁ l₂ β₀ β₁ β₂ a b r δ C (z s)).1 (Icc 0 T) s := fun s hs => by
    simpa [Function.comp_def] using hasFDerivAt_fst.comp_hasDerivWithinAt s (hz s hs)
  have hR₂ : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => (z s).2)
      (fld l₁ l₂ β₀ β₁ β₂ a b r δ C (z s)).2 (Icc 0 T) s := fun s hs => by
    simpa [Function.comp_def] using hasFDerivAt_snd.comp_hasDerivWithinAt s (hz s hs)
  have hcont : ContinuousOn (fun s => (z s).1) (Icc 0 T) :=
    fun s hs => (hR₁ s hs).continuousWithinAt
  have hlow : ∀ s, l₁ * ((β₀ - β₁ * a + β₂ * b) / 2 * C - (|a| + |r|)) ≤
      (fld l₁ l₂ β₀ β₁ β₂ a b r δ C (z s)).1 := fun s =>
    fld_fst_lower l₁ l₂ β₀ β₁ β₂ a b r δ M C (z s) hl₁ hβ₁ hβ₂ har.le hδ0 hδ hM hC
  generalize l₁ * ((β₀ - β₁ * a + β₂ * b) / 2 * C - (|a| + |r|)) = c at hlow hreach
  have hc0 : 0 < c := by
    by_contra h
    have h' : c ≤ 0 := not_lt.mp h
    nlinarith
  have hmono : MonotoneOn (fun s => (z s).1 - c * s) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => (fld l₁ l₂ β₀ β₁ β₂ a b r δ C (z s)).1 - c * 1) (convex_Icc 0 T) ?_ ?_ ?_
    · exact hcont.sub (continuousOn_const.mul continuousOn_id)
    · intro x hx
      rw [interior_Icc] at hx
      have h := (hR₁ x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      exact (h.sub ((hasDerivAt_id' x).const_mul c)).hasDerivWithinAt
    · intro x hx
      show 0 ≤ (fld l₁ l₂ β₀ β₁ β₂ a b r δ C (z x)).1 - c * 1
      linarith [hlow x]
  have hRT : r ≤ (z T).1 := by
    have h := hmono ⟨le_refl 0, hT.le⟩ ⟨hT.le, le_refl T⟩ hT.le
    simp only [hz0, mul_zero, sub_zero] at h
    linarith
  have hmem : r ∈ Icc ((fun s => (z s).1) 0) ((fun s => (z s).1) T) := by
    constructor
    · show (z 0).1 ≤ r
      rw [hz0]
      exact har.le
    · exact hRT
  obtain ⟨t, ⟨ht0, htT⟩, hRt⟩ := intermediate_value_Icc hT.le hcont hmem
  have hRt' : (z t).1 = r := hRt
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht0 with h | h
    · exfalso
      rw [← h, hz0] at hRt'
      exact (ne_of_lt har) hRt'
    · exact h
  have hB0 : 0 ≤ l₂ * (|b| + δ) + l₂ * M ^ 2 := by
    have := mul_nonneg hl₂.le (add_nonneg (abs_nonneg b) hδ0)
    have := mul_nonneg hl₂.le (sq_nonneg M)
    linarith
  have hB2 : ∀ s ∈ Icc 0 T, |(z s).2 - b| ≤ (l₂ * (|b| + δ) + l₂ * M ^ 2) * s := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => (z s).2)
      (f' := fun s => (fld l₁ l₂ β₀ β₁ β₂ a b r δ C (z s)).2)
      (C := l₂ * (|b| + δ) + l₂ * M ^ 2) hR₂ (fun s _ => by
        rw [Real.norm_eq_abs]
        exact fld_snd_bound l₁ l₂ β₀ β₁ β₂ a b r δ M C (z s) hl₂ hβ₁ hβ₂ har.le hδ0 hδ hM)
    intro s hs
    have h' := h s hs
    simp only [Real.norm_eq_abs, hz0, sub_zero] at h'
    exact h'
  refine ⟨t, ht_pos, fun s => (z s).1, fun s => (z s).2, ?_, ?_, ?_, hRt⟩
  · show (z 0).1 = a
    rw [hz0]
  · show (z 0).2 = b
    rw [hz0]
  · intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
    have hu1 : a ≤ (z s).1 := by
      have h := hmono ⟨le_refl 0, hT.le⟩ hsT hs.1
      simp only [hz0, mul_zero, sub_zero] at h
      nlinarith [mul_nonneg hc0.le hs.1]
    have hu2 : (z s).1 ≤ r := by
      have h := hmono hsT ⟨ht0, htT⟩ hs.2
      simp only at h
      rw [hRt'] at h
      nlinarith [mul_le_mul_of_nonneg_left hs.2 hc0.le]
    have hv := hB2 s hsT
    have hv' : (l₂ * (|b| + δ) + l₂ * M ^ 2) * s ≤ δ :=
      le_trans (mul_le_mul_of_nonneg_left hsT.2 hB0) hTB
    have hv1 : b - δ ≤ (z s).2 := by linarith [neg_abs_le ((z s).2 - b)]
    have hv2 : (z s).2 ≤ b + δ := by linarith [le_abs_self ((z s).2 - b)]
    have heq : fld l₁ l₂ β₀ β₁ β₂ a b r δ C (z s) =
        (-l₁ * (z s).1 + l₁ * (β₀ - β₁ * (z s).1 + β₂ * (z s).2) * C,
         -l₂ * (z s).2 + l₂ * (β₀ - β₁ * (z s).1 + β₂ * (z s).2) ^ 2) := by
      unfold fld
      rw [clampI_of_mem _ _ _ hu1 hu2, clampI_of_mem _ _ _ hv1 hv2]
    constructor
    · have h := (hR₁ s hsT).mono hsub
      rw [heq] at h
      exact h
    · have h := (hR₂ s hsT).mono hsub
      rw [heq] at h
      exact h

end OMA.Sol503748

theorem OMA.solution : type_of% @OMA.S_mo_503748.main := by
  intro l₁ l₂ β₀ β₁ β₂ a b r hl₁ hl₂ hβ₀ hβ₁ hβ₂ hφ har
  have hβ₂ne : β₂ ≠ 0 := ne_of_gt hβ₂
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = -(β₀ - β₁ * a + β₂ * b) := ⟨_, rfl⟩
  have hp : 0 < p := by rw [hp_def]; linarith
  have hpne : p ≠ 0 := ne_of_gt hp
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = p / (2 * β₂) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ_def]; positivity
  have hδeq : 2 * (β₂ * δ) = p := by rw [hδ_def]; field_simp
  have hδ : 2 * (β₂ * δ) ≤ -(β₀ - β₁ * a + β₂ * b) := by rw [hδeq, hp_def]
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = -(β₀ - β₁ * a + β₂ * b) + β₁ * (r - a) + β₂ * δ :=
    ⟨_, rfl⟩
  have hM : -(β₀ - β₁ * a + β₂ * b) + β₁ * (r - a) + β₂ * δ ≤ M := hM_def.ge
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = l₂ * (|b| + δ) + l₂ * M ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB_def]
    have := mul_nonneg hl₂.le (add_nonneg (abs_nonneg b) hδ0.le)
    have := mul_nonneg hl₂.le (sq_nonneg M)
    linarith
  have hB1ne : B + 1 ≠ 0 := by linarith
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = δ / (B + 1) := ⟨_, rfl⟩
  have hT : 0 < T := by rw [hT_def]; exact div_pos hδ0 (by linarith)
  have hTB1 : (B + 1) * T = δ := by rw [hT_def]; field_simp
  have hTB : (l₂ * (|b| + δ) + l₂ * M ^ 2) * T ≤ δ := by
    rw [← hB_def]
    nlinarith
  have hlT : 0 < l₁ * T := mul_pos hl₁ hT
  have hlTne : l₁ * T ≠ 0 := ne_of_gt hlT
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℝ, Q = (r - a) / (l₁ * T) := ⟨_, rfl⟩
  have hQ : Q * (l₁ * T) = r - a := by rw [hQ_def]; field_simp
  have hQ0 : 0 < Q := by rw [hQ_def]; exact div_pos (by linarith) hlT
  obtain ⟨W, hW_def⟩ : ∃ W : ℝ, W = 2 * (|a| + |r| + Q) / p := ⟨_, rfl⟩
  have hW : p / 2 * W = |a| + |r| + Q := by rw [hW_def]; field_simp
  have hW0 : 0 ≤ W := by
    rw [hW_def]
    exact div_nonneg (by linarith [abs_nonneg a, abs_nonneg r]) hp.le
  refine ⟨-W - 1, by linarith, fun C hC => ?_⟩
  have hC0 : C ≤ 0 := by linarith
  apply OMA.Sol503748.reach l₁ l₂ β₀ β₁ β₂ a b r δ M T C hl₁ hl₂ hβ₁ hβ₂ har hδ0.le hδ hM hT
    hTB hC0
  have hφp : β₀ - β₁ * a + β₂ * b = -p := by rw [hp_def]; ring
  rw [hφp]
  have h1 : p / 2 * (W + 1) ≤ p / 2 * (-C) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hX : Q ≤ -p / 2 * C - (|a| + |r|) := by nlinarith
  have h2 : l₁ * Q * T ≤ l₁ * (-p / 2 * C - (|a| + |r|)) * T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hl₁.le) hT.le
  nlinarith
