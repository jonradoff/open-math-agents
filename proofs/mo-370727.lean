import OMAStatements.S_mo_370727

/-!
Disproof for MathOverflow 370727 (on cycloids and other roulettes).

For a wheel with support function `h` (with `h + h'' > 0`) rolling on a line, the roulette of the
rim point `x(ψ)` has height `Y = h θ - ⟪x(ψ), (cos θ, sin θ)⟫ ≥ 0` (positive strictly inside an
arch, by the Sturm identity) and `dX/dθ = Y`. So `X` is strictly increasing along an arch, the
region under the arch has area `∫ Y dX` (change of variables on vertical slices), and Steiner's
formula follows: the arch area is `∫₀^{2π} (h θ - ⟪x(ψ), (cos θ, sin θ)⟫)² dθ`. For the wheels
`h = 1 + ε cos (k θ)` (perimeter `2π`, `k ≥ 2`) the arclength average of the arch area is exactly
`3π + π ε² (5 - k²) / 2`, while the circle gives `3π`. So `k = 2` beats the circle and `k = 3`
loses to it: the circle is neither a maximum nor a minimum.
-/

namespace Sol370727

open Real OMA.S_mo_370727
open scoped ContDiff

/-! A0. The area of the region under a parametric arch -/

section ArchRegion

open MeasureTheory

/-- The region under a parametric arch `θ ↦ (X θ, Y θ)`, `θ ∈ [a, b]`, with `Y ≥ 0` and `X`
injective with derivative `X' ≥ 0`, has area `∫ X' Y` (that is, `∫ y dx`). -/
theorem volume_arch_region {X Y X' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hX : ∀ θ, HasDerivAt X (X' θ) θ) (hX'c : Continuous X') (hYc : Continuous Y)
    (hY : ∀ θ ∈ Set.Icc a b, 0 ≤ Y θ) (hX' : ∀ θ ∈ Set.Icc a b, 0 ≤ X' θ)
    (hinj : Set.InjOn X (Set.Icc a b)) :
    volume {p : ℝ × ℝ | ∃ θ ∈ Set.Icc a b, p.1 = X θ ∧ 0 ≤ p.2 ∧ p.2 ≤ Y θ}
      = ENNReal.ofReal (∫ θ in a..b, X' θ * Y θ) := by
  set I := Set.Icc a b with hI
  set R := {p : ℝ × ℝ | ∃ θ ∈ I, p.1 = X θ ∧ 0 ≤ p.2 ∧ p.2 ≤ Y θ} with hRdef
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun θ => (hX θ).continuousAt
  have hR : R = (fun q : ℝ × ℝ => (X q.1, q.2 * Y q.1)) '' (I ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨θ, hθ, hx, hy0, hy1⟩
      rcases eq_or_lt_of_le (hY θ hθ) with h0 | hpos
      · refine ⟨(θ, 0), ⟨hθ, le_rfl, zero_le_one⟩, ?_⟩
        have hy : y = 0 := by
          have : y ≤ 0 := by rw [h0]; exact hy1
          linarith
        simp only [Prod.mk.injEq]
        exact ⟨hx.symm, by rw [hy, zero_mul]⟩
      · refine ⟨(θ, y / Y θ), ⟨hθ, div_nonneg hy0 hpos.le, (div_le_one hpos).2 hy1⟩, ?_⟩
        simp only [Prod.mk.injEq]
        exact ⟨hx.symm, by field_simp⟩
    · rintro ⟨⟨θ, t⟩, ⟨hθ, ht0, ht1⟩, hq⟩
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨θ, hθ, rfl, mul_nonneg ht0 (hY θ hθ), by nlinarith [hY θ hθ]⟩
  have hRc : IsCompact R := by
    rw [hR]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hRm : MeasurableSet R := hRc.isClosed.measurableSet
  have hslice : ∀ θ ∈ I, Prod.mk (X θ) ⁻¹' R = Set.Icc 0 (Y θ) := by
    intro θ hθ
    ext y
    constructor
    · rintro ⟨θ', hθ', hx, hy0, hy1⟩
      have := hinj hθ hθ' hx
      subst this
      exact ⟨hy0, hy1⟩
    · rintro ⟨hy0, hy1⟩
      exact ⟨θ, hθ, rfl, hy0, hy1⟩
  have hslice0 : ∀ x ∉ X '' I, Prod.mk x ⁻¹' R = ∅ := by
    intro x hx
    ext y
    constructor
    · rintro ⟨θ, hθ, hxθ, -, -⟩
      exact absurd ⟨θ, hθ, hxθ.symm⟩ hx
    · intro hy
      simp at hy
  have hXI : MeasurableSet (X '' I) := (isCompact_Icc.image hXc).isClosed.measurableSet
  have hIm : MeasurableSet I := measurableSet_Icc
  rw [Measure.volume_eq_prod, Measure.prod_apply hRm, ← lintegral_add_compl _ hXI]
  rw [setLIntegral_eq_zero hXI.compl (fun x hx => by
    show volume (Prod.mk x ⁻¹' R) = 0
    rw [hslice0 x hx, measure_empty]), add_zero]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hIm (fun θ _ => (hX θ).hasDerivWithinAt) hinj]
  rw [setLIntegral_congr_fun hIm (g := fun θ => ENNReal.ofReal (X' θ * Y θ)) (fun θ hθ => by
    show ENNReal.ofReal |X' θ| * volume (Prod.mk (X θ) ⁻¹' R) = ENNReal.ofReal (X' θ * Y θ)
    rw [hslice θ hθ, Real.volume_Icc, sub_zero, abs_of_nonneg (hX' θ hθ),
      ← ENNReal.ofReal_mul (hX' θ hθ)])]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  · exact (hX'c.mul hYc).integrableOn_Icc
  · exact ae_restrict_of_forall_mem hIm (fun θ hθ => mul_nonneg (hX' θ hθ) (hY θ hθ))

end ArchRegion

/-! A. Rolling a wheel given by its support function: Steiner's formula -/

section Kinematics

variable {h h' h'' : ℝ → ℝ}

theorem deriv_eq_of_hasDerivAt (hd : ∀ θ, HasDerivAt h (h' θ) θ) : deriv h = h' :=
  funext fun θ => (hd θ).deriv

theorem continuous_of_hasDerivAt' (hd : ∀ θ, HasDerivAt h (h' θ) θ) : Continuous h :=
  continuous_iff_continuousAt.2 fun θ => (hd θ).continuousAt

theorem rimX_eq (hd : ∀ θ, HasDerivAt h (h' θ) θ) :
    rimX h = fun θ => h θ * cos θ - h' θ * sin θ := by
  funext θ
  simp only [rimX, deriv_eq_of_hasDerivAt hd]

theorem rimY_eq (hd : ∀ θ, HasDerivAt h (h' θ) θ) :
    rimY h = fun θ => h θ * sin θ + h' θ * cos θ := by
  funext θ
  simp only [rimY, deriv_eq_of_hasDerivAt hd]

theorem hasDerivAt_rimX (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (θ : ℝ) : HasDerivAt (rimX h) (-(h θ + h'' θ) * sin θ) θ := by
  rw [rimX_eq hd]
  refine (((hd θ).mul (hasDerivAt_cos θ)).sub ((hd2 θ).mul (hasDerivAt_sin θ))).congr_deriv ?_
  ring

theorem hasDerivAt_rimY (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (θ : ℝ) : HasDerivAt (rimY h) ((h θ + h'' θ) * cos θ) θ := by
  rw [rimY_eq hd]
  refine (((hd θ).mul (hasDerivAt_sin θ)).add ((hd2 θ).mul (hasDerivAt_cos θ))).congr_deriv ?_
  ring

theorem speed_eq (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hρ : ∀ θ, 0 < h θ + h'' θ) (θ : ℝ) : speed h θ = h θ + h'' θ := by
  unfold speed
  rw [(hasDerivAt_rimX hd hd2 θ).deriv, (hasDerivAt_rimY hd hd2 θ).deriv]
  have e : (-(h θ + h'' θ) * sin θ) ^ 2 + ((h θ + h'' θ) * cos θ) ^ 2 = (h θ + h'' θ) ^ 2 := by
    linear_combination (h θ + h'' θ) ^ 2 * sin_sq_add_cos_sq θ
  rw [e, Real.sqrt_sq (hρ θ).le]

theorem tanX_eq (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hρ : ∀ θ, 0 < h θ + h'' θ) (θ : ℝ) : tanX h θ = -sin θ := by
  unfold tanX
  rw [(hasDerivAt_rimX hd hd2 θ).deriv, speed_eq hd hd2 hρ θ]
  have := (hρ θ).ne'
  field_simp

theorem tanY_eq (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hρ : ∀ θ, 0 < h θ + h'' θ) (θ : ℝ) : tanY h θ = cos θ := by
  unfold tanY
  rw [(hasDerivAt_rimY hd hd2 θ).deriv, speed_eq hd hd2 hρ θ]
  have := (hρ θ).ne'
  field_simp

theorem hasDerivAt_arcLength (hd : ∀ θ, HasDerivAt h (h' θ) θ)
    (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ) (hρ : ∀ θ, 0 < h θ + h'' θ) (hc : Continuous h'')
    (θ : ℝ) : HasDerivAt (arcLength h) (h θ + h'' θ) θ := by
  have hs : speed h = fun t => h t + h'' t := funext (speed_eq hd hd2 hρ)
  have hcont : Continuous (fun t => h t + h'' t) := (continuous_of_hasDerivAt' hd).add hc
  have := (hcont.integral_hasStrictDerivAt 0 θ).hasDerivAt
  show HasDerivAt (fun θ => ∫ t in (0)..θ, speed h t) (h θ + h'' θ) θ
  rw [hs]
  exact this

theorem rouletteY_eq (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hρ : ∀ θ, 0 < h θ + h'' θ) (ψ θ : ℝ) :
    rouletteY h ψ θ = h θ - (rimX h ψ * cos θ + rimY h ψ * sin θ) := by
  have e1 : rimX h θ = h θ * cos θ - h' θ * sin θ := by
    simp only [rimX, deriv_eq_of_hasDerivAt hd]
  have e2 : rimY h θ = h θ * sin θ + h' θ * cos θ := by
    simp only [rimY, deriv_eq_of_hasDerivAt hd]
  unfold rouletteY
  rw [tanX_eq hd hd2 hρ, tanY_eq hd hd2 hρ, e1, e2]
  linear_combination h θ * sin_sq_add_cos_sq θ

theorem hasDerivAt_rouletteX (hd : ∀ θ, HasDerivAt h (h' θ) θ)
    (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ) (hρ : ∀ θ, 0 < h θ + h'' θ) (hc : Continuous h'')
    (ψ θ : ℝ) : HasDerivAt (rouletteX h ψ) (rouletteY h ψ θ) θ := by
  have hfun : rouletteX h ψ = fun t => arcLength h t + (rimX h ψ - rimX h t) * (-sin t)
      + (rimY h ψ - rimY h t) * cos t := by
    funext t
    simp only [rouletteX, tanX_eq hd hd2 hρ, tanY_eq hd hd2 hρ]
  rw [hfun, rouletteY_eq hd hd2 hρ]
  have h1 := hasDerivAt_arcLength hd hd2 hρ hc θ
  have h2 := ((hasDerivAt_const θ (rimX h ψ)).sub (hasDerivAt_rimX hd hd2 θ)).mul
    (hasDerivAt_sin θ).neg
  have h3 := ((hasDerivAt_const θ (rimY h ψ)).sub (hasDerivAt_rimY hd hd2 θ)).mul
    (hasDerivAt_cos θ)
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.neg_apply]
  have e1 : rimX h θ = h θ * cos θ - h' θ * sin θ := by
    simp only [rimX, deriv_eq_of_hasDerivAt hd]
  have e2 : rimY h θ = h θ * sin θ + h' θ * cos θ := by
    simp only [rimY, deriv_eq_of_hasDerivAt hd]
  rw [e1, e2]
  linear_combination (-h'' θ) * sin_sq_add_cos_sq θ

/-- The Sturm identity, in terms of explicit derivatives. -/
theorem sturm_identity' (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hc : Continuous h'') (θ₀ θ : ℝ) :
    ∫ t in θ₀..θ, (h t + h'' t) * sin (θ - t)
      = h θ - (h θ₀ * cos (θ - θ₀) + h' θ₀ * sin (θ - θ₀)) := by
  have hF : ∀ t, HasDerivAt (fun s => h' s * sin (θ - s) + h s * cos (θ - s))
      ((h t + h'' t) * sin (θ - t)) t := by
    intro t
    have hs : HasDerivAt (fun s => sin (θ - s)) (-cos (θ - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub θ).sin
    have hcs : HasDerivAt (fun s => cos (θ - s)) (sin (θ - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub θ).cos
    exact (((hd2 t).mul hs).add ((hd t).mul hcs)).congr_deriv (by ring)
  have hcont : Continuous (fun t => (h t + h'' t) * sin (θ - t)) := by
    have := continuous_of_hasDerivAt' hd
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (hcont.intervalIntegrable _ _)]
  simp only [sub_self, sin_zero, cos_zero, mul_zero, mul_one, zero_add]
  ring

/-- Strict support inequality: the tangent line at the boundary point `θ₀` stays strictly
outside the wheel in the directions `θ` with `0 < |θ - θ₀| ≤ π`. -/
theorem support_lt' (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hρ : ∀ θ, 0 < h θ + h'' θ) (hc : Continuous h'') {θ₀ θ : ℝ} (hθ : |θ - θ₀| ≤ π)
    (hne : θ ≠ θ₀) : h θ₀ * cos (θ - θ₀) + h' θ₀ * sin (θ - θ₀) < h θ := by
  have key := sturm_identity' hd hd2 hc θ₀ θ
  have hb := abs_le.mp hθ
  have hk : Continuous (fun t => (h t + h'' t) * sin (θ - t)) := by
    have := continuous_of_hasDerivAt' hd
    fun_prop
  suffices 0 < ∫ t in θ₀..θ, (h t + h'' t) * sin (θ - t) by linarith
  rcases lt_or_gt_of_ne hne with h1 | h1
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hk.neg.intervalIntegrable _ _) (fun t ht => ?_) h1
    have hs : sin (θ - t) = -sin (t - θ) := by rw [← sin_neg, neg_sub]
    rw [hs, mul_neg, neg_neg]
    exact mul_pos (hρ t) (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hk.intervalIntegrable _ _) (fun t ht => ?_) h1
    exact mul_pos (hρ t) (sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1]))

theorem periodic_deriv' (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hper : Function.Periodic h (2 * π)) :
    Function.Periodic h' (2 * π) := by
  intro θ
  have h1 := (hd (θ + 2 * π)).comp θ ((hasDerivAt_id' θ).add_const (2 * π))
  have e : (h ∘ fun x => x + 2 * π) = h := funext hper
  rw [e] at h1
  have := h1.unique (hd θ)
  linarith

theorem rouletteY_eq' (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hρ : ∀ θ, 0 < h θ + h'' θ) (ψ θ : ℝ) :
    rouletteY h ψ θ = h θ - (h ψ * cos (θ - ψ) + h' ψ * sin (θ - ψ)) := by
  rw [rouletteY_eq hd hd2 hρ]
  simp only [rimX, rimY, deriv_eq_of_hasDerivAt hd, cos_sub, sin_sub]
  ring

theorem rouletteY_pos (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hρ : ∀ θ, 0 < h θ + h'' θ) (hc : Continuous h'') (hper : Function.Periodic h (2 * π))
    {ψ θ : ℝ} (hθ : θ ∈ Set.Ioo ψ (ψ + 2 * π)) : 0 < rouletteY h ψ θ := by
  have hpi := pi_pos
  rw [rouletteY_eq' hd hd2 hρ]
  rcases le_total (θ - ψ) π with h1 | h1
  · have := support_lt' hd hd2 hρ hc (θ₀ := ψ) (θ := θ)
      (abs_le.2 ⟨by linarith [hθ.1], h1⟩) (ne_of_gt hθ.1)
    linarith
  · have := support_lt' hd hd2 hρ hc (θ₀ := ψ + 2 * π) (θ := θ)
      (abs_le.2 ⟨by linarith, by linarith [hθ.2]⟩) (ne_of_lt hθ.2)
    rw [hper ψ, periodic_deriv' hd hper ψ,
      show θ - (ψ + 2 * π) = (θ - ψ) - 2 * π by ring, cos_sub_two_pi, sin_sub_two_pi] at this
    linarith

theorem rouletteY_nonneg (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hρ : ∀ θ, 0 < h θ + h'' θ) (hc : Continuous h'') (hper : Function.Periodic h (2 * π))
    {ψ θ : ℝ} (hθ : θ ∈ Set.Icc ψ (ψ + 2 * π)) : 0 ≤ rouletteY h ψ θ := by
  rcases eq_or_lt_of_le hθ.1 with h1 | h1
  · rw [← h1, rouletteY_eq' hd hd2 hρ]
    simp
  · rcases eq_or_lt_of_le hθ.2 with h2 | h2
    · rw [h2, rouletteY_eq' hd hd2 hρ]
      simp [hper ψ]
    · exact (rouletteY_pos hd hd2 hρ hc hper ⟨h1, h2⟩).le

/-- Steiner's formula for the area under one arch of a roulette. -/
theorem archArea_eq (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hρ : ∀ θ, 0 < h θ + h'' θ) (hc : Continuous h'') (hper : Function.Periodic h (2 * π))
    (ψ : ℝ) :
    archArea h ψ = ∫ θ in (0)..2 * π, (h θ - (rimX h ψ * cos θ + rimY h ψ * sin θ)) ^ 2 := by
  have hpi := pi_pos
  have hXd := hasDerivAt_rouletteX hd hd2 hρ hc ψ
  have hXc : Continuous (rouletteX h ψ) :=
    continuous_iff_continuousAt.2 fun θ => (hXd θ).continuousAt
  have hYfun : rouletteY h ψ = fun θ => h θ - (rimX h ψ * cos θ + rimY h ψ * sin θ) :=
    funext (rouletteY_eq hd hd2 hρ ψ)
  have hYc : Continuous (rouletteY h ψ) := by
    rw [hYfun]
    have := continuous_of_hasDerivAt' hd
    fun_prop
  have hY : ∀ θ ∈ Set.Icc ψ (ψ + 2 * π), 0 ≤ rouletteY h ψ θ :=
    fun θ hθ => rouletteY_nonneg hd hd2 hρ hc hper hθ
  have hmono : StrictMonoOn (rouletteX h ψ) (Set.Icc ψ (ψ + 2 * π)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hXc.continuousOn (fun θ hθ => ?_)
    rw [interior_Icc] at hθ
    rw [(hXd θ).deriv]
    exact rouletteY_pos hd hd2 hρ hc hper hθ
  have hvol := volume_arch_region (by linarith : ψ ≤ ψ + 2 * π) hXd hYc hYc hY hY hmono.injOn
  have e : ∀ θ, rouletteY h ψ θ * rouletteY h ψ θ
      = (h θ - (rimX h ψ * cos θ + rimY h ψ * sin θ)) ^ 2 := by
    intro θ
    rw [rouletteY_eq hd hd2 hρ]
    ring
  have hp : Function.Periodic
      (fun θ => (h θ - (rimX h ψ * cos θ + rimY h ψ * sin θ)) ^ 2) (2 * π) := by
    intro θ
    simp only [hper θ, cos_add_two_pi, sin_add_two_pi]
  unfold archArea archRegion
  rw [hvol, ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (by linarith)
    (fun θ _ => mul_self_nonneg _))]
  simp only [e]
  have := hp.intervalIntegral_add_eq ψ 0
  simpa using this

theorem rim_sq (hd : ∀ θ, HasDerivAt h (h' θ) θ) (ψ : ℝ) :
    rimX h ψ ^ 2 + rimY h ψ ^ 2 = h ψ ^ 2 + h' ψ ^ 2 := by
  simp only [rimX, rimY, deriv_eq_of_hasDerivAt hd]
  linear_combination (h ψ ^ 2 + h' ψ ^ 2) * sin_sq_add_cos_sq ψ

theorem perimeter_eq (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hρ : ∀ θ, 0 < h θ + h'' θ) : perimeter h = ∫ θ in (0)..2 * π, (h θ + h'' θ) := by
  unfold perimeter arcLength
  simp only [speed_eq hd hd2 hρ]

theorem avgArchArea_eq (hd : ∀ θ, HasDerivAt h (h' θ) θ)
    (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ) (hρ : ∀ θ, 0 < h θ + h'' θ) (hc : Continuous h'')
    (hper : Function.Periodic h (2 * π)) :
    avgArchArea h = (∫ ψ in (0)..2 * π, (∫ θ in (0)..2 * π,
        (h θ - (rimX h ψ * cos θ + rimY h ψ * sin θ)) ^ 2) * (h ψ + h'' ψ))
      / ∫ θ in (0)..2 * π, (h θ + h'' θ) := by
  unfold avgArchArea
  rw [perimeter_eq hd hd2 hρ]
  simp only [archArea_eq hd hd2 hρ hc hper, speed_eq hd hd2 hρ]

end Kinematics

/-! B. Integrals of trigonometric polynomials over a period -/

/-- Integral over a full period of a trigonometric polynomial of degree at most three in
`(cos (k t), sin (k t))`: only the constant term and the `cos²`, `sin²` terms survive. -/
theorem integral_trig_cubic_nat (k : ℕ) (hk : 1 ≤ k) (A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : ℝ) :
    ∫ t in (0)..(2 * π), (A₀ + A₁ * cos (k * t) ^ 2 + A₂ * (cos (k * t) * sin (k * t))
      + A₃ * sin (k * t) ^ 2 + B₀ * cos (k * t) ^ 3 + B₁ * (cos (k * t) ^ 2 * sin (k * t))
      + B₂ * (cos (k * t) * sin (k * t) ^ 2) + B₃ * sin (k * t) ^ 3)
      = 2 * π * A₀ + π * (A₁ + A₃) := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hF : ∀ t, HasDerivAt (fun t => A₀ * t + A₁ * ((t + sin t * cos t) / 2)
      + A₂ * (sin t ^ 2 / 2) + A₃ * ((t - sin t * cos t) / 2) + B₀ * (sin t - sin t ^ 3 / 3)
      + B₁ * (-(cos t ^ 3) / 3) + B₂ * (sin t ^ 3 / 3) + B₃ * (cos t ^ 3 / 3 - cos t))
      (A₀ + A₁ * cos t ^ 2 + A₂ * (cos t * sin t) + A₃ * sin t ^ 2
        + B₀ * cos t ^ 3 + B₁ * (cos t ^ 2 * sin t) + B₂ * (cos t * sin t ^ 2)
        + B₃ * sin t ^ 3) t := by
    intro t
    have hs := hasDerivAt_sin t
    have hc := hasDerivAt_cos t
    have hx := hasDerivAt_id' t
    have hsc := hs.mul hc
    have hs2 := hs.pow 2
    have hs3 := hs.pow 3
    have hc3 := hc.pow 3
    have := (((((((hx.const_mul A₀).add (((hx.add hsc).div_const 2).const_mul A₁)).add
      ((hs2.div_const 2).const_mul A₂)).add (((hx.sub hsc).div_const 2).const_mul A₃)).add
      ((hs.sub (hs3.div_const 3)).const_mul B₀)).add ((hc3.neg.div_const 3).const_mul B₁)).add
      ((hs3.div_const 3).const_mul B₂)).add (((hc3.div_const 3).sub hc).const_mul B₃)
    refine this.congr_deriv ?_
    have h1 := sin_sq_add_cos_sq t
    norm_num
    linear_combination (-(A₁ / 2 + A₃ / 2 + B₀ * cos t + B₃ * sin t)) * h1
  have hG : ∀ t, HasDerivAt (fun t => (A₀ * (k * t) + A₁ * ((k * t + sin (k * t) * cos (k * t)) / 2)
      + A₂ * (sin (k * t) ^ 2 / 2) + A₃ * ((k * t - sin (k * t) * cos (k * t)) / 2)
      + B₀ * (sin (k * t) - sin (k * t) ^ 3 / 3) + B₁ * (-(cos (k * t) ^ 3) / 3)
      + B₂ * (sin (k * t) ^ 3 / 3) + B₃ * (cos (k * t) ^ 3 / 3 - cos (k * t))) / k)
      (A₀ + A₁ * cos (k * t) ^ 2 + A₂ * (cos (k * t) * sin (k * t))
      + A₃ * sin (k * t) ^ 2 + B₀ * cos (k * t) ^ 3 + B₁ * (cos (k * t) ^ 2 * sin (k * t))
      + B₂ * (cos (k * t) * sin (k * t) ^ 2) + B₃ * sin (k * t) ^ 3) t := by
    intro t
    have := ((hF (k * t)).comp t ((hasDerivAt_id' t).const_mul (k : ℝ))).div_const (k : ℝ)
    refine this.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hs : sin (k * (2 * π)) = 0 := by
    rw [show (k : ℝ) * (2 * π) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring]
    exact sin_nat_mul_pi _
  have hc : cos (k * (2 * π)) = 1 := cos_nat_mul_two_pi k
  simp only [mul_zero, hs, hc, sin_zero, cos_zero]
  field_simp
  ring

theorem integral_cos_mul_cos_nat (k : ℕ) (hk : 2 ≤ k) :
    ∫ t in (0)..(2 * π), cos t * cos (k * t) = 0 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
  have hF : ∀ t : ℝ, HasDerivAt
      (fun t => ((k : ℝ) * sin (k * t) * cos t - cos (k * t) * sin t) / ((k : ℝ) ^ 2 - 1))
      (cos t * cos (k * t)) t := by
    intro t
    have hkt := (hasDerivAt_id' t).const_mul (k : ℝ)
    refine ((((hkt.sin.const_mul (k : ℝ)).mul (hasDerivAt_cos t)).sub
      (hkt.cos.mul (hasDerivAt_sin t))).div_const ((k : ℝ) ^ 2 - 1)).congr_deriv ?_
    rw [div_eq_iff hpos.ne']
    ring
  have h2 : sin ((k : ℝ) * (2 * π)) = 0 := by
    rw [show (k : ℝ) * (2 * π) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring]
    exact sin_nat_mul_pi _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, sin_zero, cos_zero, sin_two_pi, cos_two_pi, h2]
  ring

theorem integral_sin_mul_cos_nat (k : ℕ) (hk : 2 ≤ k) :
    ∫ t in (0)..(2 * π), sin t * cos (k * t) = 0 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
  have hG : ∀ t : ℝ, HasDerivAt
      (fun t => ((k : ℝ) * sin (k * t) * sin t + cos (k * t) * cos t) / ((k : ℝ) ^ 2 - 1))
      (sin t * cos (k * t)) t := by
    intro t
    have hkt := (hasDerivAt_id' t).const_mul (k : ℝ)
    refine ((((hkt.sin.const_mul (k : ℝ)).mul (hasDerivAt_sin t)).add
      (hkt.cos.mul (hasDerivAt_cos t))).div_const ((k : ℝ) ^ 2 - 1)).congr_deriv ?_
    rw [div_eq_iff hpos.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, sin_zero, cos_zero, sin_two_pi, cos_two_pi, cos_nat_mul_two_pi]
  ring

/-! C. The test wheels `h = 1 + ε cos (k θ)` -/

noncomputable def hk (ε : ℝ) (k : ℕ) (θ : ℝ) : ℝ := 1 + ε * cos (k * θ)

theorem hasDerivAt_hk (ε : ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (hk ε k) (-(ε * k) * sin (k * θ)) θ := by
  unfold hk
  refine ((((hasDerivAt_id' θ).const_mul (k : ℝ)).cos.const_mul ε).const_add 1).congr_deriv ?_
  ring

theorem hasDerivAt_hk' (ε : ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun t => -(ε * k) * sin (k * t)) (-(ε * k ^ 2) * cos (k * θ)) θ := by
  refine ((((hasDerivAt_id' θ).const_mul (k : ℝ)).sin).const_mul (-(ε * k))).congr_deriv ?_
  ring

theorem rho_pos {ε : ℝ} {k : ℕ} (hε : 0 ≤ ε) (hk1 : 1 ≤ k) (hsmall : ε * ((k : ℝ) ^ 2 - 1) < 1)
    (θ : ℝ) : 0 < hk ε k θ + -(ε * k ^ 2) * cos (k * θ) := by
  unfold hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h1 : 0 ≤ (k : ℝ) ^ 2 - 1 := by nlinarith
  have hc := cos_le_one (k * θ)
  nlinarith [mul_nonneg (mul_nonneg hε h1) (by linarith : 0 ≤ 1 - cos (k * θ))]

theorem isWheel_hk {ε : ℝ} {k : ℕ} (hε : 0 ≤ ε) (hk1 : 1 ≤ k)
    (hsmall : ε * ((k : ℝ) ^ 2 - 1) < 1) : IsWheel (hk ε k) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hk
    fun_prop
  · intro θ
    unfold hk
    rw [show (k : ℝ) * (θ + 2 * π) = k * θ + k * (2 * π) by ring, cos_add_nat_mul_two_pi]
  · intro θ
    rw [deriv_eq_of_hasDerivAt (hasDerivAt_hk ε k), deriv_eq_of_hasDerivAt (hasDerivAt_hk' ε k)]
    exact rho_pos hε hk1 hsmall θ

theorem perimeter_hk {ε : ℝ} {k : ℕ} (hε : 0 ≤ ε) (hk1 : 1 ≤ k)
    (hsmall : ε * ((k : ℝ) ^ 2 - 1) < 1) : perimeter (hk ε k) = 2 * π := by
  rw [perimeter_eq (hasDerivAt_hk ε k) (hasDerivAt_hk' ε k) (rho_pos hε hk1 hsmall)]
  have e : ∀ θ, hk ε k θ + -(ε * k ^ 2) * cos (k * θ)
      = (1 + 0 * cos (k * θ) ^ 2 + 0 * (cos (k * θ) * sin (k * θ)) + 0 * sin (k * θ) ^ 2
        + (ε - ε * k ^ 2) * cos (k * θ) ^ 3 + 0 * (cos (k * θ) ^ 2 * sin (k * θ))
        + (ε - ε * k ^ 2) * (cos (k * θ) * sin (k * θ) ^ 2) + 0 * sin (k * θ) ^ 3) := by
    intro θ
    unfold hk
    linear_combination (-(ε - ε * k ^ 2) * cos (k * θ)) * sin_sq_add_cos_sq (k * θ)
  simp only [e]
  rw [integral_trig_cubic_nat k hk1]
  ring

theorem parseval_hk (ε A B : ℝ) {k : ℕ} (hk2 : 2 ≤ k) :
    ∫ θ in (0)..2 * π, (hk ε k θ - (A * cos θ + B * sin θ)) ^ 2
      = 2 * π + π * (ε ^ 2 + A ^ 2 + B ^ 2) := by
  have hk1 : 1 ≤ k := by omega
  have e : ∀ θ : ℝ, (hk ε k θ - (A * cos θ + B * sin θ)) ^ 2
      = (1 + A ^ 2 * cos θ ^ 2 + 2 * A * B * (cos θ * sin θ) + B ^ 2 * sin θ ^ 2
          + -2 * A * cos θ ^ 3 + -2 * B * (cos θ ^ 2 * sin θ) + -2 * A * (cos θ * sin θ ^ 2)
          + -2 * B * sin θ ^ 3)
        + (0 + ε ^ 2 * cos (k * θ) ^ 2 + 0 * (cos (k * θ) * sin (k * θ)) + 0 * sin (k * θ) ^ 2
          + 2 * ε * cos (k * θ) ^ 3 + 0 * (cos (k * θ) ^ 2 * sin (k * θ))
          + 2 * ε * (cos (k * θ) * sin (k * θ) ^ 2) + 0 * sin (k * θ) ^ 3)
        - 2 * ε * A * (cos θ * cos (k * θ)) - 2 * ε * B * (sin θ * cos (k * θ)) := by
    intro θ
    unfold hk
    linear_combination (2 * A * cos θ + 2 * B * sin θ) * sin_sq_add_cos_sq θ
      + (-2 * ε * cos (k * θ)) * sin_sq_add_cos_sq (k * θ)
  have i1 : ∫ θ in (0)..2 * π, (1 + A ^ 2 * cos θ ^ 2 + 2 * A * B * (cos θ * sin θ)
      + B ^ 2 * sin θ ^ 2 + -2 * A * cos θ ^ 3 + -2 * B * (cos θ ^ 2 * sin θ)
      + -2 * A * (cos θ * sin θ ^ 2) + -2 * B * sin θ ^ 3) = 2 * π + π * (A ^ 2 + B ^ 2) := by
    have := integral_trig_cubic_nat 1 le_rfl 1 (A ^ 2) (2 * A * B) (B ^ 2) (-2 * A) (-2 * B)
      (-2 * A) (-2 * B)
    simp only [Nat.cast_one, one_mul] at this
    rw [this]
    ring
  have i2 : ∫ θ in (0)..2 * π, (0 + ε ^ 2 * cos (k * θ) ^ 2 + 0 * (cos (k * θ) * sin (k * θ))
      + 0 * sin (k * θ) ^ 2 + 2 * ε * cos (k * θ) ^ 3 + 0 * (cos (k * θ) ^ 2 * sin (k * θ))
      + 2 * ε * (cos (k * θ) * sin (k * θ) ^ 2) + 0 * sin (k * θ) ^ 3) = π * ε ^ 2 := by
    rw [integral_trig_cubic_nat k hk1]
    ring
  simp only [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, i1, i2,
    integral_cos_mul_cos_nat k hk2, integral_sin_mul_cos_nat k hk2]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem avg_integral_hk (ε : ℝ) {k : ℕ} (hk1 : 1 ≤ k) :
    ∫ ψ in (0)..2 * π, (2 * π + π * (ε ^ 2 + (hk ε k ψ ^ 2 + (-(ε * k) * sin (k * ψ)) ^ 2)))
      * (hk ε k ψ + -(ε * k ^ 2) * cos (k * ψ)) = 6 * π ^ 2 + π ^ 2 * ε ^ 2 * (5 - k ^ 2) := by
  have e : ∀ ψ : ℝ, (2 * π + π * (ε ^ 2 + (hk ε k ψ ^ 2 + (-(ε * k) * sin (k * ψ)) ^ 2)))
      * (hk ε k ψ + -(ε * k ^ 2) * cos (k * ψ))
      = ((3 * π + π * ε ^ 2)
        + (π * ε ^ 2 + 2 * π * ε ^ 2 * (1 - (k : ℝ) ^ 2)) * cos (k * ψ) ^ 2
        + 0 * (cos (k * ψ) * sin (k * ψ)) + (π * ε ^ 2 * (k : ℝ) ^ 2) * sin (k * ψ) ^ 2
        + ((2 * π * ε + (3 * π + π * ε ^ 2) * (ε * (1 - (k : ℝ) ^ 2)))
          + π * ε ^ 2 * (ε * (1 - (k : ℝ) ^ 2))) * cos (k * ψ) ^ 3
        + 0 * (cos (k * ψ) ^ 2 * sin (k * ψ))
        + ((2 * π * ε + (3 * π + π * ε ^ 2) * (ε * (1 - (k : ℝ) ^ 2)))
          + π * ε ^ 2 * (k : ℝ) ^ 2 * (ε * (1 - (k : ℝ) ^ 2))) * (cos (k * ψ) * sin (k * ψ) ^ 2)
        + 0 * sin (k * ψ) ^ 3) := by
    intro ψ
    unfold hk
    linear_combination (-(2 * π * ε + (3 * π + π * ε ^ 2) * (ε * (1 - (k : ℝ) ^ 2)))
      * cos (k * ψ)) * sin_sq_add_cos_sq (k * ψ)
  simp only [e]
  rw [integral_trig_cubic_nat k hk1]
  ring

theorem avg_hk {ε : ℝ} {k : ℕ} (hε : 0 ≤ ε) (hk2 : 2 ≤ k) (hsmall : ε * ((k : ℝ) ^ 2 - 1) < 1) :
    avgArchArea (hk ε k) = 3 * π + π * ε ^ 2 * (5 - k ^ 2) / 2 := by
  have hk1 : 1 ≤ k := by omega
  have hd := hasDerivAt_hk ε k
  have hd2 := hasDerivAt_hk' ε k
  have hρ := rho_pos hε hk1 hsmall
  have hc : Continuous (fun θ : ℝ => -(ε * k ^ 2) * cos (k * θ)) := by fun_prop
  have hper := (isWheel_hk hε hk1 hsmall).2.1
  rw [avgArchArea_eq hd hd2 hρ hc hper]
  have hin : ∀ ψ, (∫ θ in (0)..2 * π,
      (hk ε k θ - (rimX (hk ε k) ψ * cos θ + rimY (hk ε k) ψ * sin θ)) ^ 2)
      = 2 * π + π * (ε ^ 2 + (hk ε k ψ ^ 2 + (-(ε * k) * sin (k * ψ)) ^ 2)) := by
    intro ψ
    rw [parseval_hk ε _ _ hk2]
    have := rim_sq hd ψ
    linear_combination π * this
  simp only [hin]
  rw [avg_integral_hk ε hk1]
  have hden : ∫ θ in (0)..2 * π, (hk ε k θ + -(ε * k ^ 2) * cos (k * θ)) = 2 * π := by
    rw [← perimeter_eq hd hd2 hρ]
    exact perimeter_hk hε hk1 hsmall
  rw [hden]
  have := pi_pos
  rw [div_eq_iff (by positivity)]
  ring

theorem circle_eq : (fun _ : ℝ => 2 * π / (2 * π)) = hk 0 2 := by
  funext θ
  have := pi_pos
  simp [hk]

/-! D. The circle is not extremal -/

theorem disproof_main : ¬ (∀ L : ℝ, 0 < L →
      (∀ h : ℝ → ℝ, IsWheel h → perimeter h = L →
          avgArchArea h ≤ avgArchArea (fun _ => L / (2 * π))) ∨
        (∀ h : ℝ → ℝ, IsWheel h → perimeter h = L →
          avgArchArea (fun _ => L / (2 * π)) ≤ avgArchArea h)) := by
  intro H
  have hpi := pi_pos
  have hc0 : avgArchArea (fun _ : ℝ => 2 * π / (2 * π)) = 3 * π := by
    rw [circle_eq, avg_hk le_rfl (by norm_num) (by norm_num)]
    ring
  rcases H (2 * π) (by positivity) with H1 | H2
  · have h2 := H1 (hk (1 / 10) 2) (isWheel_hk (by norm_num) (by norm_num) (by norm_num))
      (perimeter_hk (by norm_num) (by norm_num) (by norm_num))
    rw [hc0, avg_hk (by norm_num) le_rfl (by norm_num)] at h2
    push_cast at h2
    nlinarith
  · have h3 := H2 (hk (1 / 10) 3) (isWheel_hk (by norm_num) (by norm_num) (by norm_num))
      (perimeter_hk (by norm_num) (by norm_num) (by norm_num))
    rw [hc0, avg_hk (by norm_num) (by norm_num) (by norm_num)] at h3
    push_cast at h3
    nlinarith

end Sol370727

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370727.main) := Sol370727.disproof_main
