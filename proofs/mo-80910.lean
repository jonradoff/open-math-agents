import OMAStatements.S_mo_80910

/-!
Disproof of the literal statement (no convexity of `D` is assumed).

Counterexample: `D` is the plane minus the vertical slit `{re = 0, im ≤ 2}`, written as the union of
three open half-planes `{re < 0} ∪ {2 < im} ∪ {0 < re}`; `A = ∅`, `x = -1`, `y = 1`, `ε = 1`.
Any path from `-1` to `1` in `D` crosses the imaginary axis (intermediate value theorem) at a point
`p t₀` with `2 < im (p t₀)`, so both legs `p 0 → p t₀` and `p t₀ → p 1` have length `> 2`, and the
variation exceeds `4 > dist (-1) 1 + 1 = 3`.
-/

open Set MeasureTheory

namespace OMA.MO80910

/-- The slit domain: the plane minus the segment `{re = 0, im ≤ 2}`. -/
def slitD : Set ℂ := {z : ℂ | z.re < 0} ∪ {z : ℂ | 2 < z.im} ∪ {z : ℂ | 0 < z.re}

lemma slitD_isOpen : IsOpen slitD :=
  ((isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_im)).union
    (isOpen_lt continuous_const Complex.continuous_re)

lemma slitD_nonempty : slitD.Nonempty :=
  ⟨-1, Or.inl (Or.inl (by show (-1 : ℂ).re < 0; simp))⟩

lemma slitD_preconnected : IsPreconnected slitD := by
  have h1 : IsPreconnected {z : ℂ | z.re < 0} := (convex_halfSpace_re_lt 0).isPreconnected
  have h2 : IsPreconnected {z : ℂ | 2 < z.im} := (convex_halfSpace_im_gt 2).isPreconnected
  have h3 : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h12 : IsPreconnected ({z : ℂ | z.re < 0} ∪ {z : ℂ | 2 < z.im}) :=
    IsPreconnected.union (⟨-1, 3⟩ : ℂ) (by show (-1 : ℝ) < 0; norm_num)
      (by show (2 : ℝ) < 3; norm_num) h1 h2
  exact IsPreconnected.union (⟨1, 3⟩ : ℂ) (Or.inr (by show (2 : ℝ) < 3; norm_num))
    (by show (0 : ℝ) < 1; norm_num) h12 h3

lemma slitD_domain : OMA.S_mo_80910.Domain slitD :=
  ⟨slitD_isOpen, ⟨slitD_nonempty, slitD_preconnected⟩, slitD_nonempty⟩

lemma empty_nullProj : OMA.S_mo_80910.NullProjections (∅ : Set ℂ) := by
  constructor <;> simp

/-- A point of the slit domain on the imaginary axis lies above the slit. -/
lemma im_gt_of_re_zero {z : ℂ} (hz : z ∈ slitD) (hre : z.re = 0) : 2 < z.im := by
  rcases hz with (h | h) | h
  · exact absurd hre (ne_of_lt h)
  · exact h
  · exact absurd hre (ne_of_gt h)

end OMA.MO80910

open OMA.MO80910 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80910.main) := by
  intro h
  have hx : (-1 : ℂ) ∈ slitD \ ∅ := ⟨Or.inl (Or.inl (by show (-1 : ℂ).re < 0; simp)), notMem_empty _⟩
  have hy : (1 : ℂ) ∈ slitD \ ∅ := ⟨Or.inr (by show (0 : ℝ) < (1 : ℂ).re; simp), notMem_empty _⟩
  obtain ⟨p, hcont, hp0, hp1, hmem, hvar⟩ :=
    h slitD ∅ slitD_domain (empty_subset _) empty_nullProj (-1) 1 hx hy 1 one_pos
  -- the path crosses the imaginary axis
  have hre : ContinuousOn (fun t => (p t).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn hcont
  have hzero : (0 : ℝ) ∈ Icc ((fun t => (p t).re) 0) ((fun t => (p t).re) 1) := by
    show (0 : ℝ) ∈ Icc (p 0).re (p 1).re
    rw [hp0, hp1]
    constructor <;> simp
  obtain ⟨t₀, ht₀, hre₀⟩ := intermediate_value_Icc zero_le_one hre hzero
  have him : 2 < (p t₀).im := im_gt_of_re_zero (hmem t₀ ht₀).1 hre₀
  have h0im : (p 0).im = 0 := by rw [hp0]; simp
  have h1im : (p 1).im = 0 := by rw [hp1]; simp
  -- both legs are longer than 2
  have hd1 : 2 < dist (p 0) (p t₀) := by
    rw [dist_comm, Complex.dist_eq]
    have hn := Complex.im_le_norm (p t₀ - p 0)
    rw [Complex.sub_im, h0im, sub_zero] at hn
    linarith
  have hd2 : 2 < dist (p t₀) (p 1) := by
    rw [Complex.dist_eq]
    have hn := Complex.im_le_norm (p t₀ - p 1)
    rw [Complex.sub_im, h1im, sub_zero] at hn
    linarith
  -- split the variation at t₀
  have hsplit : eVariationOn p (Icc 0 t₀) + eVariationOn p (Icc t₀ 1) ≤
      eVariationOn p (Icc 0 1) :=
    calc eVariationOn p (Icc 0 t₀) + eVariationOn p (Icc t₀ 1)
        ≤ eVariationOn p (Icc 0 t₀ ∪ Icc t₀ 1) :=
          eVariationOn.add_le_union p (fun a ha b hb => ha.2.trans hb.1)
      _ ≤ eVariationOn p (Icc 0 1) :=
          eVariationOn.mono p (union_subset (Icc_subset_Icc le_rfl ht₀.2)
            (Icc_subset_Icc ht₀.1 le_rfl))
  have he1 : edist (p 0) (p t₀) ≤ eVariationOn p (Icc 0 t₀) :=
    eVariationOn.edist_le p ⟨le_rfl, ht₀.1⟩ ⟨ht₀.1, le_rfl⟩
  have he2 : edist (p t₀) (p 1) ≤ eVariationOn p (Icc t₀ 1) :=
    eVariationOn.edist_le p ⟨le_rfl, ht₀.2⟩ ⟨ht₀.2, le_rfl⟩
  have hsum : ENNReal.ofReal (dist (p 0) (p t₀) + dist (p t₀) (p 1)) ≤
      ENNReal.ofReal (dist (-1 : ℂ) 1 + 1) := by
    rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist]
    exact (add_le_add he1 he2).trans (hsplit.trans hvar)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  have hxy : dist (-1 : ℂ) 1 = 2 := by
    rw [Complex.dist_eq]
    norm_num
  linarith
