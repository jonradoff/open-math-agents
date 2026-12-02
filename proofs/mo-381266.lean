import OMAStatements.S_mo_381266

open OMA.S_mo_381266

lemma sq_half_strongConvex : StrongConvexOn Set.univ 1 (fun x : ℝ => x ^ 2 / 2) := by
  rw [strongConvexOn_iff_convex]
  have h : (fun x : ℝ => x ^ 2 / 2 - 1 / (2 : ℝ) * ‖x‖ ^ 2) = fun _ => (0 : ℝ) := by
    funext x
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [h]
  exact convexOn_const 0 convex_univ

theorem OMA.solution : type_of% @OMA.S_mo_381266.main := by
  intro n hn B
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : B < (|B| + 1) ^ 2 / 2 := by
    nlinarith [abs_nonneg B, le_abs_self B, sq_nonneg |B|]
  have hapos : 0 < |B| + 1 := by positivity
  generalize |B| + 1 = a at hB hapos
  refine ⟨a, hapos, a ^ 2 / 2, 0, a ^ 2, ?_, ?_, ?_, by linarith, by linarith⟩
  · constructor
    · refine ⟨fun x => x ^ 2 / 2, fun x => x ^ 2 / 2, sq_half_strongConvex,
        sq_half_strongConvex, ?_, ?_⟩
      · intro x y
        show x * y ≤ x ^ 2 / 2 + y ^ 2 / 2
        nlinarith [sq_nonneg (x - y)]
      · show a ^ 2 / 2 = ((0 : ℝ) ^ 2 / 2 + a ^ 2 / 2 + (0 : ℝ) ^ 2 / 2 + a ^ 2 / 2) / 2
        ring
    · rintro v ⟨f, g, _, _, hfg, rfl⟩
      have h0 := hfg 0 0
      have h1 := hfg a a
      nlinarith
  · constructor
    · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
      · intro i j
        simp
      · intro i j
        simp
      · intro i j
        simp
      · simp
    · rintro v ⟨f, g, df, dg, h1, _, _, rfl⟩
      have hsum : (0 : ℝ) ≤ ∑ i, (f i + g i) :=
        Finset.sum_nonneg (fun i _ => by simpa using h1 i i)
      rw [Finset.sum_add_distrib] at hsum
      exact div_nonneg hsum hn'.le
  · constructor
    · refine ⟨fun _ => a ^ 2 / 2, fun _ => a ^ 2 / 2, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
      · intro i j
        show a * a ≤ a ^ 2 / 2 + a ^ 2 / 2
        nlinarith
      · intro i j
        simp
      · intro i j
        simp
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [eq_div_iff hn'.ne']
        ring
    · rintro v ⟨f, g, df, dg, h1, _, _, rfl⟩
      have hsum : ∑ _i : Fin n, a * a ≤ ∑ i, (f i + g i) :=
        Finset.sum_le_sum (fun i _ => h1 i i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      rw [le_div_iff₀ hn']
      nlinarith
