import OMAStatements.S_mo_482705

/-!
Proof for mo-482705: at `s = i` the archimedean factor `∏ Γ_ℂ(s - min(p, q))^{m(p,q)}` over Hodge
types of weight `2i - 1` is analytic and non-zero, and so is the bad-place factor
`∏ P_j(N_j^{-s})⁻¹` when its denominators do not vanish at `s = i`; multiplying a meromorphic
function by them does not change its order at `i`.

`p + q + 1 = 2i` forces `min(p, q) < i`, so every argument `i - min(p, q)` has positive real
part, where `Γ_ℂ` is analytic (its inverse is entire) and non-zero (`Γ` has no zeros). Each
`s ↦ P_j(exp(-s log N_j))` is entire, so its inverse is analytic where it does not vanish.
Multiplication by an analytic function that does not vanish at the point keeps the meromorphic
order (Mathlib `meromorphicOrderAt_mul_of_ne_zero`).
-/

namespace OMA.S_mo_482705.Pf

lemma gammaC_ne_zero {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
  simp [Real.pi_ne_zero]

lemma gammaC_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Complex.Gammaℂ s := by
  have h1 : AnalyticAt ℂ (fun s => (Complex.Gammaℂ s)⁻¹) s :=
    Complex.differentiable_Gammaℂ_inv.analyticAt s
  have h2 := h1.inv (inv_ne_zero (gammaC_ne_zero hs))
  have h3 : (fun s => (Complex.Gammaℂ s)⁻¹)⁻¹ = Complex.Gammaℂ := by
    funext s; simp only [Pi.inv_apply, inv_inv]
  rw [h3] at h2
  exact h2

lemma min_lt {i : ℕ} {a : ℕ × ℕ} (h : a.1 + a.2 + 1 = 2 * i) : min a.1 a.2 < i := by
  rcases le_total a.1 a.2 with h' | h'
  · rw [min_eq_left h']; omega
  · rw [min_eq_right h']; omega

lemma re_pos {i : ℕ} {a : ℕ × ℕ} (h : a.1 + a.2 + 1 = 2 * i) :
    0 < ((i : ℂ) - ((min a.1 a.2 : ℕ) : ℂ)).re := by
  have hlt : ((min a.1 a.2 : ℕ) : ℝ) < (i : ℝ) := by exact_mod_cast min_lt h
  simp only [Complex.sub_re, Complex.natCast_re]
  linarith

lemma arch_analytic (i : ℕ) (types : Finset (ℕ × ℕ)) (multiplicity : ℕ × ℕ → ℕ)
    (hw : ∀ a ∈ types, a.1 + a.2 + 1 = 2 * i) :
    AnalyticAt ℂ (infinityFactor types multiplicity) (i : ℂ) := by
  unfold infinityFactor
  apply Finset.analyticAt_fun_prod
  intro a ha
  apply AnalyticAt.pow
  have hg := gammaC_analytic (re_pos (hw a ha))
  exact AnalyticAt.comp (f := fun z : ℂ => z - ((min a.1 a.2 : ℕ) : ℂ)) hg (by fun_prop)

lemma arch_ne_zero (i : ℕ) (types : Finset (ℕ × ℕ)) (multiplicity : ℕ × ℕ → ℕ)
    (hw : ∀ a ∈ types, a.1 + a.2 + 1 = 2 * i) :
    infinityFactor types multiplicity (i : ℂ) ≠ 0 := by
  unfold infinityFactor
  rw [Finset.prod_ne_zero_iff]
  intro a ha
  exact pow_ne_zero _ (gammaC_ne_zero (re_pos (hw a ha)))

lemma bad_analytic (i : ℕ) {m : ℕ} (norm : Fin m → ℕ) (denominator : Fin m → Polynomial ℂ)
    (hden : ∀ j, (denominator j).eval
          (Complex.exp (-(i : ℂ) * ((Real.log (norm j : ℝ)) : ℂ))) ≠ 0) :
    AnalyticAt ℂ (finiteFactor norm denominator) (i : ℂ) := by
  unfold finiteFactor
  apply Finset.analyticAt_fun_prod
  intro j _
  have hd : Differentiable ℂ (fun s : ℂ =>
      (denominator j).eval (Complex.exp (-s * ((Real.log (norm j : ℝ)) : ℂ)))) :=
    (denominator j).differentiable.comp (by fun_prop)
  exact (hd.analyticAt (i : ℂ)).inv (hden j)

lemma bad_ne_zero (i : ℕ) {m : ℕ} (norm : Fin m → ℕ) (denominator : Fin m → Polynomial ℂ)
    (hden : ∀ j, (denominator j).eval
          (Complex.exp (-(i : ℂ) * ((Real.log (norm j : ℝ)) : ℂ))) ≠ 0) :
    finiteFactor norm denominator (i : ℂ) ≠ 0 := by
  unfold finiteFactor
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact inv_ne_zero (hden j)

end OMA.S_mo_482705.Pf

theorem OMA.solution : type_of% @OMA.S_mo_482705.main := by
  intro i types multiplicity _ hw arch
  have hA : AnalyticAt ℂ arch (i : ℂ) := OMA.S_mo_482705.Pf.arch_analytic i types multiplicity hw
  have hA0 : arch (i : ℂ) ≠ 0 := OMA.S_mo_482705.Pf.arch_ne_zero i types multiplicity hw
  refine ⟨hA, hA0, ?_, ?_⟩
  · intro F _
    have hfun : (fun s => F s * arch s) = arch * F := by
      funext s; simp only [Pi.mul_apply]; ring
    rw [hfun]
    exact meromorphicOrderAt_mul_of_ne_zero hA hA0
  · intro m norm denominator _ hden bad
    have hB : AnalyticAt ℂ bad (i : ℂ) := OMA.S_mo_482705.Pf.bad_analytic i norm denominator hden
    have hB0 : bad (i : ℂ) ≠ 0 := OMA.S_mo_482705.Pf.bad_ne_zero i norm denominator hden
    refine ⟨hB, hB0, ?_⟩
    intro F _
    have hfun : (fun s => F s * bad s * arch s) = (bad * arch) * F := by
      funext s; simp only [Pi.mul_apply]; ring
    rw [hfun]
    exact meromorphicOrderAt_mul_of_ne_zero (hB.mul hA) (mul_ne_zero hB0 hA0)
