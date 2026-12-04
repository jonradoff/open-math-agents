import OMAStatements.S_mo_303241

open Filter Topology

namespace OMA.P303241

/-- The space `Fin 3 → ℝ` (the same type as the statement's `V`). -/
abbrev W : Type := Fin 3 → ℝ

/-- A function vanishing on an open set has zero derivative at each point of it. -/
lemma hasDeriv_zero_of_vanish {g : W → ℝ} {g' : W →L[ℝ] ℝ} {U : Set W} {x : W}
    (hU : IsOpen U) (hx : x ∈ U) (hg : ∀ y ∈ U, g y = 0) (hd : HasFDerivAt g g' x) :
    g' = 0 := by
  have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hg y hy
  exact hd.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev)

/-- The analytic half: a `C^2` function whose derivative along the kernel of
`alpha = dx2 - x1 dx0` equals `-x2 dx0 * f` vanishes identically on the open set. -/
theorem part_two (U : Set W) (hU : IsOpen U) (f : W → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (H : ∀ x ∈ U, ∀ v : W, v 2 - x 1 * v 0 = 0 → fderiv ℝ f x v + x 2 * v 0 * f x = 0) :
    ∀ x ∈ U, f x = 0 := by
  set e0 : W := ![1, 0, 0] with he0
  set e1 : W := ![0, 1, 0] with he1
  set e2 : W := ![0, 0, 1] with he2
  have hcd : ∀ y ∈ U, ContDiffAt ℝ 2 f y := fun y hy => hf.contDiffAt (hU.mem_nhds hy)
  have hdf : ∀ y ∈ U, HasFDerivAt f (fderiv ℝ f y) y := fun y hy =>
    ((hcd y hy).differentiableAt two_ne_zero).hasFDerivAt
  have hD : ∀ y ∈ U, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y := fun y hy =>
    (((hcd y hy).fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt
      one_ne_zero).hasFDerivAt
  have hS : ∀ y ∈ U, ∀ v w : W,
      fderiv ℝ (fderiv ℝ f) y v w = fderiv ℝ (fderiv ℝ f) y w v :=
    fun y hy => (hcd y hy).isSymmSndFDerivAt (by simp)
  have F1 : ∀ y ∈ U, fderiv ℝ f y e1 = 0 := by
    intro y hy
    have := H y hy e1 (by simp [he1])
    simpa [he1] using this
  have F2 : ∀ y ∈ U, fderiv ℝ f y e0 + y 1 * fderiv ℝ f y e2 + y 2 * f y = 0 := by
    intro y hy
    have hv : (![1, 0, y 1] : W) = e0 + y 1 • e2 := by
      ext i
      fin_cases i <;> simp [he0, he2]
    have := H y hy ![1, 0, y 1] (by simp)
    rw [hv, map_add, map_smul] at this
    simpa [he0, he2] using this
  have L1 : ∀ x ∈ U, ∀ v : W, (∀ y ∈ U, fderiv ℝ f y v = 0) →
      ∀ u, fderiv ℝ (fderiv ℝ f) x u v = 0 := by
    intro x hx v hv u
    have h0 := hasDeriv_zero_of_vanish hU hx hv
      ((hD x hx).clm_apply (hasFDerivAt_const v x))
    have := congrArg (fun L : W →L[ℝ] ℝ => L u) h0
    simpa using this
  have K : ∀ x ∈ U, ∀ u : W, fderiv ℝ (fderiv ℝ f) x u e0
      + (x 1 * fderiv ℝ (fderiv ℝ f) x u e2 + fderiv ℝ f x e2 * u 1)
      + (x 2 * fderiv ℝ f x u + f x * u 2) = 0 := by
    intro x hx u
    have hA := (hD x hx).clm_apply (hasFDerivAt_const e0 x)
    have hB := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x).mul
      ((hD x hx).clm_apply (hasFDerivAt_const e2 x))
    have hC := (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x).mul (hdf x hx)
    have h0 := hasDeriv_zero_of_vanish hU hx F2 ((hA.add hB).add hC)
    have := congrArg (fun L : W →L[ℝ] ℝ => L u) h0
    simp at this
    linarith
  have F3 : ∀ y ∈ U, fderiv ℝ f y e2 = 0 := by
    intro y hy
    have h := K y hy e1
    have a1 := L1 y hy e1 F1 e0
    have a2 := L1 y hy e1 F1 e2
    rw [hS y hy] at a1 a2
    rw [a1, a2, F1 y hy] at h
    simpa [he1] using h
  intro x hx
  have h := K x hx e2
  have a1 := L1 x hx e2 F3 e0
  have a2 := L1 x hx e2 F3 e2
  rw [hS x hx] at a1
  rw [a1, a2, F3 x hx] at h
  simpa [he2] using h

end OMA.P303241

theorem OMA.solution : type_of% @OMA.S_mo_303241.main := by
  refine ⟨?_, ?_⟩
  · intro x u v hu hv
    simp only [OMA.S_mo_303241.alpha, OMA.S_mo_303241.Omega] at *
    have hu' : u 2 = x 1 * u 0 := by linarith
    have hv' : v 2 = x 1 * v 0 := by linarith
    rw [hu', hv']
    ring
  · intro U hU f hf H x hx
    refine OMA.P303241.part_two U hU f hf ?_ x hx
    intro y hy v hv
    have := H y hy v (by simpa [OMA.S_mo_303241.alpha] using hv)
    simpa [OMA.S_mo_303241.omega] using this
