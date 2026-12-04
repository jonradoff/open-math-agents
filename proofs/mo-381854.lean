import OMAStatements.S_mo_381854

/-!
Disproof. A continuous modification does not make a Gaussian process sample continuous.
Take n = 1, Omega = the real line with the standard normal law P, the continuous Gaussian process
Y(t, w) = w (every finite-dimensional law is the image of N(0,1) under the diagonal linear map),
and X(t, w) = w + [t_0 = w]. For each fixed t, X t = Y t except on the single point w = t_0, a
P-null set, so X is a Gaussian process and Y is a measurable, continuous modification of X. But for
every w the path t -> X(t, w) jumps at t = (w): it equals w off that point and w + 1 at it.
So the right side of the claimed equivalence holds and the left side fails.
(The asker's own example, discontinuous Brownian motion, is of the same kind.)
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_381854.Pf

/-- The standard normal law on the sample space `ℝ`. -/
noncomputable abbrev P0 : Measure ℝ := gaussianReal 0 1

/-- The continuous Gaussian process `Y(t, ω) = ω`. -/
def Yp : (Fin 1 → ℝ) → ℝ → ℝ := fun _ ω => ω

/-- Its modification `X(t, ω) = ω + [t₀ = ω]`. -/
noncomputable def Xp : (Fin 1 → ℝ) → ℝ → ℝ := fun t ω => ω + if t 0 = ω then 1 else 0

theorem Yp_gauss : IsGaussianProcess Yp P0 := by
  refine ⟨fun I => ?_⟩
  let L : ℝ →L[ℝ] ((i : I) → ℝ) := ContinuousLinearMap.pi (fun _ : I => ContinuousLinearMap.id ℝ ℝ)
  have h := (IsGaussian.hasGaussianLaw_id (μ := P0)).map_fun L
  have e : (fun ω : ℝ => I.restrict (fun t => Yp t ω)) = fun ω => L (id ω) := by
    funext ω
    ext i
    simp [Yp, L]
  rw [e]
  exact h

theorem null_point (a : ℝ) : P0 {a} = 0 :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)

theorem ae_eq (t : Fin 1 → ℝ) : Xp t =ᵐ[P0] Yp t := by
  rw [Filter.EventuallyEq, ae_iff]
  apply measure_mono_null _ (null_point (t 0))
  intro ω hω
  simp only [Set.mem_setOf_eq, Xp, Yp] at hω
  rw [Set.mem_singleton_iff]
  by_contra hne
  apply hω
  rw [if_neg (fun h => hne h.symm)]
  ring

theorem Xp_meas (t : Fin 1 → ℝ) : Measurable (Xp t) := by
  unfold Xp
  exact measurable_id.add
    (Measurable.ite (measurableSet_eq_fun measurable_const measurable_id) measurable_const
      measurable_const)

theorem Xp_not_cont (ω : ℝ) : ¬ Continuous (fun t => Xp t ω) := by
  intro hc
  let g : ℝ → (Fin 1 → ℝ) := fun s _ => s
  have hg : Continuous g := continuous_pi (fun _ => continuous_id)
  have hh : Continuous (fun s => Xp (g s) ω) := hc.comp hg
  have hcl : IsClosed {s : ℝ | Xp (g s) ω = ω} := isClosed_eq hh continuous_const
  have hsub : ({ω}ᶜ : Set ℝ) ⊆ {s | Xp (g s) ω = ω} := by
    intro s hs
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    simp only [Set.mem_setOf_eq, Xp, g]
    rw [if_neg hs]
    ring
  have hall := hcl.closure_subset_iff.mpr hsub
  rw [(dense_compl_singleton ω).closure_eq] at hall
  have hω := hall (Set.mem_univ ω)
  simp only [Set.mem_setOf_eq, Xp, g] at hω
  norm_num at hω

end OMA.S_mo_381854.Pf

open OMA.S_mo_381854.Pf in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381854.main) := by
  intro h
  have hiff := h 1 ℝ P0 Xp Xp_meas (Yp_gauss.congr (fun t => (ae_eq t).symm))
  have hae := hiff.mpr ⟨Yp, fun _ => measurable_id, ae_eq,
    Filter.Eventually.of_forall (fun _ => continuous_const)⟩
  obtain ⟨ω, hω⟩ := hae.exists
  exact Xp_not_cont ω hω
