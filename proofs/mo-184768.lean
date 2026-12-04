import OMAStatements.S_mo_184768

/-!
Proof for mo-184768: a continuous functional on `C(ℝ, ℝ)` (compact-open topology) that only
depends on the germ at `0` only depends on the value at `0`.

Idea: shrink `f` towards the constant `f 0` by `ε` (subtract the clamp of `f x - f 0` to
`[-ε, ε]`). The result is within `ε` of `f` everywhere and equals `f 0` near `0` (continuity
of `f` at `0`). Germ invariance gives `Φ (shrunk f) = Φ (const (f 0))`; uniform convergence
as `ε → 0` and continuity of `Φ` give `Φ f = Φ (const (f 0))`.
-/

namespace OMA.S_mo_184768.Pf

open Filter Topology

/-- `x ↦ f x - clamp (f x - c) to [-ε, ε]`. -/
noncomputable def shrink (f : C(ℝ, ℝ)) (c ε : ℝ) : C(ℝ, ℝ) :=
  ⟨fun x => f x - max (-ε) (min ε (f x - c)), by fun_prop⟩

lemma shrink_dist (f : C(ℝ, ℝ)) (c ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) :
    dist (f x) (shrink f c ε x) ≤ ε := by
  simp only [shrink, ContinuousMap.coe_mk, Real.dist_eq]
  rw [sub_sub_cancel, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma shrink_eventually (f : C(ℝ, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    (⇑(shrink f (f 0) ε)) =ᶠ[𝓝 (0:ℝ)] ⇑(ContinuousMap.const ℝ (f 0)) := by
  have h : ∀ᶠ x in 𝓝 (0:ℝ), f x ∈ Metric.ball (f 0) ε :=
    f.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  filter_upwards [h] with x hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  simp only [shrink, ContinuousMap.coe_mk, ContinuousMap.const_apply]
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

lemma tendsto_shrink (f : C(ℝ, ℝ)) (c : ℝ) :
    Tendsto (fun n : ℕ => shrink f c (1 / ((n:ℝ) + 1))) atTop (𝓝 f) := by
  apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
  apply TendstoUniformly.tendstoLocallyUniformly
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop N] with n hn x
  calc dist (f x) (shrink f c (1 / ((n:ℝ) + 1)) x) ≤ 1 / ((n:ℝ) + 1) :=
        shrink_dist f c _ (by positivity) x
    _ ≤ 1 / ((N:ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N:ℝ) ≤ n := by exact_mod_cast hn
        linarith
    _ < ε := hN

lemma eq_const (Φ : C(ℝ, ℝ) → ℝ) (hΦ : Continuous Φ)
    (hgerm : ∀ f g : C(ℝ, ℝ), (⇑f =ᶠ[nhds (0 : ℝ)] ⇑g) → Φ f = Φ g) (f : C(ℝ, ℝ)) :
    Φ f = Φ (ContinuousMap.const ℝ (f 0)) := by
  have hc : IsClosed {h : C(ℝ, ℝ) | Φ h = Φ (ContinuousMap.const ℝ (f 0))} :=
    isClosed_eq hΦ continuous_const
  apply hc.mem_of_tendsto (tendsto_shrink f (f 0))
  filter_upwards with n
  exact hgerm _ _ (shrink_eventually f _ (by positivity))

end OMA.S_mo_184768.Pf

theorem OMA.solution : type_of% @OMA.S_mo_184768.main := by
  intro Φ hΦ hgerm f g hfg
  rw [OMA.S_mo_184768.Pf.eq_const Φ hΦ hgerm f, OMA.S_mo_184768.Pf.eq_const Φ hΦ hgerm g, hfg]
