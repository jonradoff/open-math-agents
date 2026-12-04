import OMAStatements.S_mo_373260

/-!
Proof for mo-373260: for a separable metric space `X`, Billingsley's relative compactness of
`M ⊆ P(X)` (every sequence in `M` has a subsequence converging in `P(X)`) is equivalent to
`closure M` being compact.

`P(X)` with the weak topology is metrizable (Mathlib, via the Lévy–Prokhorov metric), so compact
equals sequentially compact. (⇐) a sequence in `M` lies in the compact `closure M`, so it has a
convergent subsequence. (⇒) for a sequence `y` in `closure M` pick `x n ∈ M` within `1/(n+1)` of
`y n`; a convergent subsequence of `x` gives the same limit for `y`, and that limit lies in
`closure M`.
-/

namespace OMA.S_mo_373260.Pf

open MeasureTheory Filter Topology

lemma seq_of_billingsley {X : Type} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (M : Set (ProbabilityMeasure X))
    (hB : BillingsleyRelCompact M) : IsSeqCompact (closure M) := by
  letI : PseudoMetricSpace (ProbabilityMeasure X) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  intro y hy
  have hx : ∀ n : ℕ, ∃ x ∈ M, dist (y n) x < 1 / ((n : ℝ) + 1) := fun n =>
    Metric.mem_closure_iff.mp (hy n) _ (by positivity)
  choose x hxM hxd using hx
  obtain ⟨ν, φ, hφ, hlim⟩ := hB x hxM
  refine ⟨ν, mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hxM (φ n)), φ, hφ, ?_⟩
  refine hlim.congr_dist ?_
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h1 : dist (x (φ n)) (y (φ n)) < 1 / ((φ n : ℝ) + 1) := by
    rw [dist_comm]; exact hxd (φ n)
  have h2 : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
    linarith
  exact (lt_of_lt_of_le h1 h2).le

end OMA.S_mo_373260.Pf

theorem OMA.solution : type_of% @OMA.S_mo_373260.main := by
  intro X _ _ _ _ M
  constructor
  · intro hB
    exact (OMA.S_mo_373260.Pf.seq_of_billingsley M hB).isCompact
  · intro hK μ hμ
    obtain ⟨ν, -, φ, hφ, hlim⟩ := hK.isSeqCompact (fun n => subset_closure (hμ n))
    exact ⟨ν, φ, hφ, hlim⟩
