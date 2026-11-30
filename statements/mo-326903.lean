import Mathlib

/-!
# Do kissing numbers with distance $d$ always grow polynomially or exponentially in dimension?

Source: https://mathoverflow.net/questions/326903
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `A_d(n)` be the largest number of points on the unit sphere of `ℝⁿ` whose pairwise distances
are all at least `d`. The source recalls that `A_d(n)` grows exponentially for `d ≤ 1`, that
`A_{√2}(n) = 2n` (the cross-polytope), so that the growth is at most linear for `d > √2`, and that
`A_d(n)` is constant in `n` for `d ≥ √3`. It asks what happens for `d ∈ (1, √2)`: is `A_d(n)`
always either asymptotically linear or at least exponential, and if so, is the transition exactly
at `d = √2`? A side question asks whether `A_d(n)` is always asymptotically linear or constant for
`d ∈ (√2, √3)`.

`main` states that the transition is exactly at `√2`, in the following form.
* (exponential below `√2`) For every `d` with `0 < d < √2` there is `c > 1` with `cⁿ ≤ A_d(n)` for
  every `n ≥ 1`. This covers the asked range `(1, √2)`, so there `A_d(n)` is always at least
  exponential, and the linear alternative never occurs.
* (eventually constant above `√2`) For every `d > √2`, `A_d(n)` is eventually equal to
  `⌊d² / (d² − 2)⌋`. This answers the side question (constant, for the whole range `d > √2`, not
  only `(√2, √3)`), and it is stronger than the source's "at most linear". In terms of inner
  products, distance `≥ d` between unit vectors means inner product `≤ −δ` with `δ = d²/2 − 1`,
  and `d² / (d² − 2) = 1 + 1/δ` is Rankin's bound.

What `main` leaves out: the value `A_{√2}(n) = 2n` at the threshold itself, and the exponential
upper bound for `d > 0` (both are facts the source quotes, not questions it asks).

Conventions.
* The `n`-unit sphere is the unit sphere of `EuclideanSpace ℝ (Fin n)`, matching the source's
  `A_{√2}(n) = 2n`. A shift of `n` by one would not change either part of `main`'s answer in
  substance, but it would shift the constants.
* `A d n` is the supremum (`sSup` in `ℕ`) of the sizes of finite sets of unit vectors with pairwise
  distances at least `d`. For `d > 0` these sizes are bounded (the sphere is compact), so `A d n`
  is their maximum. For `d ≤ 0` and `n ≥ 2` they are unbounded and `sSup` returns the junk value
  `0`, so both parts of `main` assume `d > 0`.
* `cⁿ ≤ A_d(n)` is required for every `n ≥ 1` (not only for large `n`). For `n = 0` the sphere is
  empty and `A_d(0) = 0`.
-/

namespace OMA.S_mo_326903

/-- A finite set of unit vectors of `ℝⁿ` whose pairwise distances are at least `d`. -/
def IsSphericalCode (d : ℝ) {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ x ∈ S, ‖x‖ = 1) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y

/-- `A_d(n)`: the largest number of points on the unit sphere of `ℝⁿ` at pairwise distance at
least `d`. -/
noncomputable def A (d : ℝ) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin n)), IsSphericalCode d S ∧ S.card = k}

/-- The transition is exactly at `√2`: `A_d(n)` grows exponentially for every `d ∈ (0, √2)`, and
is eventually constant, equal to `⌊d² / (d² − 2)⌋`, for every `d > √2`. -/
theorem main :
    (∀ d : ℝ, 0 < d → d < Real.sqrt 2 →
      ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 1 ≤ n → c ^ n ≤ (A d n : ℝ)) ∧
    (∀ d : ℝ, Real.sqrt 2 < d →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → A d n = ⌊d ^ 2 / (d ^ 2 - 2)⌋₊) := by
  sorry

end OMA.S_mo_326903
