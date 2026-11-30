import Mathlib

/-!
# Boomerangs in Polya's orchard

Source: https://mathoverflow.net/questions/224015
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Pólya's orchard problem: trees (disks of radius `r`) stand at the lattice points, and one asks
how far one can see from the origin along straight lines. The source lets lines of sight follow
circular arcs instead: every nonzero lattice point of the plane carries a disk of radius `r`,
and `B(r)` is the furthest distance from the origin that can be seen along any circular arc (of
any radius) leaving the origin. The source notes that `B(r)` is finite for every `r > 0`, and asks:
"Can anyone see an estimate of, or a bound on `B` as a function of the disk radius `r`?"

`main` states that `B(r)` admits a bound of polynomial growth in `1 / r`: there are constants
`C` and `k` with `B(r) ≤ C / r ^ k` for every `r ∈ (0, 1/2]`.

Not stated: the sharp order of growth of `B(r)`, lower bounds (the source remarks that `B(r)`
exceeds the Pólya distance `√(1 - r²) / r`), and the source's guess about which arcs reach
furthest.

Conventions.
* The plane is `ℂ`. The lattice points are `m + n i` with `m, n ∈ ℤ`, not both zero. The trees
  are the open disks of radius `r` around them, so an arc may touch a tree tangentially. Open
  disks make more points visible than closed ones, so a bound on `B` is the stronger statement.
* A circular arc from the origin is parametrized by arclength `t ≥ 0`. It leaves the origin in
  direction `exp (i φ)` and has constant signed curvature `κ`: `arcPoint φ κ t` is
  `exp (i φ) (exp (i κ t) - 1) / (i κ)` for `κ ≠ 0` (a circle of radius `1 / |κ|` through the
  origin) and the straight ray `t exp (i φ)` for `κ = 0` (an arc of infinite radius). Arcs may be
  followed for any length; past a full turn a circle only repeats itself.
* A point `z` is visible if some arc reaches it, `arcPoint φ κ T = z` with `T ≥ 0`, and no point of
  the arc from the origin up to and including `z` lies in a tree.
* `B(r)` is the supremum of `‖z‖` over visible points, taken in `[0, ∞]`.
* `r ≤ 1/2` keeps the trees pairwise disjoint, as in Pólya's setting; larger trees only block
  more, so `B` is nonincreasing in `r`.
-/

namespace OMA.S_mo_224015

/-- The point at arclength `t` on the circular arc that leaves the origin in direction
`exp (i φ)` with constant signed curvature `κ` (for `κ = 0`, the straight ray). -/
noncomputable def arcPoint (φ κ t : ℝ) : ℂ :=
  if κ = 0 then (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  else Complex.exp ((φ : ℂ) * Complex.I) * (Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) - 1) /
    ((κ : ℂ) * Complex.I)

/-- `z` lies in a tree: within distance less than `r` of a nonzero lattice point. -/
def InTree (r : ℝ) (z : ℂ) : Prop :=
  ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧ dist z ⟨(m : ℝ), (n : ℝ)⟩ < r

/-- `z` is visible from the origin along a circular arc that meets no tree on the way. -/
def IsVisible (r : ℝ) (z : ℂ) : Prop :=
  ∃ φ κ T : ℝ, 0 ≤ T ∧ arcPoint φ κ T = z ∧ ∀ t ∈ Set.Icc 0 T, ¬ InTree r (arcPoint φ κ t)

/-- `B(r)`: the furthest distance visible along circular arcs, as a supremum in `[0, ∞]`. -/
noncomputable def B (r : ℝ) : ENNReal :=
  ⨆ (z : ℂ) (_ : IsVisible r z), ENNReal.ofReal ‖z‖

/-- `B(r)` is bounded by a polynomial in `1 / r` on `(0, 1/2]`. -/
theorem main :
    ∃ (C : ℝ) (k : ℕ), ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → B r ≤ ENNReal.ofReal (C / r ^ k) := by
  sorry

end OMA.S_mo_224015
