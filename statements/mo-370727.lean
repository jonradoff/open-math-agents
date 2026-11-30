import Mathlib

/-!
# On cycloids and other roulettes

Source: https://mathoverflow.net/questions/370727
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

A point on the rim of a circle rolling along a line without slipping traces a cycloid. The source
rolls wheels with smooth convex shapes, all of the same perimeter, along a line. Every point of the
rim then traces a roulette made of congruent arches, each with base length equal to the perimeter.
For a non-circular wheel different rim points trace different arches, so (Note 1 of the source) the
quantity of interest is the average, over all the points of the rim, of the area under an arch. The
first question asks: is this average an extremum when the wheel is a circle (and the roulette is a
cycloid)? `main` states the affirmative claim: for every perimeter `L > 0`, the circle of perimeter
`L` is extremal among wheels of perimeter `L`, that is, either every such wheel has average arch area
at most the circle's, or every such wheel has average arch area at least the circle's.

Not stated: the second question (is there a smooth convex wheel with a rim point whose roulette is an
arc of a circle) and its variants in Notes 2 and 3. A local version of the first question (comparing
the circle only with wheels close to it) is weaker than `main` and is not stated separately.

Conventions.
* A wheel is a convex body in the plane whose boundary is smooth (`C^∞`) with positive curvature
  everywhere. It is given by its support function `h` (with respect to the origin), a `2π`-periodic
  `C^∞` function with `h + h'' > 0`; every such body has exactly one such `h`, and every such `h` is
  the support function of one such body. The boundary point with outer unit normal `(cos θ, sin θ)`
  is `(rimX h θ, rimY h θ) = (h cos θ - h' sin θ, h sin θ + h' cos θ)`; it goes once counterclockwise
  around the boundary as `θ` runs over `[0, 2π)`. Wheels whose boundary curvature vanishes somewhere
  are not included; this restricts the universal quantifier and so weakens `main`.
* For a wheel all functions below are smooth in `θ`, so every `deriv` is a genuine derivative.
  `speed h θ` is the speed of this parametrization, `arcLength h θ` the length of the boundary from
  parameter `0` to `θ`, and `perimeter h = arcLength h (2π)` the length of the whole boundary.
  `(tanX h θ, tanY h θ)` is the unit tangent at the boundary point `θ`, and `(-tanY h θ, tanX h θ)`
  is the inward unit normal there.
* Rolling. The wheel rolls without slipping to the right along the `x`-axis, on the upper side. When
  it touches the line at the boundary point with parameter `θ`, that point sits at `(arcLength h θ, 0)`
  (no slipping: the distance rolled on the line equals the length rolled off the rim), with the unit
  tangent there pointing along `+x` and the inward normal along `+y`. So a point `p` of the wheel sits
  at `(arcLength h θ + ⟪p - c, T⟫, ⟪p - c, N⟫)`, where `c` is the contact point and `T`, `N` are the
  unit tangent and inward normal at `c`: an orientation-preserving rigid motion of the wheel. The
  roulette of the rim point with parameter `ψ` is `θ ↦ (rouletteX h ψ θ, rouletteY h ψ θ)`.
  Translating or rotating the wheel in its own plane does not change the roulettes up to rigid
  motions, so working with support functions about a fixed origin loses nothing.
* Arches. The rim point with parameter `ψ` lies on the line exactly when it is the contact point,
  that is, when `θ ≡ ψ (mod 2π)`. So one arch of its roulette is traced for `θ ∈ [ψ, ψ + 2π]`, from
  `(arcLength h ψ, 0)` to `(arcLength h ψ + perimeter h, 0)`; the other arches are translates of it.
* Area under an arch. `archRegion h ψ` is the region between that arch and the line: the union of
  the vertical segments joining each point of the arch to the line. `archArea h ψ` is its area, the
  Lebesgue measure on `ℝ × ℝ`. Along an arch the roulette stays in the closed upper half-plane and
  its `x`-coordinate never decreases (the velocity of a point of a rolling body has `x`-component
  equal to the angular speed times its height above the contact point), so this region is the
  region under the arch.
* Average. Rim points are weighted by arclength, the uniform measure on the boundary curve, as the
  source's average among all the points of the rim suggests: the average is
  `(∫₀^{2π} archArea h ψ * speed h ψ dψ) / perimeter h`. Weighting rim points in another way (for
  example by the direction of their outer normal) gives a different average, not considered here.
* The circle of perimeter `L` (centred at the origin) has constant support function `L / (2π)`.
* Extremum means a global, not necessarily strict, maximum or minimum over all wheels of the same
  perimeter. Which of the two occurs may depend on `L` (by scaling it does not, but `main` does not
  ask for this).
-/

namespace OMA.S_mo_370727

open Real
open scoped ContDiff

/-- `h` is the support function of a wheel: `C^∞`, `2π`-periodic, with `h + h'' > 0`. -/
def IsWheel (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧ Function.Periodic h (2 * π) ∧ ∀ θ, 0 < h θ + deriv (deriv h) θ

/-- First coordinate of the boundary point with outer unit normal `(cos θ, sin θ)`. -/
noncomputable def rimX (h : ℝ → ℝ) (θ : ℝ) : ℝ := h θ * cos θ - deriv h θ * sin θ

/-- Second coordinate of the boundary point with outer unit normal `(cos θ, sin θ)`. -/
noncomputable def rimY (h : ℝ → ℝ) (θ : ℝ) : ℝ := h θ * sin θ + deriv h θ * cos θ

/-- Speed of the boundary parametrization `θ ↦ (rimX h θ, rimY h θ)`. -/
noncomputable def speed (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  √(deriv (rimX h) θ ^ 2 + deriv (rimY h) θ ^ 2)

/-- Length of the boundary from parameter `0` to parameter `θ`. -/
noncomputable def arcLength (h : ℝ → ℝ) (θ : ℝ) : ℝ := ∫ t in (0)..θ, speed h t

/-- The perimeter of the wheel: the length of its whole boundary. -/
noncomputable def perimeter (h : ℝ → ℝ) : ℝ := arcLength h (2 * π)

/-- First coordinate of the unit tangent at the boundary point with parameter `θ`. -/
noncomputable def tanX (h : ℝ → ℝ) (θ : ℝ) : ℝ := deriv (rimX h) θ / speed h θ

/-- Second coordinate of the unit tangent at the boundary point with parameter `θ`. -/
noncomputable def tanY (h : ℝ → ℝ) (θ : ℝ) : ℝ := deriv (rimY h) θ / speed h θ

/-- First coordinate of the rim point with parameter `ψ` while the wheel touches the line at the
boundary point with parameter `θ`. -/
noncomputable def rouletteX (h : ℝ → ℝ) (ψ θ : ℝ) : ℝ :=
  arcLength h θ + (rimX h ψ - rimX h θ) * tanX h θ + (rimY h ψ - rimY h θ) * tanY h θ

/-- Second coordinate (height above the line) of the rim point with parameter `ψ` while the wheel
touches the line at the boundary point with parameter `θ`. -/
noncomputable def rouletteY (h : ℝ → ℝ) (ψ θ : ℝ) : ℝ :=
  (rimX h ψ - rimX h θ) * (-tanY h θ) + (rimY h ψ - rimY h θ) * tanX h θ

/-- The region between the line and one arch of the roulette of the rim point with parameter `ψ`,
traced from one touchdown of the point (`θ = ψ`) to the next (`θ = ψ + 2π`): the union of the
vertical segments joining the points of the arch to the line. -/
def archRegion (h : ℝ → ℝ) (ψ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ θ ∈ Set.Icc ψ (ψ + 2 * π), p.1 = rouletteX h ψ θ ∧ 0 ≤ p.2 ∧ p.2 ≤ rouletteY h ψ θ}

/-- The area under one arch of the roulette of the rim point with parameter `ψ`. -/
noncomputable def archArea (h : ℝ → ℝ) (ψ : ℝ) : ℝ :=
  (MeasureTheory.volume (archRegion h ψ)).toReal

/-- The arch area averaged over all the points of the rim, weighted by arclength. -/
noncomputable def avgArchArea (h : ℝ → ℝ) : ℝ :=
  (∫ ψ in (0)..2 * π, archArea h ψ * speed h ψ) / perimeter h

/-- Among wheels of any fixed perimeter `L`, the average arch area is extremal at the circle of
perimeter `L` (support function `L / (2π)`): it is a maximum or a minimum there. -/
theorem main :
    ∀ L : ℝ, 0 < L →
      (∀ h : ℝ → ℝ, IsWheel h → perimeter h = L →
          avgArchArea h ≤ avgArchArea (fun _ => L / (2 * π))) ∨
        (∀ h : ℝ → ℝ, IsWheel h → perimeter h = L →
          avgArchArea (fun _ => L / (2 * π)) ≤ avgArchArea h) := by
  sorry

end OMA.S_mo_370727
