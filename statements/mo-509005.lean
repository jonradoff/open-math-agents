import Mathlib

/-!
# Classifying regular polyhedra starting from a bad definition

Source: https://mathoverflow.net/questions/509005
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

The asker defines a regular polyhedron as a convex polyhedron whose faces are congruent regular
polygons and whose vertices all have the same degree. With this definition the Schläfli symbol is
one of `(3;3)`, `(4;3)`, `(5;3)`, `(3;4)`, `(3;5)`, and the remaining task is uniqueness up to
similarity for each symbol. The asker settles the degree-3 cases and `(3;4)` and asks about
`(3;5)`: must a convex polyhedron with five congruent equilateral triangles meeting at each vertex
be a regular icosahedron? `main` states this claim: every convex polyhedron in `ℝ³` all of whose
faces are equilateral triangles of one common side length `s`, and each of whose vertices lies in
exactly five faces, is a regular icosahedron, that is, it is similar to the standard icosahedron.

Not stated: the asker's stronger alternative question (whether the bad definition alone forces
equal dihedral angles at all edges, for every Schläfli symbol), and the other four symbols.

Conventions.
* Space: `EuclideanSpace ℝ (Fin 3)`.
* A convex polyhedron is the convex hull of a finite set of points with nonempty interior, so it is
  bounded and three-dimensional (`IsConvexPolyhedron`).
* Faces are the faces cut out by supporting planes: the set of points of `P` where a nonzero linear
  functional `x ↦ ⟪u, x⟫` attains its maximum over `P` (`IsSupportedFace`). A facet is such a face
  whose affine span is a plane (`IsFacet`); the source's "faces" are the facets.
* The vertices of `P` are its extreme points (`Set.extremePoints ℝ P`).
* "Five congruent equilateral triangles meeting at each vertex": every facet is the convex hull of
  three points at mutual distance `s`, with the same `s` for all facets, and every vertex lies in
  exactly five facets (the set of facets containing it has `ncard` five, so it is finite).
* A regular icosahedron is the image of the standard icosahedron (the convex hull of the twelve
  points `(0, ±1, ±φ)`, `(±1, ±φ, 0)`, `(±φ, 0, ±1)`, `φ` the golden ratio) under a dilation by
  some `r > 0` followed by an affine isometry of `ℝ³` (`IsRegularIcosahedron`).
-/

namespace OMA.S_mo_509005

open scoped RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A convex polyhedron: the convex hull of finitely many points of `ℝ³`, with nonempty interior. -/
def IsConvexPolyhedron (P : Set E3) : Prop :=
  ∃ S : Finset E3, P = convexHull ℝ (S : Set E3) ∧ (interior P).Nonempty

/-- `F` is the face of `P` cut out by a supporting plane: the points of `P` where the nonzero linear
functional `x ↦ ⟪u, x⟫` attains its maximum over `P`. -/
def IsSupportedFace (P F : Set E3) : Prop :=
  ∃ u : E3, u ≠ 0 ∧ F = {x ∈ P | ∀ y ∈ P, ⟪u, y⟫ ≤ ⟪u, x⟫}

/-- A facet of `P`: a face cut out by a supporting plane whose affine span is two-dimensional. -/
def IsFacet (P F : Set E3) : Prop :=
  IsSupportedFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2

/-- `F` is an equilateral triangle with side `s`: the convex hull of three points at mutual
distance `s`. -/
def IsEquilateralTriangle (F : Set E3) (s : ℝ) : Prop :=
  ∃ a b c : E3, F = convexHull ℝ {a, b, c} ∧ dist a b = s ∧ dist b c = s ∧ dist c a = s

/-- The twelve vertices of the standard icosahedron: the cyclic permutations of `(0, ±1, ±φ)`. -/
def icosahedronVertices : Set E3 :=
  {x | ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
    (x = WithLp.toLp 2 ![0, a, b * Real.goldenRatio] ∨
      x = WithLp.toLp 2 ![a, b * Real.goldenRatio, 0] ∨
      x = WithLp.toLp 2 ![b * Real.goldenRatio, 0, a])}

/-- The standard icosahedron (edge length `2`). -/
def standardIcosahedron : Set E3 := convexHull ℝ icosahedronVertices

/-- `P` is a regular icosahedron: the image of the standard icosahedron under a dilation by a
positive factor followed by an affine isometry of `ℝ³`. -/
def IsRegularIcosahedron (P : Set E3) : Prop :=
  ∃ (f : E3 ≃ᵃⁱ[ℝ] E3) (r : ℝ), 0 < r ∧ P = (fun x => f (r • x)) '' standardIcosahedron

/-- Every convex polyhedron whose facets are equilateral triangles of a common side length `s`,
with exactly five facets at each vertex, is a regular icosahedron. -/
theorem main (P : Set E3) (hP : IsConvexPolyhedron P) (s : ℝ)
    (hface : ∀ F, IsFacet P F → IsEquilateralTriangle F s)
    (hdeg : ∀ v ∈ Set.extremePoints ℝ P, {F | IsFacet P F ∧ v ∈ F}.ncard = 5) :
    IsRegularIcosahedron P := by
  sorry

end OMA.S_mo_509005
