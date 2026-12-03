import OMAStatements.S_mo_11647

/-!
Finite sets and finite relations of naturals, and hence any finite graph on `0, ..., n-1`, are defined
by formulas whose only atoms are strict upper bounds by numerals (MathOverflow 11647).

The point is that `x = k` is expressible as `x < k + 1 ∧ ¬ x < k`. A finite set is the disjunction
of these equalities over its elements (the empty disjunction is `falsum`), and a finite relation is the
disjunction over its pairs of `x = a ∧ y = b`. For a graph on `Fin n`, the vertex set is `x < n` and the
edge relation is the finite relation of value pairs `(i, j)` with `R i j`.
-/

namespace Sol11647

open OMA.S_mo_11647

/-- The formula `v = k`, written as `v < k + 1 ∧ ¬ v < k`. -/
def eqF {V : Type} (v : V) (k : ℕ) : Formula V := .conj (.ltNum v (k + 1)) (.neg (.ltNum v k))

theorem eqF_holds {V : Type} (a : V → ℕ) (v : V) (k : ℕ) : (eqF v k).Holds a ↔ a v = k := by
  simp only [eqF, Formula.Holds]
  omega

/-- The disjunction of a list of formulas (`falsum` for the empty list). -/
def bigOr {V : Type} : List (Formula V) → Formula V
  | [] => .falsum
  | f :: l => .disj f (bigOr l)

theorem bigOr_holds {V : Type} (a : V → ℕ) :
    ∀ l : List (Formula V), (bigOr l).Holds a ↔ ∃ f ∈ l, f.Holds a
  | [] => by simp [bigOr, Formula.Holds]
  | f :: l => by simp [bigOr, Formula.Holds, bigOr_holds a l]

/-- Every finite set of naturals is defined by a formula in one variable. -/
theorem part1 (A : Finset ℕ) : ∃ p : Formula Unit, ∀ x, p.Holds (one x) ↔ x ∈ A := by
  refine ⟨bigOr (A.toList.map (eqF ())), fun x => ?_⟩
  rw [bigOr_holds]
  simp only [List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨f, ⟨k, hk, rfl⟩, hf⟩
    rw [eqF_holds] at hf
    have hx : x = k := hf
    rw [hx]
    exact hk
  · intro hx
    exact ⟨eqF () x, ⟨x, hx, rfl⟩, (eqF_holds _ _ _).mpr rfl⟩

/-- Every finite binary relation on the naturals is defined by a formula in two variables. -/
theorem part2 (E : Finset (ℕ × ℕ)) :
    ∃ q : Formula Bool, ∀ x y, q.Holds (two x y) ↔ (x, y) ∈ E := by
  refine ⟨bigOr (E.toList.map (fun e => .conj (eqF false e.1) (eqF true e.2))), fun x y => ?_⟩
  rw [bigOr_holds]
  simp only [List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨f, ⟨⟨a, b⟩, hab, rfl⟩, hf⟩
    simp only [Formula.Holds, eqF_holds] at hf
    obtain ⟨ha, hb⟩ := hf
    have hx : x = a := ha
    have hy : y = b := hb
    rw [hx, hy]
    exact hab
  · intro hxy
    refine ⟨_, ⟨(x, y), hxy, rfl⟩, ?_⟩
    simp only [Formula.Holds, eqF_holds]
    exact ⟨rfl, rfl⟩

end Sol11647

open Sol11647 in
theorem OMA.solution : type_of% @OMA.S_mo_11647.main := by
  refine ⟨part1, part2, fun n R => ?_⟩
  classical
  obtain ⟨q, hq⟩ := part2 (((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun ij => R ij.1 ij.2)).image (fun ij => (ij.1.val, ij.2.val)))
  refine ⟨.ltNum () n, q, fun x => Iff.rfl, fun i j => ?_⟩
  rw [hq]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, ha, hb⟩
    have h1 : a = i := Fin.ext ha
    have h2 : b = j := Fin.ext hb
    rw [← h1, ← h2]
    exact hab
  · intro h
    exact ⟨(i, j), h, rfl, rfl⟩
