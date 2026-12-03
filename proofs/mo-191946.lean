import OMAStatements.S_mo_191946

/-!
A Springer fibre meeting a Schubert cell in two crossing planes.

Witness: `n = 4`, `Y = E₁₂`, `w = (1, 3, 0, 2)`. The chart has three free slots
`a = (0,0)`, `b = (0,1)`, `c = (2,1)` and the intersection is `{a * c = 0}`.
If polynomial maps `f`, `g` made it an affine space, the coordinates `g_a`, `g_c` of the
parametrisation would satisfy `g_a * g_c = 0` as polynomials, so one of them vanishes,
yet both coordinates take the value `1` on the intersection.
-/

namespace OMA.S_mo_191946.Pf

open OMA.S_mo_191946

/-- The permutation sending `0, 1, 2, 3` to `1, 3, 0, 2`. -/
def wP : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv := by decide
  right_inv := by decide

/-- The nilpotent operator `E₁₂`. -/
def Y4 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

def sa : FreeSlot wP := ⟨(0, 0), by decide⟩
def sb : FreeSlot wP := ⟨(0, 1), by decide⟩
def sc : FreeSlot wP := ⟨(2, 1), by decide⟩

lemma M_eq (x : FreeSlot wP → ℂ) :
    echelonMatrix wP x = !![x sa, x sb, 1, 0; 1, 0, 0, 0; 0, x sc, 0, 1; 0, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [echelonMatrix, wP, sa, sb, sc]

lemma Y4_upper : StrictlyUpper Y4 := by
  intro i j hij
  revert hij
  fin_cases i <;> fin_cases j <;> simp [Y4]

/-- Membership in the intersection is the single equation `a * c = 0`. -/
lemma mem_iff (x : FreeSlot wP → ℂ) :
    x ∈ springerIntersection Y4 wP ↔ x sa * x sc = 0 := by
  constructor
  · rintro ⟨U, hU, h⟩
    rw [M_eq] at h
    have h11 := congrFun (congrFun h 1) 1
    have h01 := congrFun (congrFun h 0) 1
    have u11 : U 1 1 = 0 := hU 1 1 le_rfl
    have u21 : U 2 1 = 0 := hU 2 1 (by decide)
    have u31 : U 3 1 = 0 := hU 3 1 (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four, Y4, u11, u21, u31] at h11 h01
    rw [h11]
    rcases h01 with h0 | h0 <;> simp [h0]
  · intro hx
    refine ⟨!![0, x sc, 0, 1; 0, 0, 0, 0; 0, 0, 0, -x sa; 0, 0, 0, 0], ?_, ?_⟩
    · intro i j hij
      revert hij
      fin_cases i <;> fin_cases j <;> simp
    · rw [M_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Y4, hx]

end OMA.S_mo_191946.Pf

open OMA.S_mo_191946 OMA.S_mo_191946.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_191946.main := by
  classical
  refine ⟨4, Y4, wP, Y4_upper, ⟨0, (mem_iff 0).2 (by simp)⟩, ?_⟩
  rintro ⟨d, f, g, h1, h2⟩
  have hprod : g sa * g sc = 0 := by
    apply MvPolynomial.funext
    intro y
    have hy := (mem_iff _).1 (h2 y).1
    simpa using hy
  have hne : sa ≠ sc := by
    intro h
    have hv := congrArg Subtype.val h
    simp [sa, sc] at hv
  rcases mul_eq_zero.1 hprod with hg | hg
  · let p : FreeSlot wP → ℂ := fun s => if s = sa then 1 else 0
    have hp : p ∈ springerIntersection Y4 wP := (mem_iff p).2 (by simp [p, hne.symm])
    have h := congrFun (h1 p hp) sa
    simp [hg, p] at h
  · let q : FreeSlot wP → ℂ := fun s => if s = sc then 1 else 0
    have hq : q ∈ springerIntersection Y4 wP := (mem_iff q).2 (by simp [q, hne])
    have h := congrFun (h1 q hq) sc
    simp [hg, q] at h
