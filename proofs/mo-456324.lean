import OMAStatements.S_mo_456324

/-!
# mo-456324: greedy disk packing in a triangle does not maximize the total perimeter

The triangle has vertices `(0,240)`, `(-161,0)`, `(161,0)`. Its legs have length `289`
(`161^2 + 240^2 = 289^2`), so the side normals `(0,1)` and `(-240,-161)/289`, `(240,-161)/289`
are rational. Write `dB`, `dR`, `dL` for the signed distances to the base and the two legs.

* `289 dL + 289 dR + 322 dB = 77280` everywhere (twice the area), so a disk of radius `s`
  inside the triangle has `900 s <= 77280`, i.e. `s <= ρ = 1288/15`, the inradius (`bound_zero`).
* A disk of radius `s` inside the triangle and outside the incircle has its centre in the inner
  triangle of `s`-admissible centres, at distance `>= ρ + s` from the incentre. On that inner
  triangle the squared distance to the incentre is a convex quadratic, at most its value at a
  base vertex, `(17 (ρ - s) / 8)^2`. The exact identity is
  `(17 u / 8)^2 - |z - c|^2 = 83521/57600 (ab + ac + bc) + 3179/19200 c^2`
  with `a, b, c >= 0` the slacks of the three side constraints and `u = ρ - s`.
  Hence `ρ + s <= 17 (ρ - s) / 8`, i.e. `s <= 9 ρ / 25 = 3864/125` (`bound_one`).
* So the greedy run is the incircle followed by the two base corner disks of radius `3864/125`
  (the second corner disk needs no extra analysis: the incircle alone already bounds it).
  Its radii sum to `1288/15 + 2 * 3864/125`, about `147.69`.
* The disks of radius `56` at `(-56,56)`, `(56,56)` and of radius `50` at `(0,148)` also fit,
  with radii summing to `162`.
-/

namespace Sol456324

open OMA.S_mo_456324

noncomputable section

/-- The vertices: apex, left base vertex, right base vertex. -/
def V : Fin 3 → P := ![(0, 240), (-161, 0), (161, 0)]

/-- Unit inward normals of the sides opposite the vertices. -/
def NN : Fin 3 → P := ![(0, 1), (-240/289, -161/289), (240/289, -161/289)]

/-- Offsets of the sides. -/
def HH : Fin 3 → ℝ := ![0, 38640/289, 38640/289]

/-- Greedy centres: incentre, left corner disk, right corner disk. -/
def pg : Fin 3 → P := ![(0, 1288/15), (-2576/25, 3864/125), (2576/25, 3864/125)]

/-- Greedy radii. -/
def rg : Fin 3 → ℝ := ![1288/15, 3864/125, 3864/125]

/-- Competing centres. -/
def qc : Fin 3 → P := ![(-56, 56), (56, 56), (0, 148)]

/-- Competing radii. -/
def tc : Fin 3 → ℝ := ![56, 56, 50]

lemma tri : triangle V NN HH := by
  intro i
  fin_cases i <;>
    refine ⟨by norm_num [dot, NN], by norm_num [dot, NN, V, HH], fun j hj => ?_⟩ <;>
    fin_cases j <;> simp_all [dot, NN, V, HH] <;> norm_num

/-- The three side constraints at a point, unfolded. -/
lemma sides (z : P) (s : ℝ) (hs : ∀ j, s ≤ dot (NN j) z + HH j) :
    s ≤ z.2 ∧ s ≤ -240/289 * z.1 - 161/289 * z.2 + 38640/289 ∧
      s ≤ 240/289 * z.1 - 161/289 * z.2 + 38640/289 := by
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  simp only [dot, NN, HH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- First greedy step: no disk in the triangle is larger than the incircle. -/
lemma bound_zero (z : P) (s : ℝ) (hs : ∀ j, s ≤ dot (NN j) z + HH j) : s ≤ 1288/15 := by
  obtain ⟨h0, h1, h2⟩ := sides z s hs
  linarith

/-- Later greedy steps: a disk in the triangle outside the incircle has radius at most `9ρ/25`. -/
lemma bound_one (z : P) (s : ℝ) (hs : ∀ j, s ≤ dot (NN j) z + HH j)
    (hd : (1288/15 + s)^2 ≤ dsq (0, 1288/15) z) : s ≤ 3864/125 := by
  have hρ := bound_zero z s hs
  obtain ⟨h0, h1, h2⟩ := sides z s hs
  obtain ⟨x, y⟩ := z
  simp only [dsq] at hd
  simp only at h0 h1 h2
  have ha : 0 ≤ 240/289 * x - 161/289 * y + 38640/289 - s := by linarith
  have hb : 0 ≤ -240/289 * x - 161/289 * y + 38640/289 - s := by linarith
  have hc : 0 ≤ y - s := by linarith
  have key : (1288/15 + s)^2 ≤ (17/8 * (1288/15 - s))^2 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc, sq_nonneg (y - s)]
  have hsum : 0 < 1288/15 + s + 17/8 * (1288/15 - s) := by linarith
  nlinarith

lemma greedy_packing : packing NN HH pg rg := by
  intro i
  fin_cases i <;>
    refine ⟨by norm_num [rg], fun j => by fin_cases j <;> norm_num [dot, NN, HH, pg, rg],
      fun j hj => ?_⟩ <;>
    fin_cases j <;> simp [Fin.lt_def] at hj ⊢ <;> norm_num [dsq, pg, rg, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

lemma greedy_max : ∀ i z s, fits NN HH pg rg i z s → s ≤ rg i := by
  intro i z s hf
  obtain ⟨-, hs, hprev⟩ := hf
  fin_cases i
  · simpa [rg] using bound_zero z s hs
  · have h := hprev 0 (by decide)
    simp only [rg, pg, Matrix.cons_val_zero] at h
    simpa [rg] using bound_one z s hs h
  · have h := hprev 0 (by decide)
    simp only [rg, pg, Matrix.cons_val_zero] at h
    simpa [rg] using bound_one z s hs h

lemma other_packing : packing NN HH qc tc := by
  intro i
  fin_cases i <;>
    refine ⟨by norm_num [tc], fun j => by fin_cases j <;> norm_num [dot, NN, HH, qc, tc],
      fun j hj => ?_⟩ <;>
    fin_cases j <;> simp [Fin.lt_def] at hj ⊢ <;> norm_num [dsq, qc, tc, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

end

end Sol456324

open Sol456324 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456324.main) := by
  intro H
  have h := H V NN HH tri 3 pg rg greedy_packing greedy_max qc tc other_packing
  simp only [Fin.sum_univ_three, rg, tc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  nlinarith [Real.pi_pos]
