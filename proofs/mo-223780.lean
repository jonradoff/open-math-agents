import OMAStatements.S_mo_223780

namespace MO223780Pf

open OMA.S_mo_223780

/-- Integer product of the numerators along a word. -/
def M (k : ℕ) (u : List (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ := (u.map (numerator k)).prod

/-- Residue mod 5 of `M k u`: the identity for the empty word, the tag of the first letter otherwise. -/
def T : List (Fin 3) → Matrix (Fin 2) (Fin 2) (ZMod 5)
  | [] => 1
  | a :: _ => !![1, 0; ((a.val : ℕ) : ZMod 5), 0]

lemma M_cons (k : ℕ) (a : Fin 3) (u : List (Fin 3)) :
    M k (a :: u) = numerator k a * M k u := by
  simp [M]

lemma num_mod (k : ℕ) (a : Fin 3) :
    (numerator k a).map (Int.castRingHom (ZMod 5)) = !![1, 0; ((a.val : ℕ) : ZMod 5), 0] := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  ext i j
  simp only [numerator, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_mul]
  fin_cases i <;> fin_cases j <;> simp [tag, h5]

lemma M_mod (k : ℕ) : ∀ u : List (Fin 3), (M k u).map (Int.castRingHom (ZMod 5)) = T u
  | [] => by simp [M, T]
  | a :: u => by
    rw [M_cons, Matrix.map_mul, num_mod, M_mod k u]
    cases u with
    | nil => simp [T]
    | cons b w => simp [T]

lemma key (k : ℕ) (u v : List (Fin 3)) (c : ℚ)
    (h : (M k u).map (Int.castRingHom ℚ) = c • (M k v).map (Int.castRingHom ℚ)) : T u = T v := by
  have hij : ∀ i j, ((M k u i j : ℤ) : ℚ) = c * ((M k v i j : ℤ) : ℚ) := by
    intro i j
    have := congrFun (congrFun h i) j
    simpa using this
  have hz : ∀ i j, M k v 0 0 * M k u i j = M k u 0 0 * M k v i j := by
    intro i j
    have h1 := hij i j
    have h0 := hij 0 0
    have : ((M k v 0 0 * M k u i j : ℤ) : ℚ) = ((M k u 0 0 * M k v i j : ℤ) : ℚ) := by
      push_cast
      rw [h1, h0]
      ring
    exact_mod_cast this
  have hT : ∀ (w : List (Fin 3)) (i j : Fin 2), ((M k w i j : ℤ) : ZMod 5) = T w i j := by
    intro w i j
    rw [← M_mod k w]
    simp
  have h00 : ∀ w : List (Fin 3), T w 0 0 = 1 := by
    intro w
    cases w <;> simp [T]
  ext i j
  have := congrArg (Int.cast : ℤ → ZMod 5) (hz i j)
  push_cast at this
  simp only [hT, h00, one_mul] at this
  exact this

lemma T_nil_ne_cons (b : Fin 3) (w : List (Fin 3)) : T [] ≠ T (b :: w) := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp [T] at this
  exact absurd this (by decide)

lemma T_cons_head {a b : Fin 3} {u v : List (Fin 3)} (h : T (a :: u) = T (b :: v)) : a = b := by
  have := congrFun (congrFun h 1) 0
  simp [T] at this
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert this; decide)

lemma det_num (k : ℕ) (hk : 0 < k) (a : Fin 3) : (numerator k a).det ≠ 0 := by
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  rw [Matrix.det_fin_two]
  fin_cases a <;> simp [numerator, C, tag] <;> intro h <;> nlinarith

lemma det_numQ (k : ℕ) (hk : 0 < k) (a : Fin 3) :
    ((numerator k a).map (Int.castRingHom ℚ)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simpa using det_num k hk a

lemma free_aux (k : ℕ) (hk : 0 < k) : ∀ (u v : List (Fin 3)) (c : ℚ),
    (M k u).map (Int.castRingHom ℚ) = c • (M k v).map (Int.castRingHom ℚ) → u = v
  | [], [], _, _ => rfl
  | [], b :: w, c, h => absurd (key k [] (b :: w) c h) (T_nil_ne_cons b w)
  | a :: w, [], c, h => absurd (key k (a :: w) [] c h).symm (T_nil_ne_cons a w)
  | a :: u, b :: v, c, h => by
    have hab : a = b := T_cons_head (key k _ _ c h)
    subst hab
    rw [M_cons, M_cons, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_smul] at h
    have hu : IsUnit ((numerator k a).map (Int.castRingHom ℚ)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_numQ k hk a))
    have h' := hu.mul_left_cancel h
    rw [free_aux k hk u v c h']

lemma approx_eq (k : ℕ) (i : Fin 3) :
    approxMat k i = (500 * (k : ℚ))⁻¹ • (numerator k i).map (Int.castRingHom ℚ) := by
  ext a b
  simp [approxMat, div_eq_mul_inv, mul_comm]

lemma prod_approx (k : ℕ) : ∀ u : List (Fin 3),
    (u.map (approxMat k)).prod = ((500 * (k : ℚ))⁻¹) ^ u.length • (M k u).map (Int.castRingHom ℚ)
  | [] => by simp [M]
  | a :: u => by
    rw [List.map_cons, List.prod_cons, prod_approx k u, approx_eq, M_cons, Matrix.map_mul,
      smul_mul_smul_comm, List.length_cons, pow_succ, mul_comm ((500 * (k : ℚ))⁻¹)]

lemma approx_sub (k : ℕ) (hk : 0 < k) (i : Fin 3) (a b : Fin 2) :
    approxMat k i a b - fern i a b = (tag i a b : ℚ) / (500 * k) := by
  have hk' : (k : ℚ) ≠ 0 := by positivity
  simp only [approxMat, fern, numerator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

lemma tag_abs (i : Fin 3) (a b : Fin 2) : |(tag i a b : ℚ)| ≤ 2 := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [tag]

end MO223780Pf

open OMA.S_mo_223780 MO223780Pf in
theorem OMA.solution : type_of% @OMA.S_mo_223780.main := by
  intro ε hε
  have hkpos : 0 < ⌈ε⁻¹⌉₊ + 1 := Nat.succ_pos _
  refine ⟨⌈ε⁻¹⌉₊ + 1, hkpos, ?_, ?_, ?_⟩
  · intro i a b
    have hkq : (0 : ℚ) < ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℚ) := by positivity
    have hk : ε⁻¹ < ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℚ) := by
      have := Nat.le_ceil ε⁻¹
      push_cast
      linarith
    have h1 : 1 < ε * ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℚ) := by
      calc (1 : ℚ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
        _ < ε * ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℚ) := mul_lt_mul_of_pos_left hk hε
    have h500 : (0 : ℚ) < 500 * ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℚ) := by positivity
    rw [approx_sub _ hkpos, abs_div, abs_of_pos h500, div_lt_iff₀ h500]
    have := tag_abs i a b
    nlinarith
  · intro i
    rw [approx_eq, Matrix.det_smul]
    have hkq : (0 : ℚ) < ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℚ) := by positivity
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by positivity))) (det_numQ _ hkpos i)
  · intro u v c _ h
    rw [prod_approx, prod_approx] at h
    have hkq : (0 : ℚ) < ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℚ) := by positivity
    have hs : (500 * (((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℚ)))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have h2 := congrArg (fun X => ((500 * (((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℚ)))⁻¹ ^ u.length)⁻¹ • X) h
    simp only [smul_smul] at h2
    rw [inv_mul_cancel₀ (pow_ne_zero _ hs), one_smul] at h2
    exact free_aux _ hkpos u v _ h2
