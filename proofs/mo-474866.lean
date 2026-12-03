import OMAStatements.S_mo_474866

open Matrix
open scoped Matrix.Norms.Operator

namespace OMA.P474866

open OMA.S_mo_474866

/-- A real multiple of a symmetric block is symmetric. -/
def csm {n : ℕ} (c : ℝ) (a : Coeff n) : Coeff n :=
  ⟨c • a.val, fun i j => by rw [Matrix.smul_apply, Matrix.smul_apply, a.2 i j]⟩

/-- The zero symmetric block. -/
def czero (n : ℕ) : Coeff n := ⟨0, fun _ _ => rfl⟩

theorem lower_csm {n : ℕ} (c : ℝ) (a : Coeff n) : lower (csm c a) = c • lower a := by
  simp [lower, csm, fromBlocks_smul]

theorem upper_csm {n : ℕ} (c : ℝ) (b : Coeff n) : upper (csm c b) = c • upper b := by
  simp [upper, csm, fromBlocks_smul]

theorem lower_czero (n : ℕ) : lower (czero n) = 0 := by
  simp [lower, czero]

theorem upper_czero (n : ℕ) : upper (czero n) = 0 := by
  simp [upper, czero]

/-- Split one pair `(a, b)` into `N` pure lower factors `(a / N, 0)` followed by `N` pure upper
factors `(0, b / N)`. -/
noncomputable def refine1 {n : ℕ} (N : ℕ) (p : Pair n) : List (Pair n) :=
  List.replicate N (csm (1 / (N : ℝ)) p.1, czero n) ++
    List.replicate N (czero n, csm (1 / (N : ℝ)) p.2)

theorem word_append {n : ℕ} (h : ℝ) (L M : List (Pair n)) :
    word h (L ++ M) = word h L * word h M := by
  simp [word, List.map_append, List.prod_append]

theorem word_replicate {n : ℕ} (h : ℝ) (N : ℕ) (q : Pair n) :
    word h (List.replicate N q) =
      (NormedSpace.exp (h • lower q.1) * NormedSpace.exp (h • upper q.2)) ^ N := by
  simp [word, List.map_replicate, List.prod_replicate]

theorem word_flatMap {n : ℕ} (h : ℝ) (f : Pair n → List (Pair n)) (L : List (Pair n)) :
    word h (L.flatMap f) = (L.map fun p => word h (f p)).prod := by
  induction L with
  | nil => simp [word]
  | cons p L ih => rw [List.flatMap_cons, word_append, ih, List.map_cons, List.prod_cons]

theorem nsmul_cancel {n : ℕ} (h : ℝ) (N : ℕ) (hN : 0 < N) (X : Big n) :
    N • (h • ((1 / (N : ℝ)) • X)) = h • X := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 1
  field_simp

theorem word_refine1 {n : ℕ} (h : ℝ) (N : ℕ) (hN : 0 < N) (p : Pair n) :
    word h (refine1 N p) =
      NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2) := by
  rw [refine1, word_append, word_replicate, word_replicate]
  simp only [lower_czero, upper_czero, smul_zero, NormedSpace.exp_zero, mul_one, one_mul]
  rw [← Matrix.exp_nsmul, ← Matrix.exp_nsmul, lower_csm, upper_csm,
    nsmul_cancel h N hN, nsmul_cancel h N hN]

/-- How many pieces each pair is cut into, so that every piece has norm below `ε`. -/
noncomputable def cnt {n : ℕ} (ε : ℝ) (p : Pair n) : ℕ :=
  Nat.ceil ((‖lower p.1‖ + ‖upper p.2‖) / ε) + 1

theorem small {n : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Pair n) {x : ℝ}
    (hx : x ≤ ‖lower p.1‖ + ‖upper p.2‖) : ‖(1 / (cnt ε p : ℝ))‖ * x < ε := by
  unfold cnt
  set S := ‖lower p.1‖ + ‖upper p.2‖
  have h1 : S / ε ≤ Nat.ceil (S / ε) := Nat.le_ceil _
  have h2 : S ≤ Nat.ceil (S / ε) * ε := by rwa [div_le_iff₀ hε] at h1
  have hNpos : (0 : ℝ) < ((Nat.ceil (S / ε) + 1 : ℕ) : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_div, inv_mul_lt_iff₀ hNpos]
  push_cast
  nlinarith

end OMA.P474866

open OMA.S_mo_474866 OMA.P474866 in
theorem OMA.solution : type_of% @OMA.S_mo_474866.main := by
  intro n _ A B C h _ _ L hf ε hε
  refine ⟨L.flatMap (fun p => refine1 (cnt ε p) p), ?_, ?_⟩
  · have key : ∀ p : Pair n, word h (refine1 (cnt ε p) p) =
        NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2) :=
      fun p => word_refine1 h _ (Nat.succ_pos _) p
    rw [word_flatMap, ← hf]
    simp only [key]
    rfl
  · intro q hq
    rw [List.mem_flatMap] at hq
    obtain ⟨p, _, hq⟩ := hq
    simp only [refine1, List.mem_append, List.mem_replicate] at hq
    have hl : ‖lower p.1‖ ≤ ‖lower p.1‖ + ‖upper p.2‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hu : ‖upper p.2‖ ≤ ‖lower p.1‖ + ‖upper p.2‖ := le_add_of_nonneg_left (norm_nonneg _)
    rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨?_, ?_⟩
      · rw [lower_csm]
        exact lt_of_le_of_lt (norm_smul_le _ _) (small hε p hl)
      · rw [upper_czero, norm_zero]
        exact hε
    · refine ⟨?_, ?_⟩
      · rw [lower_czero, norm_zero]
        exact hε
      · rw [upper_csm]
        exact lt_of_le_of_lt (norm_smul_le _ _) (small hε p hu)
