import OMAStatements.S_mo_22697

namespace OMA.S_mo_22697.Pf

open scoped NNReal
open Finset

theorem latticeNorm_single {d : ℕ} (i0 : Fin d) (j : ℤ) :
    latticeNorm (Pi.single i0 j : Fin d → ℤ) = j.natAbs := by
  unfold latticeNorm
  rw [Finset.sum_eq_single i0]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ i0) h

/-- Finite pieces of the convolution along the first axis. -/
theorem key {d : ℕ} (hd : 0 < d) (g : ℝ≥0 → ℝ) (K : ℝ) (hg : ∀ t, 0 < g t)
    (hS : ∀ x y : Fin d → ℤ, Summable (fun z => g (latticeNorm (x-z)) * g (latticeNorm (z-y))))
    (hK : ∀ x y : Fin d → ℤ, (∑' z, g (latticeNorm (x-z)) * g (latticeNorm (z-y))) ≤
      K * g (latticeNorm (x-y)))
    (a b : ℕ) (S : Finset ℕ) :
    ∑ j ∈ S, g ((((a : ℤ) - j).natAbs : ℕ) : ℝ≥0) * g ((((j : ℤ) - b).natAbs : ℕ) : ℝ≥0) ≤
      K * g ((((a : ℤ) - b).natAbs : ℕ) : ℝ≥0) := by
  let i0 : Fin d := ⟨0, hd⟩
  let pt : ℕ → (Fin d → ℤ) := fun j => Pi.single i0 (j : ℤ)
  have hpt : Function.Injective pt := by
    intro j k h
    have h2 := congrFun h i0
    simp only [pt, Pi.single_eq_same] at h2
    exact_mod_cast h2
  have hsub : ∀ u v : ℕ, pt u - pt v = Pi.single i0 ((u : ℤ) - v) := by
    intro u v
    simp only [pt, Pi.single_sub]
  have e1 : ∑ j ∈ S, g ((((a : ℤ) - j).natAbs : ℕ) : ℝ≥0) * g ((((j : ℤ) - b).natAbs : ℕ) : ℝ≥0)
      = ∑ z ∈ S.image pt, g (latticeNorm (pt a - z)) * g (latticeNorm (z - pt b)) := by
    rw [Finset.sum_image (fun x _ y _ h => hpt h)]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsub, hsub, latticeNorm_single, latticeNorm_single]
  rw [e1]
  calc ∑ z ∈ S.image pt, g (latticeNorm (pt a - z)) * g (latticeNorm (z - pt b))
      ≤ ∑' z, g (latticeNorm (pt a - z)) * g (latticeNorm (z - pt b)) :=
        Summable.sum_le_tsum _ (fun z _ => (mul_pos (hg _) (hg _)).le) (hS (pt a) (pt b))
    _ ≤ K * g (latticeNorm (pt a - pt b)) := hK _ _
    _ = K * g ((((a : ℤ) - b).natAbs : ℕ) : ℝ≥0) := by rw [hsub, latticeNorm_single]

/-- The Catalan lower bound from the quadratic recursion. -/
theorem catalan_bound (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ n, 0 < a n)
    (hrec : ∀ k : ℕ, ∑ i ∈ range (k + 1), a i * a (k - i) ≤ c * a (k + 1)) :
    ∀ n : ℕ, (catalan n : ℝ) * a 0 ^ (n + 1) / c ^ n ≤ a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | k
    · simp [catalan_zero]
    · have hL : ∀ i ∈ range (k + 1), (catalan i : ℝ) * a 0 ^ (i + 1) / c ^ i *
          ((catalan (k - i) : ℝ) * a 0 ^ (k - i + 1) / c ^ (k - i)) ≤ a i * a (k - i) := by
        intro i hi
        rw [Finset.mem_range] at hi
        apply mul_le_mul (ih i (by omega)) (ih (k - i) (by omega))
        · apply div_nonneg
          · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (ha 0).le _)
          · exact pow_nonneg hc.le _
        · exact (ha i).le
      have hE : ∀ i ∈ range (k + 1), (catalan i : ℝ) * a 0 ^ (i + 1) / c ^ i *
          ((catalan (k - i) : ℝ) * a 0 ^ (k - i + 1) / c ^ (k - i)) =
          ((catalan i : ℝ) * (catalan (k - i) : ℝ)) * (a 0 ^ (k + 2) / c ^ k) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 : a 0 ^ (k + 2) = a 0 ^ (i + 1) * a 0 ^ (k - i + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have h2 : c ^ k = c ^ i * c ^ (k - i) := by
          rw [← pow_add]
          congr 1
          omega
        rw [h1, h2]
        have hci : c ^ i ≠ 0 := pow_ne_zero _ hc.ne'
        have hcki : c ^ (k - i) ≠ 0 := pow_ne_zero _ hc.ne'
        field_simp
      have hsum : (catalan (k + 1) : ℝ) * (a 0 ^ (k + 2) / c ^ k) ≤ c * a (k + 1) := by
        have hcat : (catalan (k + 1) : ℝ) =
            ∑ i ∈ range (k + 1), (catalan i : ℝ) * (catalan (k - i) : ℝ) := by
          rw [catalan_succ]
          push_cast
          rw [Fin.sum_univ_eq_sum_range (fun i => (catalan i : ℝ) * (catalan (k - i) : ℝ))]
        rw [hcat, Finset.sum_mul, ← Finset.sum_congr rfl hE]
        exact le_trans (Finset.sum_le_sum hL) (hrec k)
      have hpos : 0 < c ^ (k + 1) := pow_pos hc _
      rw [div_le_iff₀ hpos]
      have hck : 0 < c ^ k := pow_pos hc _
      have e : (catalan (k + 1) : ℝ) * a 0 ^ (k + 1 + 1) =
          (catalan (k + 1) : ℝ) * (a 0 ^ (k + 2) / c ^ k) * c ^ k := by
        field_simp
      have e2 : a (k + 1) * c ^ (k + 1) = c * a (k + 1) * c ^ k := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_right hsum hck.le

theorem main_proof : type_of% @OMA.S_mo_22697.main := by
  intro d hd g K hg hK0 _ hS hK
  have k := key hd g K hg hS hK
  have c1 : 2 * g 0 < K := by
    have h := k 0 1 (Finset.range 3)
    simp [Finset.sum_range_succ] at h
    have h2 := mul_pos (hg 2) (hg 1)
    have h1 := hg 1
    nlinarith
  refine ⟨c1, ?_, ?_⟩
  · intro n
    have h := k 0 (n + 1) {1}
    simp only [Finset.sum_singleton] at h
    have e1 : (((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)).natAbs = 1 := by norm_num
    have e2 : (((1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)).natAbs = n := by omega
    have e3 : (((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
    rw [e1, e2, e3, Nat.cast_one] at h
    rw [div_le_div_iff₀ hK0 (hg _)]
    linarith
  · -- the quadratic recursion
    have hrec : ∀ m : ℕ, ∑ i ∈ range (m + 1), g ((i + 1 : ℕ) : ℝ≥0) * g ((m - i + 1 : ℕ) : ℝ≥0) ≤
        (K - 2 * g 0) * g ((m + 1 + 1 : ℕ) : ℝ≥0) := by
      intro m
      have h := k 0 (m + 2) (Finset.range (m + 3))
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h
      have e : ∀ i ∈ range (m + 1),
          g (((((0 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)).natAbs : ℕ) : ℝ≥0) *
            g ((((((i + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ)).natAbs : ℕ) : ℝ≥0)) =
          g ((i + 1 : ℕ) : ℝ≥0) * g ((m - i + 1 : ℕ) : ℝ≥0) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have e1 : (((0 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)).natAbs = i + 1 := by omega
        have e2 : (((i + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ)).natAbs = m - i + 1 := by omega
        rw [e1, e2]
      rw [Finset.sum_congr rfl e] at h
      have e3 : (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)).natAbs = 0 := by norm_num
      have e4 : (((0 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ)).natAbs = m + 2 := by omega
      have e5 : (((m + 2 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ)).natAbs = 0 := by simp
      rw [e3, e4, e5] at h
      simp only [Nat.cast_zero] at h
      have e7 : ((m + 1 + 1 : ℕ) : ℝ≥0) = ((m + 2 : ℕ) : ℝ≥0) := rfl
      rw [e7]
      linarith
    have hc : 0 < K - 2 * g 0 := by linarith
    have hb := catalan_bound (fun i => g ((i + 1 : ℕ) : ℝ≥0)) (K - 2 * g 0) hc
      (fun i => hg _) (fun m => hrec m)
    intro n
    have := hb n
    simp only [zero_add, Nat.cast_one] at this
    exact this

end OMA.S_mo_22697.Pf

theorem OMA.solution : type_of% @OMA.S_mo_22697.main := OMA.S_mo_22697.Pf.main_proof
