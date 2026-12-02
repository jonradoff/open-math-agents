import OMAStatements.S_mo_355416

namespace Sol355416

open OMA.S_mo_355416 Finset

/-- Kronecker delta as a real number. -/
def dl {M : ℕ} (i k : Fin M) : ℝ := if i = k then 1 else 0

/-- The point `e_i ⊕ e_j` of `ℓ¹(Fin M ⊕ Fin M)` for `x = (i, j)`. -/
def pt (M : ℕ) (x : Fin M × Fin M) : Fin M ⊕ Fin M → ℝ :=
  Sum.elim (fun k => if k = x.1 then 1 else 0) (fun l => if l = x.2 then 1 else 0)

/-- The vector `e_{a+1} - e_0` of `ℝ^{M+1}`. -/
def fv {M : ℕ} (a : Fin M) (k : Fin (M+1)) : ℝ :=
  (if k = a.succ then 1 else 0) - (if k = 0 then 1 else 0)

/-- The tensor `(e_{a+1} - e_0) ⊗ (e_{b+1} - e_0)`. -/
def vec {M : ℕ} (q : Fin M × Fin M) (x : Fin (M+1) × Fin (M+1)) : ℝ := fv q.1 x.1 * fv q.2 x.2

theorem vec_apply {M : ℕ} (a b : Fin M) (k l : Fin (M+1)) : vec (a, b) (k, l) = fv a k * fv b l :=
  rfl

theorem sum_fv {M : ℕ} (a : Fin M) : ∑ k, fv a k = 0 := by
  simp only [fv, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]

theorem sum_dl_mul {M : ℕ} (i : Fin M) (g : Fin M → ℝ) : ∑ k, dl i k * g k = g i := by
  simp only [dl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem sum_abs_sub_ind {M : ℕ} (i i' : Fin M) :
    ∑ k, |(if k = i then (1 : ℝ) else 0) - (if k = i' then 1 else 0)| =
      if i = i' then 0 else 2 := by
  by_cases h : i = i'
  · subst h
    simp
  · rw [if_neg h]
    have e : ∀ k, |(if k = i then (1 : ℝ) else 0) - (if k = i' then 1 else 0)| =
        (if k = i then 1 else 0) + (if k = i' then 1 else 0) := by
      intro k
      by_cases h1 : k = i <;> by_cases h2 : k = i' <;> simp_all
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num

theorem normOne_pt (M : ℕ) (x : Fin M × Fin M) : normOne (pt M x) = 2 := by
  unfold normOne pt
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, apply_ite (abs : ℝ → ℝ), abs_one, abs_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

theorem normOne_sub (M : ℕ) (x y : Fin M × Fin M) :
    normOne (pt M x - pt M y) = (if x.1 = y.1 then 0 else 2) + (if x.2 = y.2 then 0 else 2) := by
  unfold normOne
  rw [Fintype.sum_sum_type]
  simp only [Pi.sub_apply, pt, Sum.elim_inl, Sum.elim_inr]
  rw [sum_abs_sub_ind, sum_abs_sub_ind]

theorem gram_pt (M : ℕ) (i j k l : Fin M) :
    gram (pt M) (i, j) (k, l) = -4 + 6 * dl i k + 6 * dl j l - 4 * (dl i k * dl j l) := by
  unfold gram
  rw [normOne_pt, normOne_pt, normOne_sub]
  unfold dl
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2] <;> norm_num

theorem pt_injective (M : ℕ) : Function.Injective (pt M) := by
  intro x y h
  have h1 : x.1 = y.1 := by
    by_contra hne
    have e := congrFun h (Sum.inl x.1)
    simp [pt, hne] at e
  have h2 : x.2 = y.2 := by
    by_contra hne
    have e := congrFun h (Sum.inr x.2)
    simp [pt, hne] at e
  exact Prod.ext h1 h2

/-- Each tensor is an eigenvector of the quasi-Gram matrix with eigenvalue `-4`. -/
theorem eigen (N : ℕ) (q : Fin N × Fin N) (x : Fin (N+1) × Fin (N+1)) :
    ∑ y, gram (pt (N+1)) x y * vec q y = -4 * vec q x := by
  obtain ⟨a, b⟩ := q
  obtain ⟨i, j⟩ := x
  rw [Fintype.sum_prod_type]
  have inner : ∀ k, ∑ l, gram (pt (N+1)) (i, j) (k, l) * vec (a, b) (k, l) =
      (6 - 4 * dl i k) * fv a k * fv b j := by
    intro k
    have e : ∀ l, gram (pt (N+1)) (i, j) (k, l) * vec (a, b) (k, l) =
        ((-4 + 6 * dl i k) * fv a k) * fv b l + ((6 - 4 * dl i k) * fv a k) * (dl j l * fv b l) := by
      intro l
      rw [gram_pt, vec_apply]
      ring
    rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_fv, sum_dl_mul]
    ring
  rw [Finset.sum_congr rfl (fun k _ => inner k)]
  have e2 : ∀ k, (6 - 4 * dl i k) * fv a k * fv b j =
      (6 * fv b j) * fv a k - (4 * fv b j) * (dl i k * fv a k) := by
    intro k
    ring
  rw [Finset.sum_congr rfl (fun k _ => e2 k), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_fv, sum_dl_mul, vec_apply]
  ring

/-- The tensors are linearly independent: at the points `(a'+1, b'+1)` they form the identity. -/
theorem vec_li (N : ℕ) : LinearIndependent ℝ (vec (M := N)) := by
  let φ : ((Fin (N+1) × Fin (N+1)) → ℝ) →ₗ[ℝ] ((Fin N × Fin N) → ℝ) :=
    LinearMap.funLeft ℝ ℝ (fun q : Fin N × Fin N => (q.1.succ, q.2.succ))
  apply LinearIndependent.of_comp φ
  have h : φ ∘ vec = fun q => Pi.single q 1 := by
    funext q q'
    obtain ⟨a, b⟩ := q
    obtain ⟨a', b'⟩ := q'
    simp only [Function.comp_apply, φ, LinearMap.funLeft_apply, vec_apply, fv, Fin.succ_inj,
      Fin.succ_ne_zero, if_false, sub_zero, Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : a' = a <;> by_cases h2 : b' = b <;> simp [h1, h2]
  rw [h]
  exact Pi.linearIndependent_single_one _ ℝ

end Sol355416

open Sol355416 OMA.S_mo_355416 in
theorem OMA.solution : type_of% @OMA.S_mo_355416.main := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨Fin (N+1) × Fin (N+1), Fin N × Fin N, Fin (N+1) ⊕ Fin (N+1), inferInstance,
    inferInstance, inferInstance, ?_⟩
  unfold Realizes
  refine ⟨pt (N+1), pt_injective (N+1), Fintype.card_pos, vec, vec_li N,
    fun q => ⟨-4, by norm_num, fun x => eigen N q x⟩, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h2 : 2 < (N : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_le_mul_of_nonneg_left h2.le hN0]
