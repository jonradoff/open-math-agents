import OMAStatements.S_mo_261006

namespace Sol261006

open Matrix OMA.S_mo_261006

variable {n : ℕ}

/-- Diagonal weights of a symplectic test matrix with pairwise distinct entries. -/
noncomputable def lam (n : ℕ) : Fin n ⊕ Fin n → ℂ
  | Sum.inl i => ((i : ℕ) : ℂ) + 2
  | Sum.inr i => (((i : ℕ) : ℂ) + 2)⁻¹

lemma cast_add_two_ne_zero (i : ℕ) : ((i : ℂ) + 2) ≠ 0 := by
  have h : ((i + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa using h

lemma prod_ne_one (i j : ℕ) : ((i : ℂ) + 2) * ((j : ℂ) + 2) ≠ 1 := by
  intro h
  have h3 : ((i + 2) * (j + 2) : ℕ) = 1 := by exact_mod_cast h
  have h4 : 4 ≤ (i + 2) * (j + 2) := Nat.mul_le_mul (show 2 ≤ i + 2 by omega) (show 2 ≤ j + 2 by omega)
  omega

lemma lam_injective : Function.Injective (lam n) := by
  intro p q h
  rcases p with i | i <;> rcases q with j | j <;> simp only [lam] at h
  · have h' : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := add_right_cancel h
    have : (i : ℕ) = j := by exact_mod_cast h'
    rw [Fin.ext this]
  · exfalso
    apply prod_ne_one (i : ℕ) (j : ℕ)
    rw [h, inv_mul_cancel₀ (cast_add_two_ne_zero _)]
  · exfalso
    apply prod_ne_one (j : ℕ) (i : ℕ)
    rw [← h, inv_mul_cancel₀ (cast_add_two_ne_zero _)]
  · have h' : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := add_right_cancel (inv_inj.mp h)
    have : (i : ℕ) = j := by exact_mod_cast h'
    rw [Fin.ext this]

lemma diag_mem : diagonal (lam n) ∈ symplecticGroup (Fin n) ℂ := by
  rw [SymplecticGroup.mem_iff, diagonal_transpose]
  ext p q
  rw [mul_diagonal, diagonal_mul]
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [J, lam, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, Matrix.neg_apply,
      Matrix.one_apply] <;>
    split_ifs with hij <;> (try subst hij) <;>
    first
    | (simp; done)
    | (have := cast_add_two_ne_zero ((i : Fin n) : ℕ); simp; field_simp; done)
    | (have := cast_add_two_ne_zero ((i : Fin n) : ℕ); simp; field_simp; ring)

lemma U_mem : fromBlocks 1 (of fun (_ : Fin n) (_ : Fin n) => (1 : ℂ)) 0 1 ∈
    symplecticGroup (Fin n) ℂ := by
  rw [SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  ext i j
  simp

lemma central_sq (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (hM : M ∈ symplecticGroup (Fin n) ℂ)
    (hc : ∀ g ∈ symplecticGroup (Fin n) ℂ, M * g = g * M) (i0 : Fin n) : M * M = 1 := by
  have hΛ := hc _ diag_mem
  have hoff : ∀ p q, p ≠ q → M p q = 0 := by
    intro p q hpq
    have h1 := congrFun (congrFun hΛ p) q
    rw [mul_diagonal, diagonal_mul] at h1
    have hne : lam n q - lam n p ≠ 0 :=
      sub_ne_zero.mpr (fun h => hpq (lam_injective h).symm)
    have h2 : M p q * (lam n q - lam n p) = 0 := by
      rw [mul_sub, h1]; ring
    exact (mul_eq_zero.mp h2).resolve_right hne
  have hdiag : M = diagonal (fun p => M p p) := by
    ext p q
    by_cases h : p = q
    · subst h; simp
    · rw [diagonal_apply_ne _ h, hoff p q h]
  have hU := hc _ U_mem
  have heq : ∀ i j : Fin n, M (Sum.inl i) (Sum.inl i) = M (Sum.inr j) (Sum.inr j) := by
    intro i j
    have h1 := congrFun (congrFun hU (Sum.inl i)) (Sum.inr j)
    rw [hdiag, diagonal_mul, mul_diagonal] at h1
    simpa using h1
  have hall : ∀ p, M p p = M (Sum.inr i0) (Sum.inr i0) := by
    rintro (i | j)
    · exact heq i i0
    · rw [← heq i0 j, heq i0 i0]
  have hMc : M = diagonal (fun _ => M (Sum.inr i0) (Sum.inr i0)) := by
    conv_lhs => rw [hdiag]
    congr 1
    funext p
    exact hall p
  have hmem := SymplecticGroup.mem_iff.mp hM
  have hcc : M (Sum.inr i0) (Sum.inr i0) * M (Sum.inr i0) (Sum.inr i0) = 1 := by
    have h1 := congrFun (congrFun hmem (Sum.inr i0)) (Sum.inl i0)
    rw [hMc, diagonal_transpose, mul_diagonal, diagonal_mul] at h1
    simpa [J] using h1
  rw [hMc, diagonal_mul_diagonal, hcc]
  rfl

lemma scalarI_mem : (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) ∈ Herm n := by
  change (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ))ᴴ * J (Fin n) ℂ *
    (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) = J (Fin n) ℂ
  rw [conjTranspose_smul, conjTranspose_one, smul_mul_assoc, one_mul, smul_mul_assoc,
    mul_smul_comm, mul_one, smul_smul]
  simp

theorem main_proof : ∀ n : ℕ, Nonempty (Sp n ≃* Herm n) ↔ n = 0 := by
  intro n
  constructor
  · rintro ⟨f⟩
    by_contra hn
    obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let x : Herm n := ⟨_, scalarI_mem⟩
    have hx : ∀ h : Herm n, x * h = h * x := by
      intro h
      apply Subtype.ext
      change (Complex.I • (1 : Matrix _ _ ℂ)) * h.1 = h.1 * (Complex.I • (1 : Matrix _ _ ℂ))
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    have hy : ∀ g ∈ symplecticGroup (Fin n) ℂ,
        (f.symm x : Matrix _ _ ℂ) * g = g * (f.symm x : Matrix _ _ ℂ) := by
      intro g hg
      have h1 : f.symm x * ⟨g, hg⟩ = ⟨g, hg⟩ * f.symm x := by
        rw [← f.symm_apply_apply ⟨g, hg⟩, ← map_mul, ← map_mul, hx]
      exact congrArg Subtype.val h1
    have hyy : f.symm x * f.symm x = 1 :=
      Subtype.ext (central_sq _ (f.symm x).2 hy i0)
    have hxx : x * x = 1 := by
      rw [← f.apply_symm_apply x, ← map_mul, hyy, map_one]
    have h2 := congrArg (fun m : Herm n => m.1 (Sum.inl i0) (Sum.inl i0)) hxx
    simp [x, smul_smul] at h2
    norm_num at h2
  · rintro rfl
    have hS : Subsingleton (Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) ℂ) :=
      ⟨fun A B => Matrix.ext fun i _ => isEmptyElim i⟩
    let _ : Unique (Sp 0) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
    let _ : Unique (Herm 0) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
    exact ⟨MulEquiv.ofUnique⟩

end Sol261006

theorem OMA.solution : type_of% @OMA.S_mo_261006.main := Sol261006.main_proof
