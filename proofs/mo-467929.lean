import OMAStatements.S_mo_467929

open OMA.S_mo_467929 Finset

section aux

variable {n : ℕ}

lemma col_eq (A : Vertex n → Vertex n → Vertex n → Bool) (t : EdgePos n → Mask n)
    (ps : ∀ i : Vertex n, {p : Lab n // ∀ e, (i ∈ (t e).val ↔ entry A i p e = true)})
    (e : EdgePos n) : column A (fun i => (ps i).1) e = (t e).1 := by
  ext i
  simp only [column, mem_filter, mem_univ, true_and]
  exact ((ps i).2 e).symm

def toFib (A : Vertex n → Vertex n → Vertex n → Bool) (u : Coherent A) : Fiberwise A :=
  ⟨fun e => ⟨column A u.1 e, u.2 e⟩, fun i => ⟨u.1 i, fun e => by simp [column]⟩⟩

def ofFib (A : Vertex n → Vertex n → Vertex n → Bool) (x : Fiberwise A) : Coherent A :=
  ⟨fun i => (x.2 i).1, fun e => by rw [col_eq A x.1 x.2 e]; exact (x.1 e).2⟩

lemma heq_aux (A : Vertex n → Vertex n → Vertex n → Bool) {t₁ t₂ : EdgePos n → Mask n}
    (h : t₁ = t₂)
    (f₁ : ∀ i : Vertex n, {p : Lab n // ∀ e, (i ∈ (t₁ e).val ↔ entry A i p e = true)})
    (f₂ : ∀ i : Vertex n, {p : Lab n // ∀ e, (i ∈ (t₂ e).val ↔ entry A i p e = true)})
    (hf : ∀ i, (f₁ i).1 = (f₂ i).1) : HEq f₁ f₂ := by
  subst h
  apply heq_of_eq
  funext i
  exact Subtype.ext (hf i)

def coherentEquiv (A : Vertex n → Vertex n → Vertex n → Bool) : Coherent A ≃ Fiberwise A where
  toFun := toFib A
  invFun := ofFib A
  left_inv u := rfl
  right_inv x := by
    obtain ⟨t, ps⟩ := x
    have ht : (fun e => (⟨column A (fun i => (ps i).1) e,
        (ofFib A ⟨t, ps⟩).2 e⟩ : Mask n)) = t := by
      funext e
      exact Subtype.ext (col_eq A t ps e)
    exact Sigma.ext ht (heq_aux A ht _ _ (fun i => rfl))

lemma count_eq (A : Vertex n → Vertex n → Vertex n → Bool) :
    countCoherent A = ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
  have h1 : countCoherent A = Fintype.card (Coherent A) := by
    rw [Fintype.card_subtype]
    rfl
  rw [h1, Fintype.card_congr (coherentEquiv A), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_subtype]
  rfl

lemma automs_dvd (A : Vertex n → Vertex n → Vertex n → Bool) (i : Vertex n)
    (t : EdgePos n → Mask n) : automs A i ∣ matchCard A i t := by
  unfold matchCard automs
  by_cases hS : ∃ p₀ : Lab n, ∀ e, (i ∈ (t e).val ↔ entry A i p₀ e = true)
  · obtain ⟨p₀, hp₀⟩ := hS
    apply dvd_of_eq
    apply Finset.card_nbij' (fun g => g * p₀) (fun p => p * p₀⁻¹)
    · intro g hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      intro e
      rw [hp₀ e]
      simp only [entry, Equiv.Perm.coe_mul, Function.comp_apply, hg]
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      intro x y
      have h1 := hp (p₀⁻¹ x, p₀⁻¹ y)
      have h2 := hp₀ (p₀⁻¹ x, p₀⁻¹ y)
      have hinv : ∀ z, p₀ (p₀⁻¹ z) = z := fun z => by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      simp only [entry, hinv] at h1 h2
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      exact Bool.eq_iff_iff.mpr (h1.symm.trans h2)
    · intro g _
      simp
    · intro p _
      simp
  · have hE : (univ.filter fun p : Lab n => ∀ e, (i ∈ (t e).val ↔ entry A i p e = true)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun p _ hp => hS ⟨p, hp⟩)
    rw [hE, card_empty]
    exact dvd_zero _

end aux

theorem OMA.solution : type_of% @OMA.S_mo_467929.main := by
  intro n _ A
  refine ⟨⟨coherentEquiv A⟩, count_eq A, ?_⟩
  rw [count_eq A]
  apply Finset.dvd_sum
  intro t _
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact automs_dvd A i t
