import OMAStatements.S_mo_295937

namespace OMA.Sol295937

open Module

variable {K : Type} [Field K] {s t : ℕ}

/-- Iterating the shift relation carried by `e`. -/
theorem e_pow (N : Module.End K (Fin t → Fin (s+1) → K))
    (e : (Fin t → Fin (s+1) → K) ≃ₗ[K] (Fin (s+1) → Fin t → K))
    (he : ∀ v (j : Fin (s+1)), e (N v) j =
        if h : j.val+1 < s+1 then e v ⟨j.val+1,h⟩ else 0) :
    ∀ (m : ℕ) v (j : Fin (s+1)), e ((N ^ m) v) j =
        if h : j.val + m < s+1 then e v ⟨j.val+m,h⟩ else 0 := by
  intro m
  induction m with
  | zero =>
    intro v j
    rw [dif_pos (show j.val + 0 < s + 1 by have := j.isLt; omega)]
    simp
  | succ m ih =>
    intro v j
    rw [pow_succ', Module.End.mul_apply, he]
    by_cases h1 : j.val + 1 < s + 1
    · rw [dif_pos h1, ih]
      by_cases h2 : j.val + 1 + m < s + 1
      · rw [dif_pos h2, dif_pos (show j.val + (m+1) < s + 1 by omega)]
        exact congrArg (e v) (Fin.ext (show j.val + 1 + m = j.val + (m+1) by omega))
      · rw [dif_neg h2, dif_neg (show ¬ (j.val + (m+1) < s + 1) by omega)]
    · rw [dif_neg h1, dif_neg (show ¬ (j.val + (m+1) < s + 1) by omega)]

theorem nil_of_e (N : Module.End K (Fin t → Fin (s+1) → K))
    (e : (Fin t → Fin (s+1) → K) ≃ₗ[K] (Fin (s+1) → Fin t → K))
    (he : ∀ v (j : Fin (s+1)), e (N v) j =
        if h : j.val+1 < s+1 then e v ⟨j.val+1,h⟩ else 0) :
    N ^ (s+1) = 0 := by
  apply LinearMap.ext
  intro v
  apply e.injective
  funext j
  rw [e_pow N e he (s+1) v j, dif_neg (show ¬ (j.val + (s+1) < s + 1) by omega)]
  simp

theorem ker_sub_range (N : Module.End K (Fin t → Fin (s+1) → K))
    (e : (Fin t → Fin (s+1) → K) ≃ₗ[K] (Fin (s+1) → Fin t → K))
    (he : ∀ v (j : Fin (s+1)), e (N v) j =
        if h : j.val+1 < s+1 then e v ⟨j.val+1,h⟩ else 0)
    (w : Fin t → Fin (s+1) → K) (hw : N w = 0) : ∃ u, (N ^ s) u = w := by
  have hw' : ∀ k : Fin (s+1), k.val ≠ 0 → e w k = 0 := by
    intro k hk
    have h1 := he w ⟨k.val - 1, by omega⟩
    rw [hw, map_zero] at h1
    split_ifs at h1 with hc
    · have h2 : (⟨k.val - 1 + 1, hc⟩ : Fin (s+1)) = k := Fin.ext (by show k.val - 1 + 1 = k.val; omega)
      rw [h2] at h1
      exact h1.symm
    · exfalso
      have : k.val - 1 + 1 < s + 1 := by have := k.isLt; omega
      exact hc this
  refine ⟨e.symm (fun j => if j.val = s then e w 0 else 0), ?_⟩
  apply e.injective
  funext j
  rw [e_pow N e he s _ j, LinearEquiv.apply_symm_apply]
  by_cases hj : j.val = 0
  · rw [dif_pos (show j.val + s < s + 1 by omega)]
    have hj0 : j = 0 := Fin.ext hj
    subst hj0
    simp
  · rw [dif_neg (show ¬ (j.val + s < s + 1) by omega), hw' j hj]

theorem block_step (μ : Fin t → K) (hμ : Function.Injective μ)
    (N : Module.End K (Fin t → Fin (s+1) → K))
    (hC : ∀ v : Fin t → Fin (s+1) → K, N (fun i => μ i • v i) = fun i => μ i • N v i)
    (i : Fin t) (v : Fin t → Fin (s+1) → K) (hv : ∀ k, k ≠ i → v k = 0) :
    ∀ k, k ≠ i → N v k = 0 := by
  have hCv : (fun k => μ k • v k) = μ i • v := by
    funext k
    by_cases hk : k = i
    · subst hk; rfl
    · simp [hv k hk]
  have h := hC v
  rw [hCv, map_smul] at h
  intro k hk
  have h2 := congrFun h k
  rw [Pi.smul_apply] at h2
  have h3 : (μ i - μ k) • N v k = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact absurd (hμ (sub_eq_zero.mp h4)).symm hk
  · exact h4

theorem block_pow (N : Module.End K (Fin t → Fin (s+1) → K)) (i : Fin t)
    (hb : ∀ v : Fin t → Fin (s+1) → K, (∀ k, k ≠ i → v k = 0) → ∀ k, k ≠ i → N v k = 0)
    (v : Fin t → Fin (s+1) → K) (hv : ∀ k, k ≠ i → v k = 0) :
    ∀ m : ℕ, ∀ k, k ≠ i → (N ^ m) v k = 0 := by
  intro m
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hb _ ih

theorem ker_block (N : Module.End K (Fin t → Fin (s+1) → K)) (i : Fin t)
    (hb : ∀ v : Fin t → Fin (s+1) → K, (∀ k, k ≠ i → v k = 0) → ∀ k, k ≠ i → N v k = 0) :
    ∀ m : ℕ, ∀ v : Fin t → Fin (s+1) → K, v ≠ 0 → (∀ k, k ≠ i → v k = 0) → (N ^ m) v = 0 →
      ∃ w : Fin t → Fin (s+1) → K, w ≠ 0 ∧ (∀ k, k ≠ i → w k = 0) ∧ N w = 0 := by
  intro m
  induction m with
  | zero =>
    intro v hv0 _ hm
    exact absurd (by simpa using hm) hv0
  | succ m ih =>
    intro v hv0 hv hm
    by_cases hN : N v = 0
    · exact ⟨v, hv0, hv, hN⟩
    · rw [pow_succ, Module.End.mul_apply] at hm
      exact ih (N v) hN (hb v hv) hm

theorem li_chain (N : Module.End K (Fin t → Fin (s+1) → K)) (hnil : N ^ (s+1) = 0)
    (y : Fin t → Fin (s+1) → K) (hy : (N ^ s) y ≠ 0) :
    LinearIndependent K (fun j : Fin (s+1) => (N ^ (j : ℕ)) y) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∑ j : Fin (s+1), g j • (N ^ (j : ℕ)) y = 0 := hg
  have key : ∀ n, ∀ hn : n < s+1, g ⟨n, hn⟩ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have h1 := congrArg (N ^ (s - n)) hg'
      rw [map_sum, map_zero, Finset.sum_eq_single (⟨n, hn⟩ : Fin (s+1))] at h1
      · rw [map_smul, ← Module.End.mul_apply, ← pow_add, Fin.val_mk,
          show s - n + n = s by omega] at h1
        exact (smul_eq_zero.mp h1).resolve_right hy
      · intro b _ hb
        have hb' : b.val ≠ n := fun h => hb (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hb' with hlt | hgt
        · have hg0 : g b = 0 := ih b.val hlt b.isLt
          rw [hg0, zero_smul, map_zero]
        · rw [map_smul, ← Module.End.mul_apply, ← pow_add,
            pow_eq_zero_of_le (show s+1 ≤ s - n + b.val by omega) hnil,
            LinearMap.zero_apply, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  intro j
  exact key j.val j.isLt

end OMA.Sol295937

open OMA.Sol295937 in
theorem OMA.solution : type_of% @OMA.S_mo_295937.main := by
  intro K _ s t μ hμ N hC he
  obtain ⟨e, he⟩ := he
  have hnil : N ^ (s+1) = 0 := nil_of_e N e he
  have hb := block_step μ hμ N hC
  have hx : ∀ i, ∃ x, (N ^ s) (Pi.single i x) ≠ 0 := by
    intro i
    have hv0 : (Pi.single i (Pi.single 0 1) : Fin t → Fin (s+1) → K) ≠ 0 := by
      intro h
      have := congrFun (congrFun h i) 0
      simp at this
    have hP0 : ∀ k, k ≠ i →
        (Pi.single i (Pi.single 0 1) : Fin t → Fin (s+1) → K) k = 0 := by
      intro k hk
      simp [hk]
    obtain ⟨w, hw0, hwP, hwN⟩ := ker_block N i (hb i) (s+1) _ hv0 hP0 (by rw [hnil]; rfl)
    obtain ⟨u, hu⟩ := ker_sub_range N e he w hwN
    refine ⟨u i, ?_⟩
    have hcomp : (N ^ s) (Pi.single i (u i)) = w := by
      have hsum : (N ^ s) u = ∑ k, (N ^ s) (Pi.single k (u k)) := by
        rw [← map_sum, Finset.univ_sum_single]
      have hi : w i = (N ^ s) (Pi.single i (u i)) i := by
        rw [← hu, hsum, Finset.sum_apply, Finset.sum_eq_single i]
        · intro k _ hk
          exact block_pow N k (hb k) _ (fun k' hk' => by simp [hk']) s i (Ne.symm hk)
        · intro h
          exact absurd (Finset.mem_univ _) h
      funext k
      by_cases hk : k = i
      · subst hk; exact hi.symm
      · rw [hwP k hk]
        exact block_pow N i (hb i) _ (fun k' hk' => by simp [hk']) s k hk
    rw [hcomp]
    exact hw0
  choose x hx using hx
  have hP : ∀ i (m : ℕ), ∀ k, k ≠ i → (N ^ m) (Pi.single i (x i)) k = 0 := by
    intro i m
    exact block_pow N i (hb i) _ (fun k' hk' => by simp [hk']) m
  have hsingle : ∀ i (m : ℕ),
      Pi.single i (((N ^ m) (Pi.single i (x i))) i) = (N ^ m) (Pi.single i (x i)) := by
    intro i m
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · rw [hP i m k hk]
      simp [hk]
  have hli : ∀ i, LinearIndependent K
      (fun j : Fin (s+1) => ((N ^ (j : ℕ)) (Pi.single i (x i))) i) := by
    intro i
    apply LinearIndependent.of_comp (LinearMap.single K (fun _ : Fin t => Fin (s+1) → K) i)
    have hfun : (LinearMap.single K (fun _ : Fin t => Fin (s+1) → K) i) ∘
        (fun j : Fin (s+1) => ((N ^ (j : ℕ)) (Pi.single i (x i))) i) =
        fun j : Fin (s+1) => (N ^ (j : ℕ)) (Pi.single i (x i)) := by
      funext j
      simp only [Function.comp_apply, LinearMap.coe_single]
      exact hsingle i j
    rw [hfun]
    exact li_chain N hnil _ (hx i)
  refine ⟨fun i => basisOfLinearIndependentOfCardEqFinrank (hli i) (by simp), ?_⟩
  intro i
  refine ⟨?_, ?_⟩
  · intro j
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hsingle, hsingle, Fin.val_castSucc, Fin.val_succ, ← Module.End.mul_apply, ← pow_succ']
  · simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hsingle, Fin.val_last, ← Module.End.mul_apply, ← pow_succ', hnil, LinearMap.zero_apply]
