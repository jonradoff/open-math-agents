import OMAStatements.S_mo_384833
import Mathlib

namespace OMA.S_mo_384833

open Equiv Finset

/-- The bound (m!)^(N/m) * (N % m)!. -/
def fbound (m N : ℕ) : ℕ := (m.factorial) ^ (N / m) * (N % m).factorial

lemma fac_swap (m u a : ℕ) (hu : u ≤ m) (ha : a ≤ m) (h : m ≤ u + a) :
    u.factorial * a.factorial ≤ m.factorial * (u + a - m).factorial := by
  obtain ⟨k, rfl⟩ : ∃ k, m = a + k := ⟨m - a, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, u = w + k := ⟨u - k, by omega⟩
  have e1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ w + k by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ a + k by omega)
  rw [show w + k + a - (a + k) = w by omega]
  rw [show w + k - k = w by omega] at e1
  rw [show a + k - k = a by omega] at e2
  rw [← e1, ← e2]
  have hc : (w + k).choose k ≤ (a + k).choose k := Nat.choose_le_choose k (by omega)
  calc (w + k).choose k * k.factorial * w.factorial * a.factorial
      = (w + k).choose k * (k.factorial * w.factorial * a.factorial) := by ring
    _ ≤ (a + k).choose k * (k.factorial * w.factorial * a.factorial) :=
        Nat.mul_le_mul_right _ hc
    _ = (a + k).choose k * k.factorial * a.factorial * w.factorial := by ring

lemma fbound_step (m S a : ℕ) (hm : 1 ≤ m) (ha : a ≤ m) :
    fbound m S * a.factorial ≤ fbound m (S + a) := by
  unfold fbound
  have hmpos : 0 < m := hm
  have hS : S + a = (S % m + a) + m * (S / m) := by
    have := Nat.mod_add_div S m; omega
  have hu_lt : S % m < m := Nat.mod_lt _ hmpos
  rw [hS, Nat.add_mul_div_left _ _ hmpos, Nat.add_mul_mod_self_left]
  by_cases hlt : S % m + a < m
  · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_add]
    have hd := Nat.factorial_mul_factorial_dvd_factorial_add (S % m) a
    have hle := Nat.le_of_dvd (Nat.factorial_pos _) hd
    calc m.factorial ^ (S / m) * (S % m).factorial * a.factorial
        = m.factorial ^ (S / m) * ((S % m).factorial * a.factorial) := by ring
      _ ≤ m.factorial ^ (S / m) * (S % m + a).factorial := Nat.mul_le_mul_left _ hle
  · push Not at hlt
    have hlt2 : S % m + a - m < m := by omega
    have e : S % m + a = (S % m + a - m) + m * 1 := by omega
    rw [e, Nat.add_mul_div_left _ _ hmpos, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt2]
    have hk := fac_swap m (S % m) a hu_lt.le ha hlt
    calc m.factorial ^ (S / m) * (S % m).factorial * a.factorial
        = m.factorial ^ (S / m) * ((S % m).factorial * a.factorial) := by ring
      _ ≤ m.factorial ^ (S / m) * (m.factorial * (S % m + a - m).factorial) :=
          Nat.mul_le_mul_left _ hk
      _ = m.factorial ^ (0 + 1 + S / m) * (S % m + a - m).factorial := by ring

lemma prod_fac_le {ι : Type*} (s : Finset ι) (c : ι → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hc : ∀ i ∈ s, c i ≤ m) :
    ∏ i ∈ s, (c i).factorial ≤ fbound m (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fbound]
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    have h1 := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
    have h2 := fbound_step m (∑ i ∈ s, c i) (c k) hm (hc k (Finset.mem_insert_self k s))
    calc (c k).factorial * ∏ i ∈ s, (c i).factorial
        ≤ (c k).factorial * fbound m (∑ i ∈ s, c i) := Nat.mul_le_mul_left _ h1
      _ = fbound m (∑ i ∈ s, c i) * (c k).factorial := by ring
      _ ≤ fbound m (∑ i ∈ s, c i + c k) := h2
      _ = fbound m (c k + ∑ i ∈ s, c i) := by rw [Nat.add_comm]

variable {n m : ℕ}

/-- The sub-pattern of the permutation matrix of σ kept on the rows in T. -/
def pmat (σ : Perm (Fin n)) (T : Finset (Fin n)) : IntMatrix n :=
  Matrix.of fun i j => if i ∈ T ∧ σ i = j then 1 else 0

lemma pmat_apply (σ : Perm (Fin n)) (T : Finset (Fin n)) (i j : Fin n) :
    pmat σ T i j = if i ∈ T ∧ σ i = j then 1 else 0 := rfl

lemma prod_pmat (σ τ : Perm (Fin n)) (T : Finset (Fin n)) :
    ∏ i, pmat σ T (τ i) i = if τ = σ⁻¹ ∧ T = Finset.univ then 1 else 0 := by
  by_cases h : τ = σ⁻¹ ∧ T = Finset.univ
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := h
    apply Finset.prod_eq_one
    intro i _
    simp [pmat_apply]
  · rw [if_neg h]
    have hex : ∃ i, ¬ (τ i ∈ T ∧ σ (τ i) = i) := by
      by_contra hne
      push Not at hne
      apply h
      have hτ : τ = σ⁻¹ := by
        refine Equiv.ext fun i => ?_
        have h2 : σ⁻¹ (σ (τ i)) = σ⁻¹ i := by rw [(hne i).2]
        simpa using h2
      refine ⟨hτ, Finset.eq_univ_of_forall fun j => ?_⟩
      have h3 := (hne (σ j)).1
      rw [hτ] at h3
      simpa using h3
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [pmat_apply, if_neg hi])

lemma det_pmat (σ : Perm (Fin n)) (hσ : Perm.sign σ = 1) (T : Finset (Fin n)) :
    (pmat σ T).det = if T = Finset.univ then 1 else 0 := by
  rw [Matrix.det_apply]
  simp_rw [prod_pmat]
  by_cases hT : T = Finset.univ
  · simp [hT, hσ]
  · simp [hT]

lemma perm_pmat (σ : Perm (Fin n)) (T : Finset (Fin n)) :
    (pmat σ T).permanent = if T = Finset.univ then 1 else 0 := by
  rw [Matrix.permanent]
  simp_rw [prod_pmat]
  by_cases hT : T = Finset.univ
  · simp [hT]
  · simp [hT]

lemma promised_pmat (σ : Perm (Fin n)) (hσ : Perm.sign σ = 1) (T : Finset (Fin n)) :
    Promised (pmat σ T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [pmat_apply]
    split_ifs <;> simp
  · rw [det_pmat σ hσ, perm_pmat]
  · rw [det_pmat σ hσ]
    split_ifs <;> simp

lemma eval_congr (σ : Perm (Fin n)) (g : Gate n m) (T T' : Finset (Fin n))
    (h : ∀ x, g.rows x ∈ T ↔ g.rows x ∈ T') : g.eval (pmat σ T) = g.eval (pmat σ T') := by
  unfold Gate.eval modTwo
  congr 1
  ext x y
  simp [pmat_apply, h x]

lemma eval_zero_of_not_mem (σ : Perm (Fin n)) (g : Gate n m) (T : Finset (Fin n))
    (x : Fin g.order) (hx : g.rows x ∉ T) : g.eval (pmat σ T) = 0 := by
  unfold Gate.eval modTwo
  apply Matrix.det_eq_zero_of_row_eq_zero x
  intro y
  simp [pmat_apply, hx]

lemma cons_of_eval (σ : Perm (Fin n)) (g : Gate n m) (h : g.eval (pmat σ Finset.univ) ≠ 0) :
    ∀ x, ∃ y, g.cols y = σ (g.rows x) := by
  intro x
  by_contra hne
  push Not at hne
  apply h
  unfold Gate.eval modTwo
  apply Matrix.det_eq_zero_of_row_eq_zero x
  intro y
  have hy := (hne y).symm
  simp [pmat_apply, hy]

/-- Every row is covered by a gate of the term. -/
def Cover (L : List (Gate n m)) : Prop :=
  ∀ i : Fin n, ∃ k : Fin L.length, ∃ x, (L.get k).rows x = i

/-- The permutation maps the rows of every gate into its columns. -/
def Cons (L : List (Gate n m)) (σ : Perm (Fin n)) : Prop :=
  ∀ k : Fin L.length, ∀ x, ∃ y, (L.get k).cols y = σ ((L.get k).rows x)

open Classical in
lemma sum_term (σ : Perm (Fin n)) (L : List (Gate n m)) :
    ∑ T : Finset (Fin n), (L.map (fun g => g.eval (pmat σ T))).prod =
      if Cover L then (L.map (fun g => g.eval (pmat σ Finset.univ))).prod else 0 := by
  classical
  split_ifs with hc
  · apply Finset.sum_eq_single Finset.univ
    · intro T _ hT
      obtain ⟨i, hi⟩ : ∃ i, i ∉ T := by
        by_contra h
        push Not at h
        exact hT (Finset.eq_univ_of_forall h)
      obtain ⟨k, x, hx⟩ := hc i
      apply List.prod_eq_zero
      refine List.mem_map.2 ⟨L.get k, List.get_mem L k, ?_⟩
      exact eval_zero_of_not_mem σ (L.get k) T x (by rw [hx]; exact hi)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, ∀ k : Fin L.length, ∀ x, (L.get k).rows x ≠ i := by
      by_contra h
      push Not at h
      exact hc h
    have hU : (Finset.univ : Finset (Finset (Fin n))) = (insert i (Finset.univ.erase i)).powerset := by
      rw [Finset.insert_erase (Finset.mem_univ i), Finset.powerset_univ]
    rw [hU, Finset.sum_powerset_insert (Finset.notMem_erase i _)]
    have hsame : ∀ T : Finset (Fin n), (L.map (fun g => g.eval (pmat σ (insert i T)))).prod =
        (L.map (fun g => g.eval (pmat σ T))).prod := by
      intro T
      congr 1
      apply List.map_congr_left
      intro g hg
      obtain ⟨k, rfl⟩ := List.get_of_mem hg
      apply eval_congr
      intro x
      rw [Finset.mem_insert]
      have := hi k x
      tauto
    simp_rw [hsame]
    rw [← two_mul]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]

lemma exists_term {s : ℕ} (F : Formula n m s) (hF : Correct F) (σ : Perm (Fin n))
    (hσ : Perm.sign σ = 1) : ∃ t, Cover (F t) ∧ Cons (F t) σ := by
  classical
  have key : ∑ T : Finset (Fin n), F.eval (pmat σ T) = 1 := by
    have hT : ∀ T, F.eval (pmat σ T) = if T = Finset.univ then 1 else 0 := by
      intro T
      rw [hF _ (promised_pmat σ hσ T), det_pmat σ hσ T]
      split_ifs <;> simp
    simp_rw [hT]
    simp
  unfold Formula.eval at key
  rw [Finset.sum_comm] at key
  simp_rw [sum_term σ] at key
  by_contra hno
  push Not at hno
  have hz : ∀ t : Fin s, (if Cover (F t) then ((F t).map (fun g => g.eval (pmat σ Finset.univ))).prod
      else 0) = 0 := by
    intro t
    split_ifs with hc
    · apply List.prod_eq_zero
      by_contra hnz
      apply hno t hc
      intro k x
      apply cons_of_eval σ
      intro h0
      apply hnz
      exact List.mem_map.2 ⟨(F t).get k, List.get_mem _ k, h0⟩
    · rfl
  rw [Finset.sum_eq_zero (fun t _ => hz t)] at key
  exact zero_ne_one key

open Classical in
lemma card_cons_le (L : List (Gate n m)) (hm : 1 ≤ m) (hc : Cover L) :
    (Finset.univ.filter (fun σ : Perm (Fin n) => Cons L σ)).card ≤ fbound m n := by
  classical
  rcases (Finset.univ.filter (fun σ : Perm (Fin n) => Cons L σ)).eq_empty_or_nonempty with
    he | ⟨σ0, hσ0⟩
  · rw [he]
    simp
  have hσ0' : Cons L σ0 := (Finset.mem_filter.1 hσ0).2
  let sig : Fin n → (Fin L.length → Bool) := fun i k => decide (∃ x, (L.get k).rows x = i)
  have hiff : ∀ σ, Cons L σ → ∀ k i,
      (∃ x, (L.get k).rows x = i) ↔ (∃ y, (L.get k).cols y = σ i) := by
    intro σ hσ k i
    constructor
    · rintro ⟨x, rfl⟩
      exact hσ k x
    · rintro ⟨y, hy⟩
      choose f hf using hσ k
      have finj : Function.Injective f := by
        intro x x' hxx'
        have h1 := hf x
        have h2 := hf x'
        rw [hxx'] at h1
        have h3 : σ ((L.get k).rows x) = σ ((L.get k).rows x') := h1.symm.trans h2
        exact (L.get k).rows.injective (σ.injective h3)
      obtain ⟨x, hx⟩ := Finite.surjective_of_injective finj y
      refine ⟨x, σ.injective ?_⟩
      rw [← hf x, hx, hy]
  have hstab : ∀ σ, Cons L σ → sig ∘ (σ0⁻¹ * σ) = sig := by
    intro σ hσ
    funext i k
    simp only [Function.comp, sig, Perm.mul_apply]
    rw [decide_eq_decide, hiff σ0 hσ0' k, hiff σ hσ k]
    simp
  have hinj : (Finset.univ.filter (fun σ : Perm (Fin n) => Cons L σ)).card ≤
      Fintype.card {g : Perm (Fin n) // sig ∘ g = sig} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun σ => ⟨σ0⁻¹ * σ.1, hstab σ.1 (Finset.mem_filter.1 σ.2).2⟩) ?_
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    simpa using this
  rw [DomMulAct.stabilizer_card] at hinj
  refine hinj.trans ?_
  have hsum : ∑ v, Fintype.card {a // sig a = v} = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv sig), Fintype.card_fin]
  have hfib : ∀ v, Fintype.card {a // sig a = v} ≤ m := by
    intro v
    by_cases hne : ∃ a, sig a = v
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨k, x, hx⟩ := hc a
      have hk : v k = true := by
        rw [← ha]
        simp only [sig, decide_eq_true_eq]
        exact ⟨x, hx⟩
      have hb : ∀ b : {b // sig b = v}, ∃ x, (L.get k).rows x = b.1 := by
        intro b
        have hb1 : sig b.1 k = true := by rw [b.2]; exact hk
        simpa [sig] using hb1
      calc Fintype.card {b // sig b = v} ≤ Fintype.card (Fin (L.get k).order) := by
            refine Fintype.card_le_of_injective (fun b => Classical.choose (hb b)) ?_
            intro b1 b2 h12
            apply Subtype.ext
            have e1 := Classical.choose_spec (hb b1)
            have e2 := Classical.choose_spec (hb b2)
            dsimp only at h12
            rw [← e1, ← e2, h12]
        _ = (L.get k).order := Fintype.card_fin _
        _ ≤ m := (L.get k).le_bound
    · push Not at hne
      have h0 : Fintype.card {a // sig a = v} = 0 :=
        Fintype.card_eq_zero_iff.2 ⟨fun a => hne a.1 a.2⟩
      omega
  calc ∏ v, (Fintype.card {a // sig a = v}).factorial
      ≤ fbound m (∑ v, Fintype.card {a // sig a = v}) :=
        prod_fac_le _ _ m hm (fun v _ => hfib v)
    _ = fbound m n := by rw [hsum]

end OMA.S_mo_384833

open Equiv Finset OMA.S_mo_384833 in
theorem OMA.solution : type_of% @OMA.S_mo_384833.main := by
  intro n m s hn hm hmn F hF
  classical
  constructor
  · have hsub : (Finset.univ.filter (fun σ : Perm (Fin n) => Perm.sign σ = 1)) ⊆
        Finset.univ.biUnion (fun t : Fin s =>
          Finset.univ.filter (fun σ : Perm (Fin n) => Cover (F t) ∧ Cons (F t) σ)) := by
      intro σ hσ
      obtain ⟨t, ht1, ht2⟩ := exists_term F hF σ (Finset.mem_filter.1 hσ).2
      exact Finset.mem_biUnion.2
        ⟨t, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht1, ht2⟩⟩
    have hcard_t : ∀ t : Fin s, (Finset.univ.filter
        (fun σ : Perm (Fin n) => Cover (F t) ∧ Cons (F t) σ)).card ≤ fbound m n := by
      intro t
      by_cases hc : Cover (F t)
      · refine le_trans (Finset.card_le_card ?_) (card_cons_le (F t) hm hc)
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact hσ.2
      · have he : (Finset.univ.filter
            (fun σ : Perm (Fin n) => Cover (F t) ∧ Cons (F t) σ)) = ∅ := by
          apply Finset.filter_false_of_mem
          intro σ _ h
          exact hc h.1
        rw [he]
        simp
    have hE_card : 2 * (Finset.univ.filter (fun σ : Perm (Fin n) => Perm.sign σ = 1)).card =
        n.factorial := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      have h2 := two_mul_card_alternatingGroup (α := Fin n)
      rw [Fintype.card_perm, Fintype.card_fin] at h2
      rw [← h2]
      congr 1
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun σ => by simp [Equiv.Perm.mem_alternatingGroup])
    calc n.factorial = 2 * (Finset.univ.filter (fun σ : Perm (Fin n) => Perm.sign σ = 1)).card :=
          hE_card.symm
      _ ≤ 2 * ∑ t : Fin s, (Finset.univ.filter
            (fun σ : Perm (Fin n) => Cover (F t) ∧ Cons (F t) σ)).card :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ ≤ 2 * ∑ t : Fin s, fbound m n :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun t _ => hcard_t t)
      _ = 2 * s * (m.factorial ^ (n / m)) * (n % m).factorial := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, fbound]
          ring
  · intro d hd
    obtain ⟨t, hc, -⟩ := exists_term F hF 1 (by simp)
    have h1 : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.biUnion
        (fun k : Fin (F t).length => Finset.univ.map ((F t).get k).rows) := by
      intro i _
      obtain ⟨k, x, hx⟩ := hc i
      exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_map.2 ⟨x, Finset.mem_univ _, hx⟩⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_map] at h2
    have h3 : ∑ k : Fin (F t).length, ((F t).get k).order ≤ ∑ _k : Fin (F t).length, m :=
      Finset.sum_le_sum (fun k _ => ((F t).get k).le_bound)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
    have h4 := hd t
    calc n ≤ (F t).length * m := h2.trans h3
      _ ≤ d * m := Nat.mul_le_mul_right _ h4
      _ = m * d := Nat.mul_comm _ _
