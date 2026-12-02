import OMAStatements.S_mo_264161

namespace OMA.S_mo_264161.Pf

open Finset

/-- Part 1 (packing): the translates `q^i • B`, `0 ≤ i ≤ L`, are pairwise disjoint sets of units. -/
theorem part1 (n t : ℕ) [NeZero n] (B : Finset (ZMod n)ˣ) (hB : Avoids n t B)
    (q L : ℕ) (hq : 2 ≤ q) (hcop : q.Coprime n) (hqL : q ^ L ≤ t) :
    (L + 1) * B.card ≤ n.totient := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : (ZMod n)ˣ, (u : ZMod n) = q :=
    ⟨ZMod.unitOfCoprime q hcop, ZMod.coe_unitOfCoprime q hcop⟩
  have hucoe : ∀ k : ℕ, ((u ^ k : (ZMod n)ˣ) : ZMod n) = ((q ^ k : ℕ) : ZMod n) := by
    intro k
    rw [Units.val_pow_eq_pow_val, hu, Nat.cast_pow]
  have key : ∀ a ∈ B, ∀ b ∈ B, ∀ i j : ℕ, i < j → j ≤ L → u ^ i * a ≠ u ^ j * b := by
    intro a ha b hb i j hij hjL h
    have h2 : a = u ^ (j - i) * b := by
      have e : u ^ j = u ^ i * u ^ (j - i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [e, mul_assoc] at h
      exact mul_left_cancel h
    have hr2 : 2 ≤ q ^ (j - i) := by
      calc 2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (j - i) := Nat.pow_le_pow_right (by omega) (by omega)
    have hrt : q ^ (j - i) ≤ t := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hqL
    exact hB a ha b hb (q ^ (j - i)) hr2 hrt (by rw [h2, Units.val_mul, hucoe])
  have hinj : Set.InjOn (fun p : ℕ × (ZMod n)ˣ => u ^ p.1 * p.2)
      ((range (L + 1) ×ˢ B : Finset (ℕ × (ZMod n)ˣ)) : Set (ℕ × (ZMod n)ˣ)) := by
    rintro ⟨i, a⟩ hia ⟨j, b⟩ hjb hEq
    have hia' := Finset.mem_product.1 (Finset.mem_coe.1 hia)
    have hjb' := Finset.mem_product.1 (Finset.mem_coe.1 hjb)
    rw [Finset.mem_range] at hia' hjb'
    simp only at hEq hia' hjb'
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd hEq (key a hia'.2 b hjb'.2 i j hij (by omega))
    · subst hij
      have : a = b := mul_left_cancel hEq
      rw [this]
    · exact absurd hEq.symm (key b hjb'.2 a hia'.2 j i hij (by omega))
  have hcard := Finset.card_le_card_of_injOn (fun p : ℕ × (ZMod n)ˣ => u ^ p.1 * p.2)
    (t := (Finset.univ : Finset (ZMod n)ˣ))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [Finset.card_product, Finset.card_range, Finset.card_univ,
    ZMod.card_units_eq_totient] at hcard
  exact hcard

/-- From the divergence of `∑ 1/p`: a finite set of primes with `∏ (1 - 1/p) ≤ 1/K`. -/
theorem exists_primes_prod (K : ℕ) :
    ∃ P : Finset Nat.Primes, K * ∏ p ∈ P, ((p : ℕ) - 1) ≤ ∏ p ∈ P, (p : ℕ) := by
  classical
  have hex : ∃ s : Finset Nat.Primes, Real.log K < ∑ p ∈ s, (1 / ((p : ℕ) : ℝ)) := by
    by_contra hcon
    push Not at hcon
    apply Nat.Primes.not_summable_one_div
    apply summable_of_sum_le (c := Real.log K)
    · intro p
      positivity
    · exact hcon
  obtain ⟨s, hs⟩ := hex
  refine ⟨s, ?_⟩
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hfac : ∏ p ∈ s, (((p : ℕ) : ℝ) - 1)
      = (∏ p ∈ s, ((p : ℕ) : ℝ)) * ∏ p ∈ s, (1 - 1 / ((p : ℕ) : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    have : ((p : ℕ) : ℝ) ≠ 0 := by
      have := p.2.pos
      positivity
    field_simp
  have hprod_le : ∏ p ∈ s, (1 - 1 / ((p : ℕ) : ℝ))
      ≤ Real.exp (- ∑ p ∈ s, (1 / ((p : ℕ) : ℝ))) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p _
      have h1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt.le
      have : 1 / ((p : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact h1
      linarith
    · intro p _
      have := Real.add_one_le_exp (-(1 / ((p : ℕ) : ℝ)))
      linarith
  have hKexp : (K : ℝ) * Real.exp (- ∑ p ∈ s, (1 / ((p : ℕ) : ℝ))) ≤ 1 := by
    rw [← Real.exp_log hKr, ← Real.exp_add, Real.exp_le_one_iff]
    linarith
  have hP0 : 0 ≤ ∏ p ∈ s, ((p : ℕ) : ℝ) := Finset.prod_nonneg (fun p _ => Nat.cast_nonneg _)
  have hreal : (K : ℝ) * ∏ p ∈ s, (((p : ℕ) : ℝ) - 1) ≤ ∏ p ∈ s, ((p : ℕ) : ℝ) := by
    calc (K : ℝ) * ∏ p ∈ s, (((p : ℕ) : ℝ) - 1)
        = (∏ p ∈ s, ((p : ℕ) : ℝ)) * ((K : ℝ) * ∏ p ∈ s, (1 - 1 / ((p : ℕ) : ℝ))) := by
          rw [hfac]
          ring
      _ ≤ (∏ p ∈ s, ((p : ℕ) : ℝ)) * 1 := by
          apply mul_le_mul_of_nonneg_left _ hP0
          calc (K : ℝ) * ∏ p ∈ s, (1 - 1 / ((p : ℕ) : ℝ))
              ≤ (K : ℝ) * Real.exp (- ∑ p ∈ s, (1 / ((p : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hprod_le hKr.le
            _ ≤ 1 := hKexp
      _ = ∏ p ∈ s, ((p : ℕ) : ℝ) := mul_one _
  have h1 : ((K * ∏ p ∈ s, ((p : ℕ) - 1) : ℕ) : ℝ) = (K : ℝ) * ∏ p ∈ s, (((p : ℕ) : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_sub p.2.one_lt.le, Nat.cast_one]
  have h2 : ((∏ p ∈ s, (p : ℕ) : ℕ) : ℝ) = ∏ p ∈ s, ((p : ℕ) : ℝ) := Nat.cast_prod _ _
  have h3 : ((K * ∏ p ∈ s, ((p : ℕ) - 1) : ℕ) : ℝ) ≤ ((∏ p ∈ s, (p : ℕ) : ℕ) : ℝ) := by
    rw [h1, h2]
    exact hreal
  exact_mod_cast h3

/-- If every prime of `P` divides `n`, then `φ n * ∏_P p ≤ n * ∏_P (p - 1)`. -/
theorem totient_bound (n : ℕ) (P : Finset ℕ) (hP : P ⊆ n.primeFactors) :
    n.totient * ∏ p ∈ P, p ≤ n * ∏ p ∈ P, (p - 1) := by
  classical
  have h := Nat.totient_mul_prod_primeFactors n
  rw [← Finset.prod_sdiff hP, ← Finset.prod_sdiff hP] at h
  have hle : ∏ p ∈ n.primeFactors \ P, (p - 1) ≤ ∏ p ∈ n.primeFactors \ P, p :=
    Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)
  have hpos : 0 < ∏ p ∈ n.primeFactors \ P, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hp).1).pos)
  have hmain : (n.totient * ∏ p ∈ P, p) * ∏ p ∈ n.primeFactors \ P, p
      ≤ (n * ∏ p ∈ P, (p - 1)) * ∏ p ∈ n.primeFactors \ P, p := by
    calc (n.totient * ∏ p ∈ P, p) * ∏ p ∈ n.primeFactors \ P, p
        = n * ((∏ p ∈ n.primeFactors \ P, (p - 1)) * ∏ p ∈ P, (p - 1)) := by
          rw [← h]
          ring
      _ ≤ n * ((∏ p ∈ n.primeFactors \ P, p) * ∏ p ∈ P, (p - 1)) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul_right _ hle
      _ = (n * ∏ p ∈ P, (p - 1)) * ∏ p ∈ n.primeFactors \ P, p := by ring
  exact Nat.le_of_mul_le_mul_right hmain hpos

end OMA.S_mo_264161.Pf

open OMA.S_mo_264161 in
theorem OMA.solution : type_of% @OMA.S_mo_264161.main := by
  refine ⟨?_, ?_⟩
  · intro n t hn _ht1 _htn B hB q L hq hcop hqL
    have : NeZero n := ⟨by omega⟩
    exact OMA.S_mo_264161.Pf.part1 n t B hB q L hq hcop hqL
  · intro K
    obtain ⟨P, hP⟩ := OMA.S_mo_264161.Pf.exists_primes_prod K
    refine ⟨2 * K * ((∑ p ∈ P, (p : ℕ)) ^ K + 3) + 13, ?_⟩
    intro n hnN hn13 B _ht1 hB
    have : NeZero n := ⟨by omega⟩
    have hBcard : B.card ≤ n.totient := by
      have := Finset.card_le_univ B
      rwa [ZMod.card_units_eq_totient] at this
    have htot_le : n.totient ≤ n := Nat.totient_le n
    by_cases hcase : K * n.totient ≤ n
    · calc K * B.card ≤ K * n.totient := Nat.mul_le_mul_left K hBcard
        _ ≤ n := hcase
    · push Not at hcase
      have hex : ∃ p ∈ P, ¬ ((p : ℕ) ∣ n) := by
        by_contra hcon
        push Not at hcon
        let e : Nat.Primes ↪ ℕ := ⟨fun p : Nat.Primes => (p : ℕ), fun a b h => Subtype.ext h⟩
        have hsub : P.map e ⊆ n.primeFactors := by
          intro x hx
          rw [Finset.mem_map] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          exact Nat.mem_primeFactors.2 ⟨p.2, hcon p hp, by omega⟩
        have hb0 := OMA.S_mo_264161.Pf.totient_bound n _ hsub
        rw [Finset.prod_map, Finset.prod_map] at hb0
        have hb : n.totient * ∏ p ∈ P, (p : ℕ) ≤ n * ∏ p ∈ P, ((p : ℕ) - 1) := hb0
        have hX : 0 < ∏ p ∈ P, (p : ℕ) := Finset.prod_pos (fun p _ => p.2.pos)
        have hfin : K * n.totient * ∏ p ∈ P, (p : ℕ) ≤ n * ∏ p ∈ P, (p : ℕ) := by
          calc K * n.totient * ∏ p ∈ P, (p : ℕ) = K * (n.totient * ∏ p ∈ P, (p : ℕ)) := by ring
            _ ≤ K * (n * ∏ p ∈ P, ((p : ℕ) - 1)) := Nat.mul_le_mul_left K hb
            _ = n * (K * ∏ p ∈ P, ((p : ℕ) - 1)) := by ring
            _ ≤ n * ∏ p ∈ P, (p : ℕ) := Nat.mul_le_mul_left n hP
        have := Nat.le_of_mul_le_mul_right hfin hX
        omega
      obtain ⟨p, hpP, hpn⟩ := hex
      have hcop : (p : ℕ).Coprime n := (Nat.Prime.coprime_iff_not_dvd p.2).2 hpn
      have hpY : (p : ℕ) ≤ ∑ p ∈ P, (p : ℕ) :=
        Finset.single_le_sum (f := fun p : Nat.Primes => (p : ℕ)) (fun i _ => Nat.zero_le _) hpP
      have hp2 : 2 ≤ (p : ℕ) := p.2.two_le
      rcases Nat.eq_zero_or_pos K with hK0 | hKpos
      · subst hK0
        simp
      obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 := ⟨K - 1, by omega⟩
      have hpowle : (p : ℕ) ^ L ≤ n.totient / 2 - 2 := by
        have hA : (p : ℕ) ^ L ≤ (∑ p ∈ P, (p : ℕ)) ^ (L + 1) :=
          le_trans (Nat.pow_le_pow_left hpY L) (Nat.pow_le_pow_right (by omega) (by omega))
        have hB2 : 2 * ((∑ p ∈ P, (p : ℕ)) ^ (L + 1) + 3) < n.totient := by
          by_contra hc
          push Not at hc
          have hm : (L + 1) * n.totient ≤ (L + 1) * (2 * ((∑ p ∈ P, (p : ℕ)) ^ (L + 1) + 3)) :=
            Nat.mul_le_mul_left _ hc
          nlinarith
        generalize (p : ℕ) ^ L = a at hA ⊢
        generalize (∑ p ∈ P, (p : ℕ)) ^ (L + 1) = b at hA hB2
        omega
      exact le_trans (OMA.S_mo_264161.Pf.part1 n (n.totient / 2 - 2) B hB p L hp2 hcop hpowle)
        htot_le
