import OMAStatements.S_mo_366137

open OMA.S_mo_366137
open OMA.S_mo_366137.CyclicTransport OMA.S_mo_366137.CyclicDisplacements
open OMA.S_mo_366137.CyclicDynamics OMA.S_mo_366137.CyclicAnswer
open Finset

namespace MO366137

variable {n : ℕ} [NeZero n]

theorem spec1 (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) (x : ZMod n) :
    |signed p k x| ≤ k ∧ p x = x + (signed p k x : ZMod n) := by
  unfold signed
  split_ifs with h
  · refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (by positivity)]; exact_mod_cast h
    · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  · refine ⟨?_, ?_⟩
    · have hb1 := hb x
      have h3 : (x - p x).val ≤ k := by
        rcases le_total (p x - x).val (x - p x).val with h4 | h4
        · rw [min_eq_left h4] at hb1; omega
        · rw [min_eq_right h4] at hb1; exact hb1
      rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast h3
    · simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring

theorem uniq1 (k : ℕ) (p : Equiv.Perm (ZMod n)) (hk : 2*k < n) (hb : banded p k)
    (h' : ZMod n → ℤ) (hh' : ∀ x, |h' x| ≤ k ∧ p x = x + (h' x : ZMod n)) :
    h' = signed p k := by
  funext x
  obtain ⟨h1, h2⟩ := hh' x
  obtain ⟨h3, h4⟩ := spec1 k p hb x
  have hc : ((h' x - signed p k x : ℤ) : ZMod n) = 0 := by
    rw [h2] at h4
    push_cast
    rw [add_left_cancel h4, sub_self]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  have hk' : (2*k : ℤ) < n := by exact_mod_cast hk
  have a1 := abs_le.mp h1
  have a3 := abs_le.mp h3
  have hlt : |h' x - signed p k x| < n := abs_lt.mpr ⟨by linarith, by linarith⟩
  have := Int.eq_zero_of_abs_lt_dvd hd hlt
  linarith

theorem sum_dvd (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) :
    (n:ℤ) ∣ ∑ x, signed p k x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hx : ∀ x, ((signed p k x : ℤ) : ZMod n) = p x - x := fun x => by
    have h := (spec1 k p hb x).2
    rw [h]; ring
  simp only [hx, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp p id)

theorem sum_eq (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) :
    ∑ x, signed p k x = (n:ℤ) * winding p k := by
  unfold winding
  exact (Int.mul_ediv_cancel' (sum_dvd k p hb)).symm

theorem wbound (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) :
    |winding p k| ≤ k := by
  have hs := sum_eq k p hb
  have hle : |∑ x, signed p k x| ≤ ∑ _x : ZMod n, (k:ℤ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (spec1 k p hb x).1)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, hs, abs_mul] at hle
  have hn : (0:ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [abs_of_pos hn, nsmul_eq_mul] at hle
  exact le_of_mul_le_mul_left hle hn

theorem phi_mod (g : ZMod n → ℝ) (m : ℕ) :
    ∑ i ∈ range m, g (i : ZMod n) =
      ((m / n : ℕ) : ℝ) * ∑ e, g e + ∑ i ∈ range (m % n), g (i : ZMod n) := by
  classical
  have hcycle : (∑ i ∈ range n, g (i : ZMod n)) = ∑ e, g e := by
    refine Finset.sum_bij (fun i _ => (i : ZMod n)) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_univ _
    · intro i hi j hj hij
      have hv := congrArg ZMod.val hij
      simpa only [ZMod.val_cast_of_lt (Finset.mem_range.mp hi),
        ZMod.val_cast_of_lt (Finset.mem_range.mp hj)] using hv
    · intro e he
      exact ⟨e.val, Finset.mem_range.mpr e.val_lt, ZMod.natCast_zmod_val e⟩
    · intro i hi
      rfl
  have hblocks : ∀ q : ℕ,
      (∑ i ∈ range (n * q), g (i : ZMod n)) = (q : ℝ) * (∑ e, g e) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hshift : (∑ i ∈ range n, g ((n * q + i : ℕ) : ZMod n)) =
          ∑ e, g e := by
        simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, zero_add] using hcycle
      rw [hshift, Nat.cast_succ]
      ring
  calc
    (∑ i ∈ range m, g (i : ZMod n)) =
        ∑ i ∈ range (n * (m / n) + m % n), g (i : ZMod n) := by
      rw [Nat.div_add_mod]
    _ = ((m / n : ℕ) : ℝ) * (∑ e, g e) +
        ∑ i ∈ range (m % n), g (i : ZMod n) := by
      rw [Finset.sum_range_add, hblocks]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

theorem key (k : ℕ) (p : Equiv.Perm (ZMod n)) (hk : 2*k < n) (hb : banded p k)
    (g : ZMod n → ℝ) :
    ∑ x, ∑ j ∈ range ((k:ℤ) - signed p k x).toNat, g (p x + (j : ZMod n)) =
      ((k:ℝ) - winding p k) * ∑ e, g e := by
  classical
  let S : ℝ := ∑ e, g e
  let Φ : ℕ → ℝ := fun m => ∑ i ∈ range m, g (i : ZMod n)
  let F : ZMod n → ℝ := fun x => (n : ℝ) * Φ x.val - (x.val : ℝ) * S
  have hphi (m : ℕ) :
      (n : ℝ) * Φ m = (m : ℝ) * S + F (m : ZMod n) := by
    have hd : ((m % n : ℕ) : ℝ) + (n : ℝ) * (m / n : ℕ) = m := by
      exact_mod_cast Nat.mod_add_div m n
    have hp := phi_mod g m
    change Φ m = ((m / n : ℕ) : ℝ) * S + Φ (m % n) at hp
    dsimp only [F]
    rw [ZMod.val_natCast, hp]
    nlinarith [congrArg (fun t : ℝ => t * S) hd]
  let L : ZMod n → ℕ := fun x => ((k : ℤ) - signed p k x).toNat
  let a : ZMod n → ℕ := fun x => ((x.val : ℤ) + n + signed p k x).toNat
  have hL (x : ZMod n) : (L x : ℤ) = (k : ℤ) - signed p k x := by
    apply Int.toNat_of_nonneg
    have hs := (abs_le.mp (spec1 k p hb x).1).2
    omega
  have ha (x : ZMod n) : (a x : ℤ) = (x.val : ℤ) + n + signed p k x := by
    apply Int.toNat_of_nonneg
    have hs := (abs_le.mp (spec1 k p hb x).1).1
    have hx : 0 ≤ (x.val : ℤ) := Int.natCast_nonneg _
    omega
  have hac (x : ZMod n) : (a x : ZMod n) = p x := by
    have hh := congrArg (fun t : ℤ => (t : ZMod n)) (ha x)
    push_cast at hh
    simpa only [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero,
      (spec1 k p hb x).2] using hh
  have hbc (x : ZMod n) : ((a x + L x : ℕ) : ZMod n) = x + (k : ZMod n) := by
    have hh : ((a x + L x : ℕ) : ℤ) = (x.val : ℤ) + n + k := by
      push_cast
      rw [ha x, hL x]
      ring
    have hc := congrArg (fun t : ℤ => (t : ZMod n)) hh
    push_cast at hc
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero] using hc
  have hstep (x : ZMod n) :
      (n : ℝ) * (∑ j ∈ range (L x), g (p x + (j : ZMod n))) =
        (L x : ℝ) * S + F (x + (k : ZMod n)) - F (p x) := by
    have ht : Φ (a x + L x) = Φ (a x) +
        ∑ j ∈ range (L x), g (p x + (j : ZMod n)) := by
      dsimp only [Φ]
      rw [Finset.sum_range_add]
      simp only [Nat.cast_add, hac]
    have hpa := hphi (a x)
    have hpb := hphi (a x + L x)
    rw [hac] at hpa
    rw [hbc, Nat.cast_add] at hpb
    nlinarith
  have hsumL : (∑ x, (L x : ℝ)) = (n : ℝ) * ((k : ℝ) - winding p k) := by
    have hs : (∑ x, (signed p k x : ℝ)) = (n : ℝ) * (winding p k : ℝ) := by
      exact_mod_cast sum_eq k p hb
    have hlr (x : ZMod n) : (L x : ℝ) = (k : ℝ) - (signed p k x : ℝ) := by
      exact_mod_cast hL x
    simp_rw [hlr]
    rw [Finset.sum_sub_distrib, hs]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hF : (∑ x : ZMod n, F (x + (k : ZMod n))) = ∑ x : ZMod n, F (p x) := by
    calc
      _ = ∑ x : ZMod n, F x := Equiv.sum_comp (Equiv.addRight (k : ZMod n)) F
      _ = _ := (Equiv.sum_comp p F).symm
  have htotal : (n : ℝ) * (∑ x, ∑ j ∈ range (L x), g (p x + (j : ZMod n))) =
      (n : ℝ) * (((k : ℝ) - winding p k) * S) := by
    rw [Finset.mul_sum]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsumL, hF]
    ring
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  exact mul_left_cancel₀ hn htotal

theorem part5 (k : ℕ) (p : Equiv.Perm (ZMod n)) (hk : 2*k < n) (hb : banded p k)
    (f : ZMod n → ℝ) :
    (∑ x, |f (x+(k:ZMod n))-f (p x)|) ≤ ((k:ℝ)-winding p k)*totalVariation f := by
  calc (∑ x, |f (x+(k:ZMod n))-f (p x)|)
        ≤ ∑ x, ∑ j ∈ range ((k:ℤ) - signed p k x).toNat,
            |f (p x + (j : ZMod n) + 1) - f (p x + (j : ZMod n))| := by
          apply Finset.sum_le_sum
          intro x _
          have e1 := (spec1 k p hb x).2
          have a1 := abs_le.mp (spec1 k p hb x).1
          have hnn : 0 ≤ (k:ℤ) - signed p k x := by linarith
          have hL : (((((k:ℤ) - signed p k x).toNat : ℕ) : ℤ)) = (k:ℤ) - signed p k x :=
            Int.toNat_of_nonneg hnn
          have hx : x + (k : ZMod n) = p x + ((((k:ℤ) - signed p k x).toNat : ℕ) : ZMod n) := by
            have h5 : ((((k:ℤ) - signed p k x).toNat : ℕ) : ZMod n) =
                ((((((k:ℤ) - signed p k x).toNat : ℕ) : ℤ)) : ZMod n) := (Int.cast_natCast _).symm
            rw [h5, hL, e1]; push_cast; ring
          rw [hx]
          have tel := Finset.sum_range_sub (fun j : ℕ => f (p x + (j : ZMod n)))
            ((k:ℤ) - signed p k x).toNat
          simp only [Nat.cast_succ, Nat.cast_zero, add_zero, ← add_assoc] at tel
          rw [← tel]
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ((k:ℝ)-winding p k)*totalVariation f := key k p hk hb (fun e => |f (e+1) - f e|)

def ind (n : ℕ) [NeZero n] (e : ZMod n) : ℝ := if e.val < n / 2 then 1 else 0

theorem ind_tv (h2 : 2 ≤ n) : totalVariation (ind n) = 2 := by
  have hn : n ≠ 0 := by omega
  have hm : 0 < n / 2 := by omega
  have hmn : n / 2 < n := by omega
  have hs : totalVariation (ind n) =
      ∑ i ∈ range n, |ind n ((i : ZMod n) + 1) - ind n (i : ZMod n)| := by
    symm
    simpa [totalVariation, hn] using
      (phi_mod (fun e : ZMod n => |ind n (e + 1) - ind n e|) n)
  rw [hs]
  trans ∑ i ∈ range n,
    ((if i = n / 2 - 1 then (1 : ℝ) else 0) +
      (if i = n - 1 then (1 : ℝ) else 0))
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n := mem_range.mp hi
    have hv : ((i : ZMod n) + 1).val = (i + 1) % n := by
      rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
    simp only [ind, hv, ZMod.val_natCast_of_lt hi']
    by_cases hl : i = n - 1
    · subst i
      have ha : n - 1 + 1 = n := by omega
      have hb : ¬ n - 1 < n / 2 := by omega
      have hc : n - 1 ≠ n / 2 - 1 := by omega
      simp [ha, hb, hc, hm]
    · have hs' : i + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hs']
      by_cases he : i = n / 2 - 1
      · have ha : i < n / 2 := by omega
        have hb : ¬ i + 1 < n / 2 := by omega
        simp only [if_pos ha, if_neg hb, if_pos he, if_neg hl]
        norm_num
      · by_cases ha : i < n / 2
        · have hb : i + 1 < n / 2 := by omega
          simp [he, hl, ha, hb]
        · have hb : ¬ i + 1 < n / 2 := by omega
          simp [he, hl, ha, hb]
  · rw [Finset.sum_add_distrib]
    have ha : n / 2 - 1 < n := by omega
    have hb : n - 1 < n := by omega
    norm_num [ha, hb]

theorem ind_term (k : ℕ) (h2 : 2 ≤ n) (h4 : 4*k ≤ n) (a : ZMod n) (L : ℕ) (hL : L ≤ 2*k) :
    |ind n (a + (L : ZMod n)) - ind n a| =
      ∑ j ∈ range L, |ind n (a + (j : ZMod n) + 1) - ind n (a + (j : ZMod n))| := by
  have hhalf : L ≤ n / 2 := by omega
  have hv (j : ℕ) (hj : j ≤ L) :
      (a + (j : ZMod n)).val = a.val + j ∨
      (a + (j : ZMod n)).val + n = a.val + j := by
    have hjn : j < n := by omega
    have hc : (j : ZMod n).val = j := ZMod.val_natCast_of_lt hjn
    by_cases hw : a.val + j < n
    · left
      rw [ZMod.val_add, hc, Nat.mod_eq_of_lt hw]
    · right
      have he := ZMod.val_add_val_of_le (a := a) (b := (j : ZMod n)) (by omega)
      omega
  have ht : (∑ j ∈ range L,
      (ind n (a + (j : ZMod n) + 1) - ind n (a + (j : ZMod n)))) =
      ind n (a + (L : ZMod n)) - ind n a := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, Nat.cast_zero, add_zero] using
      (Finset.sum_range_sub (fun j : ℕ => ind n (a + (j : ZMod n))) L)
  have hav : a.val < n := ZMod.val_lt a
  by_cases ha : a.val < n / 2
  · have hs (j : ℕ) (hj : j ∈ range L) :
        ind n (a + (j : ZMod n) + 1) - ind n (a + (j : ZMod n)) ≤ 0 := by
      have hj' : j < L := mem_range.mp hj
      have hv0 := hv j (by omega)
      have hv1 := hv (j + 1) (by omega)
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hv1
      have hb1 : (a + (j : ZMod n) + 1).val < n := ZMod.val_lt _
      unfold ind
      split_ifs <;> norm_num <;> omega
    have htneg : ind n (a + (L : ZMod n)) - ind n a ≤ 0 := by
      rw [← ht]
      exact Finset.sum_nonpos hs
    rw [abs_of_nonpos htneg]
    calc
      -(ind n (a + (L : ZMod n)) - ind n a) =
          ∑ j ∈ range L, -(ind n (a + (j : ZMod n) + 1) - ind n (a + (j : ZMod n))) := by
            rw [Finset.sum_neg_distrib, ht]
      _ = _ := Finset.sum_congr rfl (fun j hj => (abs_of_nonpos (hs j hj)).symm)
  · have hs (j : ℕ) (hj : j ∈ range L) :
        0 ≤ ind n (a + (j : ZMod n) + 1) - ind n (a + (j : ZMod n)) := by
      have hj' : j < L := mem_range.mp hj
      have hv0 := hv j (by omega)
      have hv1 := hv (j + 1) (by omega)
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hv1
      have hb1 : (a + (j : ZMod n) + 1).val < n := ZMod.val_lt _
      unfold ind
      split_ifs <;> norm_num <;> omega
    have htpos : 0 ≤ ind n (a + (L : ZMod n)) - ind n a := by
      rw [← ht]
      exact Finset.sum_nonneg hs
    rw [abs_of_nonneg htpos, ← ht]
    exact Finset.sum_congr rfl (fun j hj => (abs_of_nonneg (hs j hj)).symm)

theorem part6 (k : ℕ) (p : Equiv.Perm (ZMod n)) (hk : 2*k < n) (hb : banded p k)
    (h2 : 2 ≤ n) (h4 : 4*k ≤ n) :
    ∃ f : ZMod n → ℝ, (∀ x, f x=0 ∨ f x=1) ∧ totalVariation f=2 ∧
      (∑ x, |f (x+(k:ZMod n))-f (p x)|)=2*((k:ℝ)-winding p k) := by
  refine ⟨ind n, ?_, ind_tv h2, ?_⟩
  · intro x
    unfold ind
    split_ifs <;> simp
  · calc
      (∑ x, |ind n (x + (k : ZMod n)) - ind n (p x)|) =
          ∑ x, ∑ j ∈ range ((k : ℤ) - signed p k x).toNat,
            |ind n (p x + (j : ZMod n) + 1) - ind n (p x + (j : ZMod n))| := by
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨hs, hp⟩ := spec1 k p hb x
        obtain ⟨hlo, hhi⟩ := abs_le.mp hs
        have hn : 0 ≤ (k : ℤ) - signed p k x := by omega
        have hL : ((k : ℤ) - signed p k x).toNat ≤ 2 * k := by omega
        have hc : (((k : ℤ) - signed p k x).toNat : ZMod n) =
            (k : ZMod n) - (signed p k x : ZMod n) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Int.cast_sub, Int.cast_natCast]
        have he : x + (k : ZMod n) =
            p x + (((k : ℤ) - signed p k x).toNat : ZMod n) := by
          rw [hc, hp]
          ring
        rw [he]
        exact ind_term k h2 h4 (p x) _ hL
      _ = ((k : ℝ) - winding p k) * totalVariation (ind n) := by
        exact key k p hk hb (fun e => |ind n (e + 1) - ind n e|)
      _ = 2 * ((k : ℝ) - winding p k) := by
        rw [ind_tv h2]
        ring

theorem part7 (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k)
    (hw : winding p k = k) : ∀ x, p x = x + (k:ZMod n) := by
  have hs := sum_eq k p hb
  rw [hw] at hs
  have h0 : ∑ x, ((k:ℤ) - signed p k x) = 0 := by
    rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
  have hnn : ∀ x ∈ (univ : Finset (ZMod n)), 0 ≤ (k:ℤ) - signed p k x := fun x _ => by
    have := (abs_le.mp (spec1 k p hb x).1).2; linarith
  intro x
  have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 x (mem_univ x)
  have h' : signed p k x = k := by linarith
  rw [(spec1 k p hb x).2, h']
  push_cast; rfl

theorem part8 (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) (m : ℕ) :
    (∀ x, (p^m) x = x+(accumulated p (signed p k) m x : ZMod n)) ∧
      (∀ x, |accumulated p (signed p k) m x| ≤ (m:ℤ)*k) ∧
      sumDisplacement (accumulated p (signed p k) m)=(n:ℤ)*(m*winding p k) := by
  induction m with
  | zero =>
      simp [accumulated, sumDisplacement]
  | succ m ih =>
      refine ⟨?_, ?_, ?_⟩
      · intro x
        change (p ^ (m + 1)) x =
          x + ((accumulated p (signed p k) m x + signed p k ((p ^ m) x) : ℤ) : ZMod n)
        calc
          (p ^ (m + 1)) x = p ((p ^ m) x) := by
            rw [pow_succ']
            rfl
          _ = (p ^ m) x + (signed p k ((p ^ m) x) : ZMod n) :=
            (spec1 k p hb ((p ^ m) x)).2
          _ = (x + (accumulated p (signed p k) m x : ZMod n)) +
              (signed p k ((p ^ m) x) : ZMod n) :=
            congrArg (fun y : ZMod n => y + (signed p k ((p ^ m) x) : ZMod n)) (ih.1 x)
          _ = _ := by rw [Int.cast_add, add_assoc]
      · intro x
        change |accumulated p (signed p k) m x + signed p k ((p ^ m) x)| ≤
          ((m + 1 : ℕ) : ℤ) * k
        calc
          |accumulated p (signed p k) m x + signed p k ((p ^ m) x)| ≤
              |accumulated p (signed p k) m x| + |signed p k ((p ^ m) x)| := abs_add_le _ _
          _ ≤ (m : ℤ) * k + k := add_le_add (ih.2.1 x) (spec1 k p hb ((p ^ m) x)).1
          _ = _ := by push_cast; ring
      · change (∑ x, (accumulated p (signed p k) m x + signed p k ((p ^ m) x))) =
          (n : ℤ) * (((m + 1 : ℕ) : ℤ) * winding p k)
        rw [Finset.sum_add_distrib]
        change sumDisplacement (accumulated p (signed p k) m) +
          (∑ x, signed p k ((p ^ m) x)) = _
        rw [ih.2.2, Equiv.sum_comp (p ^ m) (signed p k), sum_eq k p hb]
        push_cast
        ring

theorem cmp_eq (k : ℕ) (p : Equiv.Perm (ZMod n)) (hb : banded p k) (y : ZMod n) :
    comparePerm p k y = y + (gap p k y : ZMod n) := by
  have e1 := (spec1 k p hb (p.symm y)).2
  have a1 := abs_le.mp (spec1 k p hb (p.symm y)).1
  rw [Equiv.apply_symm_apply] at e1
  have hnn : 0 ≤ (k:ℤ) - signed p k (p.symm y) := by linarith
  have hc : ((((k:ℤ) - signed p k (p.symm y)).toNat : ℕ) : ZMod n) =
      (((k:ℤ) - signed p k (p.symm y) : ℤ) : ZMod n) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  show p.symm y + (k : ZMod n) = y + ((((k:ℤ) - signed p k (p.symm y)).toNat : ℕ) : ZMod n)
  rw [hc]
  generalize p.symm y = z at e1 ⊢
  rw [e1]; push_cast; ring

theorem cover_unique (k : ℕ) (p : Equiv.Perm (ZMod n)) (hk : 2*k < n) (hb : banded p k)
    (hw : winding p k = (k:ℤ) - 1) (y y' : ZMod n) (j j' : ℕ)
    (hj : j < gap p k y) (hj' : j' < gap p k y') (he : y + (j : ZMod n) = y' + (j' : ZMod n)) :
    y = y' ∧ j = j' := by
  classical
  let g : ZMod n → ℝ := fun e => if e = y + (j : ZMod n) then 1 else 0
  let L : ZMod n → ℕ := fun x => ((k : ℤ) - signed p k x).toNat
  let S : ZMod n → ℝ := fun x => ∑ i ∈ range (L x), g (p x + (i : ZMod n))
  have hg : ∑ e, g e = 1 := by simp [g]
  have hg0 : ∀ e, 0 ≤ g e := by
    intro e
    simp only [g]
    split <;> norm_num
  have hS0 : ∀ x, 0 ≤ S x := by
    intro x
    exact Finset.sum_nonneg fun i _ => hg0 _
  have hc : (k : ℝ) - winding p k = 1 := by
    rw [hw]
    push_cast
    ring
  have ht : (∑ x, S x) = 1 := by
    dsimp [S, L]
    rw [key k p hk hb g, hc, hg, one_mul]
  have hit : ∀ (a : ZMod n) (i : ℕ), a + (i : ZMod n) = y + (j : ZMod n) →
      g (p (p.symm a) + (i : ZMod n)) = 1 := by
    intro a i hi
    simp [g, hi]
  have hone : ∀ (a : ZMod n) (i : ℕ), i < gap p k a →
      a + (i : ZMod n) = y + (j : ZMod n) → 1 ≤ S (p.symm a) := by
    intro a i hi heq
    have hm : i ∈ range (L (p.symm a)) := Finset.mem_range.mpr hi
    calc
      1 = g (p (p.symm a) + (i : ZMod n)) := (hit a i heq).symm
      _ ≤ S (p.symm a) := Finset.single_le_sum (fun (t : ℕ) _ => hg0 (p (p.symm a) + (t : ZMod n))) hm
  have hy : y = y' := by
    by_contra hne
    have hne' : p.symm y ≠ p.symm y' := fun h => hne (p.symm.injective h)
    have htwo : S (p.symm y) + S (p.symm y') ≤ ∑ x, S x :=
      Finset.add_le_sum (fun x _ => hS0 x) (Finset.mem_univ _) (Finset.mem_univ _) hne'
    have h1 := hone y j hj rfl
    have h2 := hone y' j' hj' he.symm
    linarith
  refine ⟨hy, ?_⟩
  subst y'
  by_contra hne
  have hm : j ∈ range (L (p.symm y)) := Finset.mem_range.mpr hj
  have hm' : j' ∈ range (L (p.symm y)) := Finset.mem_range.mpr hj'
  have htwo : g (p (p.symm y) + (j : ZMod n)) +
      g (p (p.symm y) + (j' : ZMod n)) ≤ S (p.symm y) :=
    Finset.add_le_sum (fun (i : ℕ) _ => hg0 (p (p.symm y) + (i : ZMod n))) hm hm' hne
  have hu : S (p.symm y) ≤ ∑ x, S x :=
    Finset.single_le_sum (fun x _ => hS0 x) (Finset.mem_univ _)
  rw [hit y j rfl, hit y j' he.symm] at htwo
  linarith

theorem cover_exists (k : ℕ) (p : Equiv.Perm (ZMod n)) (hk : 2*k < n) (hb : banded p k)
    (hw : winding p k = (k:ℤ) - 1) (e : ZMod n) :
    ∃ y : ZMod n, ∃ j : ℕ, j < gap p k y ∧ y + (j : ZMod n) = e := by
  classical
  by_contra h
  have hz :
      (∑ x : ZMod n, ∑ j ∈ range ((k : ℤ) - signed p k x).toNat,
        if p x + (j : ZMod n) = e then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro j hj
    apply if_neg
    intro he
    apply h
    refine ⟨p x, j, ?_, he⟩
    simpa only [gap, Equiv.symm_apply_apply] using (Finset.mem_range.mp hj)
  have hs : (∑ z : ZMod n, if z = e then (1 : ℝ) else 0) = 1 := by
    simp
  have ht := key k p hk hb (fun z => if z = e then (1 : ℝ) else 0)
  change (∑ x : ZMod n, ∑ j ∈ range ((k : ℤ) - signed p k x).toNat,
    if p x + (j : ZMod n) = e then (1 : ℝ) else 0) =
    ((k : ℝ) - winding p k) * (∑ z : ZMod n, if z = e then (1 : ℝ) else 0) at ht
  rw [hz, hs, hw] at ht
  push_cast at ht
  linarith

theorem part9b (k : ℕ) (p : Equiv.Perm (ZMod n)) (hk : 2*k < n) (hb : banded p k)
    (hw : winding p k = (k:ℤ) - 1) :
    ∀ x (j : ℕ), 0<j → j<gap p k x → comparePerm p k (x+(j:ZMod n))=x+(j:ZMod n) := by
  intro x j hj0 hj
  rw [cmp_eq k p hb]
  have hg : gap p k (x + (j : ZMod n)) = 0 := by
    by_contra hne
    have := cover_unique k p hk hb hw x (x + (j : ZMod n)) j 0 hj (Nat.pos_of_ne_zero hne) (by simp)
    omega
  rw [hg]; simp

theorem part9a (k : ℕ) (p : Equiv.Perm (ZMod n)) (hk : 2*k < n) (hb : banded p k)
    (hw : winding p k = (k:ℤ) - 1) : (comparePerm p k).IsCycle := by
  classical
  have hbound (y : ZMod n) : gap p k y < n := by
    have hs := (abs_le.mp (spec1 k p hb (p.symm y)).1).1
    unfold gap
    omega
  have hreach : ∀ d : ℕ, ∀ y z : ZMod n,
      comparePerm p k y ≠ y → comparePerm p k z ≠ z →
      z = y + (d : ZMod n) → ∃ i : ℕ, (comparePerm p k ^ i) y = z := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro y z hy hz he
      by_cases hd : d = 0
      · refine ⟨0, ?_⟩
        simpa [hd] using he.symm
      by_cases hlt : d < gap p k y
      · exfalso
        apply hz
        rw [he]
        exact part9b k p hk hb hw y d (Nat.pos_of_ne_zero hd) hlt
      have hg : 0 < gap p k y := by
        by_contra hn
        have hg0 : gap p k y = 0 := by omega
        apply hy
        rw [cmp_eq k p hb y, hg0]
        simp
      have hle : gap p k y ≤ d := by omega
      have hy' : comparePerm p k (comparePerm p k y) ≠ comparePerm p k y := by
        intro h
        exact hy ((comparePerm p k).injective h)
      have he' : z = comparePerm p k y + ((d - gap p k y : ℕ) : ZMod n) := by
        rw [he, cmp_eq k p hb y, Nat.cast_sub hle]
        ring
      obtain ⟨i, hi⟩ := ih (d - gap p k y) (by omega)
        (comparePerm p k y) z hy' hz he'
      refine ⟨i + 1, ?_⟩
      simpa [pow_succ, Equiv.Perm.mul_apply] using hi
  obtain ⟨y, j, hj, _⟩ := cover_exists k p hk hb hw 0
  have hy : comparePerm p k y ≠ y := by
    intro he
    have hz : (gap p k y : ZMod n) = 0 := by
      apply add_left_cancel (a := y)
      simpa only [add_zero] using (cmp_eq k p hb y).symm.trans he
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (hbound y)] at hv
    simp only [ZMod.val_zero] at hv
    omega
  refine ⟨y, hy, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := hreach (z - y).val y z hy hz (by simp)
  exact ⟨(i : ℤ), by simpa only [zpow_natCast] using hi⟩

end MO366137

theorem OMA.solution : type_of% @OMA.S_mo_366137.main := by
  intro n k _ p hk hb
  exact ⟨fun x => MO366137.spec1 k p hb x, fun h' hh' => MO366137.uniq1 k p hk hb h' hh',
    MO366137.sum_eq k p hb, MO366137.wbound k p hb, MO366137.part5 k p hk hb,
    fun h2 h4 => MO366137.part6 k p hk hb h2 h4, MO366137.part7 k p hb,
    MO366137.part8 k p hb, fun hw => ⟨MO366137.part9a k p hk hb hw, MO366137.part9b k p hk hb hw⟩⟩
