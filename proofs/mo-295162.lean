import OMAStatements.S_mo_295162

namespace OMA.Sol295162

open OMA.S_mo_295162

section Shared

variable {G : Type*} [Group G]

/-- Every prime dividing the group order divides the order of `x`. -/
def Full (x : G) : Prop := ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∣ orderOf x

/-- The non-identity leaves of the coprime graph. -/
def LSet (G : Type*) [Group G] : Set G := {x | x ≠ 1 ∧ Full x}

theorem mem_LSet {x : G} : x ∈ LSet G ↔ x ≠ 1 ∧ Full x := Iff.rfl

/-- Membership in `LSet` depends only on the order. -/
theorem mem_LSet_of_orderOf_eq {x y : G} (hx : x ∈ LSet G) (h : orderOf y = orderOf x) :
    y ∈ LSet G := by
  refine ⟨?_, fun p hp hpG => h ▸ hx.2 p hp hpG⟩
  intro hy1
  rw [hy1, orderOf_one] at h
  exact hx.1 (orderOf_eq_one_iff.mp h.symm)

/-- When exactly the primes `p ≠ q` divide the group order, membership in `LSet` is
`p * q ∣ orderOf x`. -/
theorem mem_LSet_iff_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hP : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = p ∨ s = q)
    (hpG : p ∣ Nat.card G) (hqG : q ∣ Nat.card G) (x : G) :
    x ∈ LSet G ↔ p * q ∣ orderOf x := by
  constructor
  · rintro ⟨-, hx⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).mpr hpq)
      (hx p hp hpG) (hx q hq hqG)
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [orderOf_one, Nat.dvd_one] at h
      exact hp.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h)
    · intro s hs hsG
      rcases hP s hs hsG with rfl | rfl
      · exact (Dvd.intro _ rfl).trans h
      · exact (Dvd.intro_left _ rfl).trans h

end Shared

section W1

variable {G : Type*} [Group G]

namespace P1

theorem mem_nbr {x y : G} :
    y ∈ (coprimeGraph G).neighborSet x ↔ x ≠ y ∧ Nat.Coprime (orderOf x) (orderOf y) :=
  Iff.rfl

theorem nbr_one [Finite G] :
    ((coprimeGraph G).neighborSet (1 : G)).ncard = Nat.card G - 1 := by
  have h : (coprimeGraph G).neighborSet (1 : G) = Set.univ \ {1} := by
    ext y
    rw [mem_nbr, orderOf_one, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨Set.mem_univ _, fun h => h1 h.symm⟩
    · rintro ⟨-, h1⟩
      exact ⟨fun h => h1 h.symm, Nat.coprime_one_left _⟩
  rw [h, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ]

theorem nbr_full [Finite G] {x : G} (hx1 : x ≠ 1) (hx : Full x) :
    (coprimeGraph G).neighborSet x = {1} := by
  ext y
  rw [mem_nbr, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hc⟩
    by_contra hy
    have hoy : orderOf y ≠ 1 := fun h => hy (orderOf_eq_one_iff.mp h)
    obtain ⟨s, hs, hsy⟩ := Nat.exists_prime_and_dvd hoy
    have hsG : s ∣ Nat.card G := hsy.trans (orderOf_dvd_natCard y)
    have hsx := hx s hs hsG
    exact hs.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc hsx hsy)
  · rintro rfl
    refine ⟨hx1, ?_⟩
    rw [orderOf_one]
    exact Nat.coprime_one_right _

theorem nbr_notfull [Finite G] {x : G} (hx1 : x ≠ 1) (hx : ¬ Full x) :
    2 ≤ ((coprimeGraph G).neighborSet x).ncard := by
  simp only [Full, not_forall] at hx
  obtain ⟨p, hp, hpG, hpx⟩ := hx
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p (hp := ⟨hp⟩) hpG
  have hy1 : (1 : G) ≠ y := by
    rintro rfl
    rw [orderOf_one] at hy
    exact hp.one_lt.ne hy
  have hxy : x ≠ y := by
    rintro rfl
    exact hpx (hy ▸ dvd_refl _)
  have hsub : ({1, y} : Set G) ⊆ (coprimeGraph G).neighborSet x := by
    intro z hz
    rcases hz with rfl | hz
    · refine ⟨hx1, ?_⟩
      rw [orderOf_one]
      exact Nat.coprime_one_right _
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨hxy, ?_⟩
      rw [hy]
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpx).symm
  calc 2 = ({1, y} : Set G).ncard := (Set.ncard_pair hy1).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

end P1

/-- W1: leaves of the coprime graph. -/
theorem leaf_iff [Finite G] (x : G) :
    ((coprimeGraph G).neighborSet x).ncard = 1 ↔ (x = 1 ∧ Nat.card G = 2) ∨ x ∈ LSet G := by
  by_cases hx1 : x = 1
  · subst hx1
    rw [P1.nbr_one]
    have hpos : 0 < Nat.card G := Nat.card_pos
    have h1L : (1 : G) ∉ LSet G := fun h => h.1 rfl
    constructor
    · intro h
      left
      exact ⟨rfl, by omega⟩
    · rintro (⟨-, h⟩ | h)
      · omega
      · exact absurd h h1L
  · by_cases hF : Full x
    · rw [P1.nbr_full hx1 hF, Set.ncard_singleton]
      constructor
      · intro _
        right
        exact ⟨hx1, hF⟩
      · intro _
        rfl
    · have h2 := P1.nbr_notfull hx1 hF
      constructor
      · intro h
        omega
      · rintro (⟨h, -⟩ | h)
        · exact absurd h hx1
        · exact absurd h.2 hF

/-- W1: the leaf count. -/
theorem numLeaves_eq (G : Type*) [Group G] [Finite G] :
    numLeaves G = (if Nat.card G = 2 then 1 else 0) + (LSet G).ncard := by
  unfold numLeaves
  have hset : {x : G | ((coprimeGraph G).neighborSet x).ncard = 1} =
      {x : G | x = 1 ∧ Nat.card G = 2} ∪ LSet G := by
    ext x
    exact leaf_iff x
  rw [hset]
  have h1L : (1 : G) ∉ LSet G := fun h => h.1 rfl
  split_ifs with h2
  · have he : {x : G | x = 1 ∧ Nat.card G = 2} = {1} := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, h2⟩⟩
    rw [he, Set.singleton_union, Set.ncard_insert_of_notMem h1L]
    omega
  · have he : {x : G | x = 1 ∧ Nat.card G = 2} = ∅ := by
      ext x
      exact ⟨fun h => h2 h.2, fun h => h.elim⟩
    rw [he, Set.empty_union, zero_add]

end W1

section W2

variable {G : Type*} [Group G]

namespace W2

theorem even_card_of_inv_free (n : ℕ) : ∀ s : Finset G, s.card = n → (∀ x ∈ s, x⁻¹ ∈ s) →
    (∀ x ∈ s, x⁻¹ ≠ x) → Even s.card := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hsn hinv hne
    rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · rw [hs, Finset.card_empty]
      exact ⟨0, rfl⟩
    · have hxi : x⁻¹ ∈ s.erase x := Finset.mem_erase.mpr ⟨hne x hx, hinv x hx⟩
      have h2 : 1 < s.card := Finset.one_lt_card.mpr ⟨x, hx, x⁻¹, hinv x hx, (hne x hx).symm⟩
      have hcard : ((s.erase x).erase x⁻¹).card + 2 = s.card := by
        rw [Finset.card_erase_of_mem hxi, Finset.card_erase_of_mem hx]
        omega
      have hev : Even ((s.erase x).erase x⁻¹).card := by
        refine ih _ (by omega) _ rfl ?_ ?_
        · intro y hy
          rw [Finset.mem_erase, Finset.mem_erase] at hy ⊢
          obtain ⟨hy1, hy2, hy3⟩ := hy
          refine ⟨?_, ?_, hinv y hy3⟩
          · intro h
            exact hy2 (inv_inj.mp h)
          · intro h
            exact hy1 (inv_eq_iff_eq_inv.mp h)
        · intro y hy
          exact hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      rw [← hcard]
      exact hev.add even_two

end W2

/-- W2: groups of prime power order (or trivial). -/
theorem LSet_ncard_of_unique_prime [Finite G] (p : ℕ)
    (h : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = p) : (LSet G).ncard = Nat.card G - 1 := by
  have hL : LSet G = Set.univ \ {1} := by
    ext x
    rw [Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨Set.mem_univ _, hx.1⟩
    · rintro ⟨-, hx⟩
      refine ⟨hx, ?_⟩
      intro s hs hsG
      have hx1 : orderOf x ≠ 1 := fun h1 => hx (orderOf_eq_one_iff.mp h1)
      obtain ⟨r, hr, hrx⟩ := Nat.exists_prime_and_dvd hx1
      have hr' := h r hr (hrx.trans (orderOf_dvd_natCard x))
      rw [h s hs hsG, ← hr']
      exact hrx
  rw [hL, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ]

/-- W2: with two distinct primes, inversion pairs up `LSet`. -/
theorem LSet_even [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpG : p ∣ Nat.card G) (hqG : q ∣ Nat.card G) : Even (LSet G).ncard := by
  classical
  have hfin : (LSet G).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  apply W2.even_card_of_inv_free _ _ rfl
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact mem_LSet_of_orderOf_eq hx (orderOf_inv x)
  · intro x hx hxx
    rw [Set.Finite.mem_toFinset] at hx
    have hsq : x ^ 2 = 1 := by
      have := inv_mul_cancel x
      rw [hxx] at this
      rw [pow_two]
      exact this
    have h2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((hx.2 p hp hpG).trans h2)
    have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((hx.2 q hq hqG).trans h2)
    exact hpq (by omega)

end W2

section W3

variable {G : Type*} [Group G]

namespace P3

theorem bad {n d : ℕ} (hn : 0 < n) (ht : Nat.totient n ≤ 4) (hd : d ∣ n)
    (h : 4 < Nat.totient d) : False := by
  have := Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hd)
  omega

theorem prime_small {n s : ℕ} (hn : 0 < n) (ht : Nat.totient n ≤ 4) (hs : s.Prime)
    (hsn : s ∣ n) : s = 2 ∨ s = 3 ∨ s = 5 := by
  have h1 := Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hsn)
  rw [Nat.totient_prime hs] at h1
  have h2 := hs.two_le
  have h3 : s ≤ 5 := by omega
  interval_cases s
  · left; rfl
  · right; left; rfl
  · exact absurd hs (by norm_num)
  · right; right; rfl

end P3

/-- W3: the generators of `zpowers x` all lie in `LSet`. -/
theorem totient_le_ncard [Finite G] {x : G} (hx : x ∈ LSet G) :
    Nat.totient (orderOf x) ≤ (LSet G).ncard := by
  classical
  rw [Nat.totient_eq_card_coprime]
  set s := (Finset.range (orderOf x)).filter (fun a => (orderOf x).Coprime a) with hs
  have hinj : Set.InjOn (fun k : ℕ => x ^ k) (s : Set ℕ) := by
    refine (pow_injOn_Iio_orderOf (x := x)).mono ?_
    intro a ha
    exact Set.mem_Iio.mpr (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro y hy
  rw [Finset.mem_coe, Finset.mem_image] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  exact mem_LSet_of_orderOf_eq hx (Nat.Coprime.orderOf_pow (Finset.mem_filter.mp hk).2)

/-- W3: small totient with two distinct prime factors. -/
theorem totient_small {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) (ht : Nat.totient n ≤ 4) : n = 6 ∨ n = 10 ∨ n = 12 := by
  have key : ∀ d, d ∣ n → 4 < Nat.totient d → False := fun d hd h => P3.bad hn ht hd h
  have hsm : ∀ s, s.Prime → s ∣ n → s = 2 ∨ s = 3 ∨ s = 5 :=
    fun s hs hsn => P3.prime_small hn ht hs hsn
  have h15 : ¬ 15 ∣ n := fun h => key 15 h (by decide)
  have h2 : 2 ∣ n := by
    rcases hsm p hp hpn with rfl | rfl | rfl
    · exact hpn
    · rcases hsm q hq hqn with rfl | rfl | rfl
      · exact hqn
      · exact absurd rfl hpq
      · exact (h15 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hpn hqn)).elim
    · rcases hsm q hq hqn with rfl | rfl | rfl
      · exact hqn
      · exact (h15 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hqn hpn)).elim
      · exact absurd rfl hpq
  have h35 : 3 ∣ n ∨ 5 ∣ n := by
    rcases hsm p hp hpn with rfl | rfl | rfl
    · rcases hsm q hq hqn with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact Or.inl hqn
      · exact Or.inr hqn
    · exact Or.inl hpn
    · exact Or.inr hpn
  rcases h35 with h3 | h5
  · obtain ⟨m, rfl⟩ : 2 * 3 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3
    by_cases hm : m = 1
    · subst hm
      left; rfl
    · obtain ⟨s, hs, hsm'⟩ := Nat.exists_prime_and_dvd hm
      rcases hsm s hs (hsm'.mul_left _) with rfl | rfl | rfl
      · obtain ⟨m', rfl⟩ := hsm'
        by_cases hm' : m' = 1
        · subst hm'
          right; right; rfl
        · obtain ⟨t, ht', htm⟩ := Nat.exists_prime_and_dvd hm'
          rcases hsm t ht' ((htm.mul_left 2).mul_left _) with rfl | rfl | rfl
          · exact (key _ (mul_dvd_mul_left _ (mul_dvd_mul_left 2 htm)) (by decide)).elim
          · exact (key _ (mul_dvd_mul_left _ (mul_dvd_mul_left 2 htm)) (by decide)).elim
          · exact (key _ (mul_dvd_mul_left _ (mul_dvd_mul_left 2 htm)) (by decide)).elim
      · exact (key _ (mul_dvd_mul_left _ hsm') (by decide)).elim
      · exact (key _ (mul_dvd_mul_left _ hsm') (by decide)).elim
  · obtain ⟨m, rfl⟩ : 2 * 5 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h5
    by_cases hm : m = 1
    · subst hm
      right; left; rfl
    · obtain ⟨s, hs, hsm'⟩ := Nat.exists_prime_and_dvd hm
      rcases hsm s hs (hsm'.mul_left _) with rfl | rfl | rfl
      · exact (key _ (mul_dvd_mul_left _ hsm') (by decide)).elim
      · exact (key _ (mul_dvd_mul_left _ hsm') (by decide)).elim
      · exact (key _ (mul_dvd_mul_left _ hsm') (by decide)).elim

end W3

section W4

variable {G : Type*} [Group G]

namespace P4

theorem pw {x : G} (hx : orderOf x = 6) (n k : ℕ) (hk : n % 6 = k) : x ^ n = x ^ k := by
  rw [← hk, ← hx, pow_mod_orderOf]

theorem ppow {x : G} (hx : orderOf x = 6) (i m k : ℕ) (hk : i * m % 6 = k) :
    (x ^ i) ^ m = x ^ k := by
  rw [← pow_mul, pw hx (i * m) k hk]

theorem mpow {a b : G} (h : Commute a b) (ha : orderOf a = 6) (hb : orderOf b = 6)
    (i j m k l : ℕ) (hk : i * m % 6 = k) (hl : j * m % 6 = l) :
    (a ^ i * b ^ j) ^ m = a ^ k * b ^ l := by
  rw [(h.pow_pow i j).mul_pow, ppow ha i m k hk, ppow hb j m l hl]

theorem inv5 {x : G} (hx : orderOf x = 6) : x⁻¹ = x ^ 5 := by
  apply inv_eq_of_mul_eq_one_right
  have h6 : x ^ 6 = 1 := hx ▸ pow_orderOf_eq_one x
  rw [← h6, ← pow_succ']

theorem ne1 {x : G} (hx : orderOf x = 6) (n : ℕ) (hn : ¬ 6 ∣ n) : x ^ n ≠ 1 := by
  intro h
  exact hn (hx ▸ orderOf_dvd_of_pow_eq_one h)

theorem order6 {c : G} (h6 : c ^ 6 = 1) (h2 : c ^ 2 ≠ 1) (h3 : c ^ 3 ≠ 1) :
    orderOf c = 6 := by
  have hd : orderOf c ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have h2' : ¬ orderOf c ∣ 2 := fun h => h2 (orderOf_dvd_iff_pow_eq_one.mp h)
  have h3' : ¬ orderOf c ∣ 3 := fun h => h3 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hle : orderOf c ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  have hpos : 0 < orderOf c := Nat.pos_of_dvd_of_pos hd (by norm_num)
  generalize orderOf c = n at hd h2' h3' hle hpos ⊢
  interval_cases n
  all_goals omega

theorem conj_order (x y : G) : orderOf (y * x * y⁻¹) = orderOf x := by
  rw [← MulAut.conj_apply]
  exact (MulAut.conj y).orderOf_eq x

theorem commute_of {a b : G} (ha : orderOf a = 6) (hb : orderOf b = 6) (hba : b ≠ a)
    (hba' : b ≠ a⁻¹) (hall : ∀ y : G, orderOf y = 6 → y = a ∨ y = a⁻¹ ∨ y = b ∨ y = b⁻¹) :
    Commute a b := by
  have h1 : b * a * b⁻¹ = a ∨ b * a * b⁻¹ = a⁻¹ := by
    rcases hall _ ((conj_order a b).trans ha) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      apply hba
      have h' : b * a = b * b := mul_inv_eq_iff_eq_mul.mp h
      exact (mul_left_cancel h').symm
    · exfalso
      apply hba'
      have h' : b * a = b⁻¹ * b := mul_inv_eq_iff_eq_mul.mp h
      rw [inv_mul_cancel] at h'
      exact mul_eq_one_iff_eq_inv.mp h'
  have h2 : a * b * a⁻¹ = b ∨ a * b * a⁻¹ = b⁻¹ := by
    rcases hall _ ((conj_order b a).trans hb) with h | h | h | h
    · exfalso
      apply hba
      have h' : a * b = a * a := mul_inv_eq_iff_eq_mul.mp h
      exact mul_left_cancel h'
    · exfalso
      apply hba'
      have h' : a * b = a⁻¹ * a := mul_inv_eq_iff_eq_mul.mp h
      rw [inv_mul_cancel] at h'
      exact (mul_eq_one_iff_inv_eq.mp h').symm
    · exact Or.inl h
    · exact Or.inr h
  rcases h1 with e1 | e1
  · exact (mul_inv_eq_iff_eq_mul.mp e1).symm
  rcases h2 with e2 | e2
  · exact mul_inv_eq_iff_eq_mul.mp e2
  exfalso
  have f1 : b * a = a⁻¹ * b := mul_inv_eq_iff_eq_mul.mp e1
  have f2 : a * b = b⁻¹ * a := mul_inv_eq_iff_eq_mul.mp e2
  have s1 : a * a = b * b := by
    calc a * a = a * (b * (a * b)) := by rw [f2]; group
      _ = a * ((b * a) * b) := by rw [mul_assoc b a b]
      _ = b * b := by rw [f1]; group
  have s2 : a * (a * a) = a⁻¹ := by
    calc a * (a * a) = a * (b * b) := by rw [s1]
      _ = (a * b) * b := by rw [mul_assoc]
      _ = b⁻¹ * a * b := by rw [f2]
      _ = b⁻¹ * (a * b) := by rw [mul_assoc]
      _ = b⁻¹ * (b⁻¹ * a) := by rw [f2]
      _ = (b * b)⁻¹ * a := by group
      _ = (a * a)⁻¹ * a := by rw [s1]
      _ = a⁻¹ := by group
  have h4 : a ^ 4 = 1 := by
    calc a ^ 4 = a * (a * (a * a)) := by
          rw [pow_succ, pow_succ, pow_succ, pow_one]
          simp only [mul_assoc]
      _ = a * a⁻¹ := by rw [s2]
      _ = 1 := mul_inv_cancel a
  exact ne1 ha 4 (by norm_num) h4

end P4

/-- W4a: two cyclic subgroups of order 6 cannot hold all elements of order 6. -/
theorem ab_false {a b : G} (ha : orderOf a = 6) (hb : orderOf b = 6) (hba : b ≠ a)
    (hba' : b ≠ a⁻¹) (hall : ∀ y : G, orderOf y = 6 → y = a ∨ y = a⁻¹ ∨ y = b ∨ y = b⁻¹) :
    False := by
  have hc : Commute a b := P4.commute_of ha hb hba hba' hall
  have ha6 : a ^ 6 = 1 := ha ▸ pow_orderOf_eq_one a
  have hb6 : b ^ 6 = 1 := hb ▸ pow_orderOf_eq_one b
  rw [P4.inv5 ha] at hall hba'
  rw [P4.inv5 hb] at hall
  by_cases h33 : a ^ 3 = b ^ 3
  · have hc3 : (a ^ 5 * b ^ 2) ^ 3 = a ^ 3 * b ^ 0 :=
      P4.mpow hc ha hb 5 2 3 3 0 (by norm_num) (by norm_num)
    rw [pow_zero, mul_one] at hc3
    have hc2 : (a ^ 5 * b ^ 2) ^ 2 = a ^ 4 * b ^ 4 :=
      P4.mpow hc ha hb 5 2 2 4 4 (by norm_num) (by norm_num)
    have hc6 : (a ^ 5 * b ^ 2) ^ 6 = 1 := by
      rw [P4.mpow hc ha hb 5 2 6 0 0 (by norm_num) (by norm_num), pow_zero, pow_zero, mul_one]
    have hbe : b = a ^ 3 * b ^ 4 := by
      calc b = b ^ 7 := by rw [P4.pw hb 7 1 (by norm_num), pow_one]
        _ = b ^ 3 * b ^ 4 := by rw [← pow_add]
        _ = a ^ 3 * b ^ 4 := by rw [h33]
    have hA : a ^ 3 * a ^ 4 = a := by
      rw [← pow_add, P4.pw ha (3 + 4) 1 (by norm_num), pow_one]
    have h2 : (a ^ 5 * b ^ 2) ^ 2 ≠ 1 := by
      rw [hc2]
      intro H
      have e : b ^ 4 = a ^ 2 := by
        calc b ^ 4 = a ^ 6 * b ^ 4 := by rw [ha6, one_mul]
          _ = a ^ 2 * (a ^ 4 * b ^ 4) := by rw [← mul_assoc, ← pow_add]
          _ = a ^ 2 := by rw [H, mul_one]
      apply hba'
      rw [hbe, e, ← pow_add]
    have h3 : (a ^ 5 * b ^ 2) ^ 3 ≠ 1 := by
      rw [hc3]
      exact P4.ne1 ha 3 (by norm_num)
    rcases hall _ (P4.order6 hc6 h2 h3) with e | e | e | e
    · rw [e] at hc2
      have e4 : b ^ 4 = a ^ 4 := by
        calc b ^ 4 = a ^ 6 * b ^ 4 := by rw [ha6, one_mul]
          _ = a ^ 2 * (a ^ 4 * b ^ 4) := by rw [← mul_assoc, ← pow_add]
          _ = a ^ 2 * a ^ 2 := by rw [← hc2]
          _ = a ^ 4 := by rw [← pow_add]
      apply hba
      rw [hbe, e4, hA]
    · rw [e, P4.ppow ha 5 2 4 (by norm_num)] at hc2
      exact P4.ne1 hb 4 (by norm_num) (mul_eq_left.mp hc2.symm)
    · rw [e] at hc2
      have e4 : a ^ 4 = b ^ 4 := by
        calc a ^ 4 = a ^ 4 * b ^ 6 := by rw [hb6, mul_one]
          _ = a ^ 4 * b ^ 4 * b ^ 2 := by rw [mul_assoc, ← pow_add]
          _ = b ^ 2 * b ^ 2 := by rw [← hc2]
          _ = b ^ 4 := by rw [← pow_add]
      apply hba
      rw [hbe, ← e4, hA]
    · rw [e, P4.ppow hb 5 2 4 (by norm_num)] at hc2
      exact P4.ne1 ha 4 (by norm_num) (mul_eq_right.mp hc2.symm)
  · have hc3 : (a ^ 5 * b ^ 3) ^ 3 = a ^ 3 * b ^ 3 :=
      P4.mpow hc ha hb 5 3 3 3 3 (by norm_num) (by norm_num)
    have hc2 : (a ^ 5 * b ^ 3) ^ 2 = a ^ 4 * b ^ 0 :=
      P4.mpow hc ha hb 5 3 2 4 0 (by norm_num) (by norm_num)
    rw [pow_zero, mul_one] at hc2
    have hc6 : (a ^ 5 * b ^ 3) ^ 6 = 1 := by
      rw [P4.mpow hc ha hb 5 3 6 0 0 (by norm_num) (by norm_num), pow_zero, pow_zero, mul_one]
    have h2 : (a ^ 5 * b ^ 3) ^ 2 ≠ 1 := by
      rw [hc2]
      exact P4.ne1 ha 4 (by norm_num)
    have h3 : (a ^ 5 * b ^ 3) ^ 3 ≠ 1 := by
      rw [hc3]
      intro H
      apply h33
      calc a ^ 3 = a ^ 3 * b ^ 6 := by rw [hb6, mul_one]
        _ = a ^ 3 * b ^ 3 * b ^ 3 := by rw [mul_assoc, ← pow_add]
        _ = b ^ 3 := by rw [H, one_mul]
    rcases hall _ (P4.order6 hc6 h2 h3) with e | e | e | e
    · rw [e] at hc3
      exact P4.ne1 hb 3 (by norm_num) (mul_eq_left.mp hc3.symm)
    · rw [e, P4.ppow ha 5 3 3 (by norm_num)] at hc3
      exact P4.ne1 hb 3 (by norm_num) (mul_eq_left.mp hc3.symm)
    · rw [e] at hc3
      exact P4.ne1 ha 3 (by norm_num) (mul_eq_right.mp hc3.symm)
    · rw [e, P4.ppow hb 5 3 3 (by norm_num)] at hc3
      exact P4.ne1 ha 3 (by norm_num) (mul_eq_right.mp hc3.symm)

namespace P5

theorem card_image_pow [DecidableEq G] {x : G} (K : Finset ℕ) (hK : ∀ k ∈ K, k < orderOf x) :
    (K.image (fun k => x ^ k)).card = K.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact pow_injOn_Iio_orderOf (hK a ha) (hK b hb) hab

theorem image_pow_sub [DecidableEq G] {x : G} (K : Finset ℕ) (hL : ∀ k ∈ K, x ^ k ∈ LSet G) :
    ((K.image (fun k => x ^ k) : Finset G) : Set G) ⊆ LSet G := by
  intro y hy
  rw [Finset.coe_image] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  exact hL k hk

theorem finset_card_le [Finite G] (s : Finset G) (hs : (s : Set G) ⊆ LSet G) :
    s.card ≤ (LSet G).ncard := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hs (Set.toFinite _)

theorem inv_mem_LSet {x : G} (hx : x ∈ LSet G) : x⁻¹ ∈ LSet G :=
  mem_LSet_of_orderOf_eq hx (orderOf_inv x)

theorem ne_inv_of_order6 {x : G} (hx : orderOf x = 6) : x ≠ x⁻¹ := by
  intro h
  have h1 : x ^ 2 = 1 := by
    rw [pow_two]
    exact mul_eq_one_iff_eq_inv.mpr h
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [hx] at h2
  omega

theorem L23 (hP : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 3)
    (h6 : 6 ∣ Nat.card G) (x : G) : x ∈ LSet G ↔ 6 ∣ orderOf x := by
  have h2 : 2 ∣ Nat.card G := (by norm_num : 2 ∣ 6).trans h6
  have h3 : 3 ∣ Nat.card G := (by norm_num : 3 ∣ 6).trans h6
  have := mem_LSet_iff_two Nat.prime_two Nat.prime_three (by norm_num) hP h2 h3 x
  simpa using this

end P5

/-- W4b: no element of order 12 when `LSet` is small and the primes are 2 and 3. -/
theorem no_order12 [Finite G] (hP : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 3)
    (h6 : 6 ∣ Nat.card G) (hcard : (LSet G).ncard ≤ 4) (y : G) : orderOf y ≠ 12 := by
  classical
  intro h12
  have hK : ∀ k ∈ ({1, 2, 5, 7, 11} : Finset ℕ), k < orderOf y := by
    rw [h12]
    decide
  have hfacts : ∀ k ∈ ({1, 2, 5, 7, 11} : Finset ℕ), k ≠ 0 ∧ 6 ∣ 12 / Nat.gcd 12 k := by
    decide
  have hLk : ∀ k ∈ ({1, 2, 5, 7, 11} : Finset ℕ), y ^ k ∈ LSet G := by
    intro k hk
    obtain ⟨hk0, hdvd⟩ := hfacts k hk
    rw [P5.L23 hP h6, orderOf_pow' y hk0, h12]
    exact hdvd
  have hle := P5.finset_card_le _ (P5.image_pow_sub _ hLk)
  rw [P5.card_image_pow _ hK] at hle
  have h5 : ({1, 2, 5, 7, 11} : Finset ℕ).card = 5 := by decide
  omega

/-- W4b: four leaves is impossible when the primes are 2 and 3. -/
theorem case6_false [Finite G] (hP : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 3)
    (h6 : 6 ∣ Nat.card G) (hcard : (LSet G).ncard = 4) : False := by
  classical
  have hL := P5.L23 hP h6
  have hord : ∀ y ∈ LSet G, orderOf y = 6 := by
    intro y hy
    have h6y : 6 ∣ orderOf y := (hL y).mp hy
    have h2y : 2 ∣ orderOf y := (by norm_num : 2 ∣ 6).trans h6y
    have h3y : 3 ∣ orderOf y := (by norm_num : 3 ∣ 6).trans h6y
    have ht := totient_le_ncard hy
    rw [hcard] at ht
    rcases totient_small (orderOf_pos y) Nat.prime_two Nat.prime_three (by norm_num) h2y h3y ht
      with h | h | h
    · exact h
    · exfalso
      have h5 : 5 ∣ Nat.card G := ((by norm_num : 5 ∣ 10).trans (h ▸ dvd_rfl)).trans
        (orderOf_dvd_natCard y)
      rcases hP 5 Nat.prime_five h5 with h' | h'
      · omega
      · omega
    · exact absurd h (no_order12 hP h6 hcard.le y)
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (LSet G).ncard ≠ 0)
  have ha6 := hord a ha
  obtain ⟨b, hb, hba, hba'⟩ : ∃ b ∈ LSet G, b ≠ a ∧ b ≠ a⁻¹ := by
    by_contra hne
    have hsub : LSet G ⊆ (({a, a⁻¹} : Finset G) : Set G) := by
      intro z hz
      rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra hz'
      rw [not_or] at hz'
      exact hne ⟨z, hz, hz'.1, hz'.2⟩
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : ({a, a⁻¹} : Finset G).card ≤ 2 := Finset.card_le_two
    omega
  have hb6 := hord b hb
  apply ab_false ha6 hb6 hba hba'
  intro y hy6
  have hyL : y ∈ LSet G := (hL y).mpr (hy6 ▸ dvd_rfl)
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hya, hya', hyb, hyb'⟩ := hne
  have haa : a ≠ a⁻¹ := P5.ne_inv_of_order6 ha6
  have hbb : b ≠ b⁻¹ := P5.ne_inv_of_order6 hb6
  have hab' : a ≠ b⁻¹ := by
    intro h
    apply hba'
    rw [h, inv_inv]
  have ha'b' : a⁻¹ ≠ b⁻¹ := by
    intro h
    exact hba (inv_injective h).symm
  have hsub : (({y, a, a⁻¹, b, b⁻¹} : Finset G) : Set G) ⊆ LSet G := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hyL
    · exact ha
    · exact P5.inv_mem_LSet ha
    · exact hb
    · exact P5.inv_mem_LSet hb
  have hle := P5.finset_card_le _ hsub
  have hc : ({y, a, a⁻¹, b, b⁻¹} : Finset G).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hbb
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hba' h.symm, ha'b'⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨haa, fun h => hba h.symm, hab'⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hya, hya', hyb, hyb'⟩
  omega

end W4

section W5

variable {G : Type*} [Group G]

/-- W5a: with four leaves and an element of order 10, all leaves are powers of it. -/
theorem LSet_sub_zpowers10 [Finite G] {x : G} (hx : orderOf x = 10)
    (hP : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 5)
    (hcard : (LSet G).ncard = 4) : ∀ y ∈ LSet G, y ∈ Subgroup.zpowers x := by
  classical
  have h10 : 10 ∣ Nat.card G := hx ▸ orderOf_dvd_natCard x
  have h2 : 2 ∣ Nat.card G := (by norm_num : 2 ∣ 10).trans h10
  have h5 : 5 ∣ Nat.card G := (by norm_num : 5 ∣ 10).trans h10
  have hL : ∀ z : G, z ∈ LSet G ↔ 10 ∣ orderOf z := by
    intro z
    have := mem_LSet_iff_two Nat.prime_two Nat.prime_five (by norm_num) hP h2 h5 z
    simpa using this
  have hK : ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), k < orderOf x := by
    rw [hx]
    decide
  have hfacts : ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), k ≠ 0 ∧ 10 ∣ 10 / Nat.gcd 10 k := by
    decide
  have hLk : ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), x ^ k ∈ LSet G := by
    intro k hk
    obtain ⟨hk0, hdvd⟩ := hfacts k hk
    rw [hL, orderOf_pow' x hk0, hx]
    exact hdvd
  have hsub := P5.image_pow_sub _ hLk
  have hc := P5.card_image_pow _ hK
  have h4 : ({1, 3, 7, 9} : Finset ℕ).card = 4 := by decide
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_coe_finset, hc, h4, hcard])
  intro y hy
  rw [← heq, Finset.coe_image] at hy
  obtain ⟨k, -, rfl⟩ := hy
  exact Subgroup.npow_mem_zpowers x k

namespace P6

theorem mem_of_mul_mem {H : Subgroup G} {y u : G} (h : y * u ∈ H) (hu : u ∈ H) : y ∈ H := by
  have := H.mul_mem h (H.inv_mem hu)
  rwa [mul_inv_cancel_right] at this

theorem orderOf_sq_ten [Finite G] {x : G} (hx : orderOf x = 10) : orderOf (x ^ 2) = 5 := by
  rw [orderOf_pow, hx]
  try norm_num

theorem orderOf_five_ten [Finite G] {x : G} (hx : orderOf x = 10) : orderOf (x ^ 5) = 2 := by
  rw [orderOf_pow, hx]
  try norm_num

theorem conj_orderOf (g y : G) : orderOf (g * y * g⁻¹) = orderOf y := by
  have := MulEquiv.orderOf_eq (MulAut.conj g) y
  rwa [MulAut.conj_apply] at this

theorem eq_of_order_two [Finite G] {x : G} (hx : orderOf x = 10)
    (hS : ∀ y : G, 10 ∣ orderOf y → y ∈ Subgroup.zpowers x)
    {s : G} (hs : orderOf s = 2) (hc : Commute s (x ^ 2)) : s = x ^ 5 := by
  have hco : (orderOf s).Coprime (orderOf (x ^ 2)) := by
    rw [hs, orderOf_sq_ten hx]
    try norm_num
  have h1 : orderOf (s * x ^ 2) = 10 := by
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime hco, hs, orderOf_sq_ten hx]
  have hu : x ^ 2 ∈ Subgroup.zpowers x := pow_mem (Subgroup.mem_zpowers x) 2
  have h2 : s ∈ Subgroup.zpowers x := mem_of_mul_mem (hS _ (by rw [h1])) hu
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr h2)
  rw [← pow_mod_orderOf, hx] at hs
  rw [← pow_mod_orderOf x n, hx]
  obtain ⟨k, hk, hk'⟩ : ∃ k, k < 10 ∧ n % 10 = k := ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
  rw [hk'] at hs ⊢
  interval_cases k
  all_goals first
    | rfl
    | (rw [orderOf_pow, hx] at hs; norm_num at hs)

theorem normal_sq [Finite G] {x : G} (hx : orderOf x = 10)
    (hS : ∀ y : G, 10 ∣ orderOf y → y ∈ Subgroup.zpowers x) :
    (Subgroup.zpowers (x ^ 2)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have hg : g * x * g⁻¹ ∈ Subgroup.zpowers x := hS _ (by rw [conj_orderOf, hx])
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
  have e : g * (x ^ 2) ^ m * g⁻¹ = ((x ^ k) ^ 2) ^ m := by
    rw [← conj_zpow, ← conj_pow, hk]
  rw [e]
  refine Subgroup.zpow_mem _ ?_ m
  have e2 : (x ^ k) ^ 2 = (x ^ 2) ^ k := by
    rw [← zpow_natCast (x ^ k) 2, ← zpow_mul, ← zpow_natCast x 2, ← zpow_mul, mul_comm]
  rw [e2]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k

theorem centralizer_eq [Finite G] {x : G} (hx : orderOf x = 10)
    (hP : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 5)
    (hS : ∀ y : G, 10 ∣ orderOf y → y ∈ Subgroup.zpowers x) :
    Subgroup.centralizer ((Subgroup.zpowers (x ^ 2) : Subgroup G) : Set G) =
      Subgroup.zpowers x := by
  apply le_antisymm
  · intro y hy
    rw [Subgroup.mem_centralizer_iff] at hy
    have hc2 : Commute y (x ^ 2) := (hy _ (Subgroup.mem_zpowers _)).symm
    have hx5 : orderOf (x ^ 5) = 2 := orderOf_five_ten hx
    have hc5 : Commute y (x ^ 5) := by
      have h52 : Commute (x ^ 5) (x ^ 2) := Commute.pow_pow_self x 5 2
      have hcomm : Commute (y * x ^ 5 * y⁻¹) (x ^ 2) :=
        (hc2.mul_left h52).mul_left hc2.inv_left
      have := eq_of_order_two hx hS (by rw [conj_orderOf, hx5]) hcomm
      exact mul_inv_eq_iff_eq_mul.mp this
    have hu : x ^ 2 ∈ Subgroup.zpowers x := pow_mem (Subgroup.mem_zpowers x) 2
    have ht : x ^ 5 ∈ Subgroup.zpowers x := pow_mem (Subgroup.mem_zpowers x) 5
    by_cases h2 : 2 ∣ orderOf y
    · by_cases h5 : 5 ∣ orderOf y
      · exact hS y (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 5) h2 h5)
      · have hco : (orderOf y).Coprime (orderOf (x ^ 2)) := by
          rw [orderOf_sq_ten hx]
          exact (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm
        have hm := hc2.orderOf_mul_eq_mul_orderOf_of_coprime hco
        rw [orderOf_sq_ten hx] at hm
        have hd : 10 ∣ orderOf (y * x ^ 2) := by
          rw [hm]
          exact Nat.mul_dvd_mul_right h2 5
        exact mem_of_mul_mem (hS _ hd) hu
    · by_cases h5 : 5 ∣ orderOf y
      · have hco : (orderOf y).Coprime (orderOf (x ^ 5)) := by
          rw [hx5]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
        have hm := hc5.orderOf_mul_eq_mul_orderOf_of_coprime hco
        rw [hx5] at hm
        have hd : 10 ∣ orderOf (y * x ^ 5) := by
          rw [hm]
          exact Nat.mul_dvd_mul_right h5 2
        exact mem_of_mul_mem (hS _ hd) ht
      · have h1 : orderOf y = 1 := by
          by_contra hne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          rcases hP p hp (hpd.trans (orderOf_dvd_natCard y)) with rfl | rfl
          · exact h2 hpd
          · exact h5 hpd
        rw [orderOf_eq_one_iff.mp h1]
        exact Subgroup.one_mem _
  · intro y hy
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have hh' : h ∈ Subgroup.zpowers (x ^ 2) := hh
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh'
    exact (((Commute.refl x).pow_left 2).zpow_zpow b a).eq

end P6

/-- W5b: the normal subgroup of order 5 with centralizer of order 10. -/
theorem case10_build [Finite G] {x : G} (hx : orderOf x = 10)
    (hP : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 5)
    (hA : ∀ y ∈ LSet G, y ∈ Subgroup.zpowers x) :
    ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
      Nat.card (Subgroup.centralizer (U : Set G)) = 10 := by
  have h10 : 10 ∣ Nat.card G := by
    rw [← hx]
    exact orderOf_dvd_natCard x
  have h2G : 2 ∣ Nat.card G := (by norm_num : (2 : ℕ) ∣ 10).trans h10
  have h5G : 5 ∣ Nat.card G := (by norm_num : (5 : ℕ) ∣ 10).trans h10
  have hS : ∀ y : G, 10 ∣ orderOf y → y ∈ Subgroup.zpowers x := fun y hy =>
    hA y ((mem_LSet_iff_two Nat.prime_two Nat.prime_five (by norm_num) hP h2G h5G y).mpr hy)
  refine ⟨Subgroup.zpowers (x ^ 2), P6.normal_sq hx hS, ?_, ?_⟩
  · rw [Nat.card_zpowers, P6.orderOf_sq_ten hx]
  · rw [P6.centralizer_eq hx hP hS, Nat.card_zpowers, hx]

end W5

section W6

variable {G : Type*} [Group G]

/-- W6: elements of odd order centralize a normal subgroup of order 5. -/
theorem odd_mem_centralizer [Finite G] {U : Subgroup G} (hU : U.Normal) (h5 : Nat.card U = 5)
    {y : G} (hy : Odd (orderOf y)) : y ∈ Subgroup.centralizer (U : Set G) := by
  have := hU
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : IsCyclic U := isCyclic_of_prime_card h5
  have hcard : Nat.card (MulAut U) = 4 := by
    rw [IsCyclic.card_mulAut, h5, Nat.totient_prime (by norm_num)]
  have h1 : orderOf (MulAut.conjNormal (H := U) y) ∣ orderOf y := orderOf_map_dvd _ _
  have h2 : orderOf (MulAut.conjNormal (H := U) y) ∣ 4 :=
    hcard ▸ orderOf_dvd_natCard (MulAut.conjNormal (H := U) y)
  have hcop : Nat.Coprime 4 (orderOf y) := by
    have h2c : Nat.Coprime 2 (orderOf y) := Nat.coprime_two_left.mpr hy
    have h4c := Nat.Coprime.pow_left 2 h2c
    norm_num at h4c
    exact h4c
  have h3 : orderOf (MulAut.conjNormal (H := U) y) = 1 := Nat.eq_one_of_dvd_coprimes hcop h2 h1
  have hφ : MulAut.conjNormal (H := U) y = 1 := orderOf_eq_one_iff.mp h3
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  have key := congrArg (fun f : MulAut U => ((f ⟨h, hh⟩ : U) : G)) hφ
  simp only [MulAut.conjNormal_apply, MulAut.one_apply] at key
  calc h * y = y * h * y⁻¹ * y := by rw [key]
    _ = y * h := by group

end W6

section W7

variable {G : Type*} [Group G]

namespace P8

/-- A power of an element of order 10 whose fifth power is trivial is a power of its square. -/
theorem mem_zpowers_sq {x v : G} (hx : orderOf x = 10) (hv : v ∈ Subgroup.zpowers x)
    (hv5 : v ^ 5 = 1) : v ∈ Subgroup.zpowers (x ^ 2) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  have h1 : x ^ (k * 5) = 1 := by
    rw [zpow_mul, zpow_ofNat]
    exact hv5
  have h2 := orderOf_dvd_iff_zpow_eq_one.mpr h1
  rw [hx] at h2
  have h3 : (2 : ℤ) ∣ k := by omega
  obtain ⟨m, rfl⟩ := h3
  refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
  rw [← zpow_ofNat, ← zpow_mul]

theorem arith_fwd : ∀ k : ℕ, k < 10 → 10 ∣ 10 / Nat.gcd 10 k →
    k ∈ ({1, 3, 7, 9} : Finset ℕ) := by decide

theorem arith_bwd : ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), 10 / Nat.gcd 10 k = 10 ∧ k < 10 := by
  decide

end P8

/-- W7: the converse count. -/
theorem converse_ncard [Finite G] {U : Subgroup G} (hU : U.Normal) (h5 : Nat.card U = 5)
    (hC : Nat.card (Subgroup.centralizer (U : Set G)) = 10) : (LSet G).ncard = 4 := by
  classical
  set C := Subgroup.centralizer (U : Set G) with hCdef
  have h10G : 10 ∣ Nat.card G := hC ▸ Subgroup.card_subgroup_dvd_card C
  have h2G : 2 ∣ Nat.card G := (by norm_num : 2 ∣ 10).trans h10G
  have h5G : 5 ∣ Nat.card G := (by norm_num : 5 ∣ 10).trans h10G
  have hCdvd : ∀ y ∈ C, orderOf y ∣ 10 := by
    intro y hy
    have := orderOf_dvd_natCard (⟨y, hy⟩ : C)
    rwa [Subgroup.orderOf_mk, hC] at this
  have hP : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 5 := by
    intro s hs hsG
    rcases hs.eq_two_or_odd' with h | h
    · exact Or.inl h
    · right
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' s (hp := ⟨hs⟩) hsG
      have hyC : y ∈ C := odd_mem_centralizer hU h5 (hy ▸ h)
      have hs10 : s ∣ 2 * 5 := hy ▸ hCdvd y hyC
      rcases (Nat.Prime.dvd_mul hs).mp hs10 with h' | h'
      · have h2 := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h'
        subst h2
        exact absurd h (by decide)
      · exact (Nat.prime_dvd_prime_iff_eq hs (by norm_num)).mp h'
  have hL : ∀ y : G, y ∈ LSet G ↔ 10 ∣ orderOf y := fun y =>
    mem_LSet_iff_two Nat.prime_two (by norm_num) (by norm_num) hP h2G h5G y
  obtain ⟨u', hu'⟩ := exists_prime_orderOf_dvd_card' (G := U) 5 (hp := ⟨by norm_num⟩)
    (by rw [h5])
  have hu : orderOf (u' : G) = 5 := by rw [Subgroup.orderOf_coe, hu']
  have huU : (u' : G) ∈ U := u'.2
  have hUz : Subgroup.zpowers (u' : G) = U :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr huU)
      (by rw [h5, Nat.card_zpowers, hu])
  have hUC : U ≤ C := by
    intro a ha
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [SetLike.mem_coe, ← hUz] at hh
    rw [← hUz] at ha
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    exact (Commute.zpow_zpow_self (u' : G) j i).eq
  obtain ⟨t', ht'⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 (hp := ⟨Nat.prime_two⟩)
    (by rw [hC]; norm_num)
  have ht : orderOf (t' : G) = 2 := by rw [Subgroup.orderOf_coe, ht']
  have htC : (t' : G) ∈ C := t'.2
  have htu : Commute (t' : G) (u' : G) :=
    ((Subgroup.mem_centralizer_iff.mp htC) (u' : G) huU).symm
  set x0 : G := (t' : G) * (u' : G) with hx0def
  have hx0 : orderOf x0 = 10 := by
    rw [hx0def, htu.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ht, hu]; norm_num), ht, hu]
  have hx0C : x0 ∈ C := C.mul_mem htC (hUC huU)
  have hCz : Subgroup.zpowers x0 = C :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx0C)
      (by rw [hC, Nat.card_zpowers, hx0])
  have hx02 : orderOf (x0 ^ 2) = 5 := by
    rw [orderOf_pow' x0 (by norm_num), hx0]
    decide
  have hUsq : U = Subgroup.zpowers (x0 ^ 2) := by
    refine Subgroup.eq_of_le_of_card_ge ?_ (by rw [h5, Nat.card_zpowers, hx02])
    intro a ha
    have hao := orderOf_dvd_natCard (⟨a, ha⟩ : U)
    rw [Subgroup.orderOf_mk, h5] at hao
    refine P8.mem_zpowers_sq hx0 ?_ (orderOf_dvd_iff_pow_eq_one.mp hao)
    rw [hCz]
    exact hUC ha
  have hLC : ∀ y : G, 10 ∣ orderOf y → y ∈ C := by
    intro y hy
    have hy0 : orderOf y ≠ 0 := (orderOf_pos y).ne'
    have h5y : 5 ∣ orderOf y := (by norm_num : 5 ∣ 10).trans hy
    have hv : orderOf (y ^ (orderOf y / 5)) = 5 := orderOf_pow_orderOf_div hy0 h5y
    have hvC : y ^ (orderOf y / 5) ∈ C := odd_mem_centralizer hU h5 (by rw [hv]; decide)
    have hvU : y ^ (orderOf y / 5) ∈ U := by
      rw [hUsq]
      refine P8.mem_zpowers_sq hx0 ?_ ?_
      · rw [hCz]
        exact hvC
      · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hv])
    have hUv : Subgroup.zpowers (y ^ (orderOf y / 5)) = U :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hvU)
        (by rw [h5, Nat.card_zpowers, hv])
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [SetLike.mem_coe, ← hUv] at hh
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    exact (((Commute.refl y).pow_left (orderOf y / 5)).zpow_left i).eq
  have hLset : LSet G = ↑((({1, 3, 7, 9} : Finset ℕ)).image (fun k => x0 ^ k)) := by
    ext y
    rw [hL, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro hy
      have hyz : y ∈ Subgroup.zpowers x0 := by
        rw [hCz]
        exact hLC y hy
      rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hyz
      obtain ⟨k, hk, rfl⟩ := hyz
      rw [Finset.mem_range, hx0] at hk
      refine ⟨k, ?_, rfl⟩
      rw [orderOf_pow x0, hx0] at hy
      exact P8.arith_fwd k hk hy
    · rintro ⟨k, hk, rfl⟩
      rw [orderOf_pow x0, hx0, (P8.arith_bwd k hk).1]
  rw [hLset, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · decide
  · intro a ha b hb hab
    refine pow_injOn_Iio_orderOf (x := x0) ?_ ?_ hab
    · rw [Set.mem_Iio, hx0]
      exact (P8.arith_bwd a ha).2
    · rw [Set.mem_Iio, hx0]
      exact (P8.arith_bwd b hb).2

end W7

section Assembly

variable {G : Type*} [Group G]

namespace Asm

theorem pd4 {s : ℕ} (hs : s.Prime) (h : s ∣ 4) : s = 2 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases s
  all_goals first | omega | (norm_num at hs)

theorem pd5 {s : ℕ} (hs : s.Prime) (h : s ∣ 5) : s = 5 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases s
  all_goals first | omega | (norm_num at hs)

theorem pd6 {s : ℕ} (hs : s.Prime) (h : s ∣ 6) : s = 2 ∨ s = 3 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases s
  all_goals first | omega | (norm_num at hs)

theorem pd10 {s : ℕ} (hs : s.Prime) (h : s ∣ 10) : s = 2 ∨ s = 5 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases s
  all_goals first | omega | (norm_num at hs)

theorem pd12 {s : ℕ} (hs : s.Prime) (h : s ∣ 12) : s = 2 ∨ s = 3 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases s
  all_goals first | omega | (norm_num at hs)

end Asm

theorem forward4 [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpG : p ∣ Nat.card G) (hqG : q ∣ Nat.card G) (hcard : (LSet G).ncard = 4) :
    ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
      Nat.card (Subgroup.centralizer (U : Set G)) = 10 := by
  obtain ⟨x, hx⟩ : (LSet G).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hpx := hx.2 p hp hpG
  have hqx := hx.2 q hq hqG
  have hpos : 0 < orderOf x := orderOf_pos x
  have ht : Nat.totient (orderOf x) ≤ 4 := hcard ▸ totient_le_ncard hx
  have hxG := orderOf_dvd_natCard x
  rcases totient_small hpos hp hq hpq hpx hqx ht with h6 | h10 | h12
  · exfalso
    refine case6_false (G := G) ?_ (h6 ▸ hxG) hcard
    intro s hs hsG
    have := hx.2 s hs hsG
    rw [h6] at this
    exact Asm.pd6 hs this
  · have hP : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 5 := by
      intro s hs hsG
      have := hx.2 s hs hsG
      rw [h10] at this
      exact Asm.pd10 hs this
    exact case10_build h10 hP (LSet_sub_zpowers10 h10 hP hcard)
  · exfalso
    refine case6_false (G := G) ?_ ((show 6 ∣ 12 by norm_num).trans (h12 ▸ hxG)) hcard
    intro s hs hsG
    have := hx.2 s hs hsG
    rw [h12] at this
    exact Asm.pd12 hs this

theorem main_proof (G : Type) [Group G] [Finite G] :
    (numLeaves G = 3 ↔ Nat.card G = 4) ∧
    (numLeaves G = 4 ↔ Nat.card G = 5 ∨
      ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
        Nat.card (Subgroup.centralizer (U : Set G)) = 10) := by
  rw [numLeaves_eq]
  by_cases htwo : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Nat.card G ∧ q ∣ Nat.card G
  · obtain ⟨p, q, hp, hq, hpq, hpG, hqG⟩ := htwo
    have h2 : Nat.card G ≠ 2 := by
      intro h
      rw [h] at hpG hqG
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpG
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqG
      exact hpq (by omega)
    have h4 : Nat.card G ≠ 4 := by
      intro h
      rw [h] at hpG hqG
      have := Asm.pd4 hp hpG
      have := Asm.pd4 hq hqG
      exact hpq (by omega)
    have h5 : Nat.card G ≠ 5 := by
      intro h
      rw [h] at hpG hqG
      have := Asm.pd5 hp hpG
      have := Asm.pd5 hq hqG
      exact hpq (by omega)
    have hev := LSet_even hp hq hpq hpG hqG
    rw [if_neg h2, zero_add]
    refine ⟨⟨fun h => ?_, fun h => absurd h h4⟩,
      ⟨fun h => Or.inr (forward4 hp hq hpq hpG hqG h), ?_⟩⟩
    · exfalso
      rw [h] at hev
      exact (Nat.not_even_iff_odd.mpr (by decide)) hev
    · rintro (h | ⟨U, hU, hU5, hC⟩)
      · exact absurd h h5
      · exact converse_ncard hU hU5 hC
  · obtain ⟨p, hp⟩ : ∃ p, ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = p := by
      by_cases h1 : Nat.card G = 1
      · refine ⟨0, fun q hq hqG => ?_⟩
        rw [h1] at hqG
        have := Nat.le_of_dvd one_pos hqG
        have := hq.two_le
        omega
      · obtain ⟨p, hp, hpG⟩ := Nat.exists_prime_and_dvd h1
        exact ⟨p, fun q hq hqG => by_contra fun hne => htwo ⟨q, p, hq, hp, hne, hqG, hpG⟩⟩
    rw [LSet_ncard_of_unique_prime p hp]
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hnoU : ¬ ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
        Nat.card (Subgroup.centralizer (U : Set G)) = 10 := by
      rintro ⟨U, -, -, hC⟩
      have h10 : 10 ∣ Nat.card G := hC ▸ Subgroup.card_subgroup_dvd_card _
      have h2 := hp 2 Nat.prime_two (dvd_trans (by norm_num) h10)
      have h5 := hp 5 (by norm_num) (dvd_trans (by norm_num) h10)
      omega
    rw [or_iff_left hnoU]
    constructor
    · split_ifs with h
      · omega
      · omega
    · split_ifs with h
      · omega
      · omega

end Assembly

end OMA.Sol295162

theorem OMA.solution : type_of% @OMA.S_mo_295162.main := by
  intro G _ _
  exact OMA.Sol295162.main_proof G
