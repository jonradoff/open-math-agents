import OMAStatements.S_mo_357473

namespace ArithEval

open ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

def val (l : List (ℕ × ℕ)) : ℕ := (l.map fun q => q.1 ^ q.2).prod

def bigOmegaL (l : List (ℕ × ℕ)) : ℕ := (l.map Prod.snd).sum

def Good (l : List (ℕ × ℕ)) : Prop := (∀ q ∈ l, q.1.Prime) ∧ (l.map Prod.fst).Nodup

theorem val_cons (q : ℕ × ℕ) (l : List (ℕ × ℕ)) : val (q :: l) = q.1 ^ q.2 * val l := by
  simp [val]

theorem val_pos {l : List (ℕ × ℕ)} (hl : ∀ q ∈ l, q.1.Prime) : 0 < val l := by
  induction l with
  | nil => simp [val]
  | cons q l ih =>
    rw [val_cons]
    exact Nat.mul_pos (pow_pos (hl q (List.mem_cons_self ..)).pos _)
      (ih fun r hr => hl r (List.mem_cons_of_mem _ hr))

theorem coprime_pow_val {p a : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ q ∈ l, q.1.Prime) (hne : p ∉ l.map Prod.fst) : Nat.Coprime (p ^ a) (val l) := by
  unfold val
  rw [Nat.coprime_list_prod_right_iff]
  intro n hn
  rw [List.mem_map] at hn
  obtain ⟨q, hq, rfl⟩ := hn
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hp (hl q hq)]
  rintro rfl
  exact hne (List.mem_map_of_mem hq)

theorem good_cons {q : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : Good (q :: l)) :
    q.1.Prime ∧ q.1 ∉ l.map Prod.fst ∧ Good l := by
  obtain ⟨hp, hnd⟩ := h
  rw [List.map_cons, List.nodup_cons] at hnd
  exact ⟨hp q (List.mem_cons_self ..), hnd.1, fun r hr => hp r (List.mem_cons_of_mem _ hr), hnd.2⟩

theorem cardFactors_val {l : List (ℕ × ℕ)} (hl : Good l) : Ω (val l) = bigOmegaL l := by
  induction l with
  | nil => simp [val, bigOmegaL]
  | cons q l ih =>
    obtain ⟨hq, _, hl'⟩ := good_cons hl
    rw [val_cons, cardFactors_mul (pow_ne_zero _ hq.ne_zero) (val_pos hl'.1).ne',
      cardFactors_apply_prime_pow hq, ih hl']
    simp [bigOmegaL]

theorem cardDistinctFactors_val {l : List (ℕ × ℕ)} (hl : Good l) (he : ∀ q ∈ l, q.2 ≠ 0) :
    ω (val l) = l.length := by
  induction l with
  | nil => simp [val]
  | cons q l ih =>
    obtain ⟨hq, hne, hl'⟩ := good_cons hl
    rw [val_cons, cardDistinctFactors_mul (coprime_pow_val hq hl'.1 hne),
      cardDistinctFactors_apply_prime_pow hq (he q (List.mem_cons_self ..)),
      ih hl' fun r hr => he r (List.mem_cons_of_mem _ hr)]
    simp [Nat.add_comm]

theorem cardFactors_eq {N T : ℕ} (l : List (ℕ × ℕ)) (hl : Good l) (hN : val l = N)
    (hT : bigOmegaL l = T) : Ω N = T := by
  rw [← hN, cardFactors_val hl, hT]

theorem cardDistinctFactors_eq {N T : ℕ} (l : List (ℕ × ℕ)) (hl : Good l)
    (he : (l.all fun q => q.2 != 0) = true) (hN : val l = N) (hT : l.length = T) : ω N = T := by
  rw [← hN, cardDistinctFactors_val hl (by simpa using he), hT]

def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else powModAux m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

def powMod (a e m : ℕ) : ℕ := powModAux m e (a % m) e (1 % m) % m

theorem powModAux_modEq (m : ℕ) : ∀ fuel b e acc, e ≤ fuel →
    powModAux m fuel b e acc ≡ acc * b ^ e [MOD m]
  | 0, b, e, acc, h => by
    obtain rfl : e = 0 := by omega
    simp [powModAux, Nat.ModEq.refl]
  | fuel + 1, b, e, acc, h => by
    unfold powModAux
    split_ifs with h0 h1
    · subst h0; simp [Nat.ModEq.refl]
    · obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
      have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk]
      refine (powModAux_modEq m fuel (b * b % m) k (acc * b % m) (by omega)).trans ?_
      have : acc * b ^ (2 * k + 1) = acc * b * (b * b) ^ k := by ring
      rw [this]
      exact Nat.ModEq.mul (Nat.mod_modEq _ _) (Nat.ModEq.pow _ (Nat.mod_modEq _ _))
    · obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
      have hk : 2 * k / 2 = k := by omega
      rw [hk]
      refine (powModAux_modEq m fuel (b * b % m) k acc (by omega)).trans ?_
      have : acc * b ^ (2 * k) = acc * (b * b) ^ k := by ring
      rw [this]
      exact Nat.ModEq.mul (Nat.ModEq.refl _) (Nat.ModEq.pow _ (Nat.mod_modEq _ _))

theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  have h1 := powModAux_modEq m e (a % m) e (1 % m) le_rfl
  have h2 : 1 % m * (a % m) ^ e ≡ 1 * a ^ e [MOD m] :=
    Nat.ModEq.mul (Nat.mod_modEq _ _) (Nat.ModEq.pow _ (Nat.mod_modEq _ _))
  rw [one_mul] at h2
  exact h1.trans h2

theorem prime_dvd_val {q : ℕ} {l : List (ℕ × ℕ)} (hq : q.Prime) (hl : ∀ r ∈ l, r.1.Prime)
    (h : q ∣ val l) : q ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [val] at h; exact absurd h hq.one_lt.ne'
  | cons r l ih =>
    rw [val_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hq (hl r (List.mem_cons_self ..))).1
        (hq.dvd_of_dvd_pow h1)
      simp [this]
    · exact List.mem_cons_of_mem _ (ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) h1)

structure PEntry where
  p : ℕ
  a : ℕ
  fs : List (ℕ × ℕ)

def entryOK (known : List ℕ) (E : PEntry) : Bool :=
  (val E.fs == E.p - 1) && (powMod E.a (E.p - 1) E.p == 1) &&
    E.fs.all fun q => (q.1 == 2 || known.contains q.1) && (powMod E.a ((E.p - 1) / q.1) E.p != 1)

def prattOK : List ℕ → List PEntry → Bool
  | _, [] => true
  | known, E :: rest => entryOK known E && prattOK (E.p :: known) rest

theorem entryOK_sound {known : List ℕ} (hk : ∀ q ∈ known, q.Prime) {E : PEntry}
    (h : entryOK known E = true) : E.p.Prime := by
  simp only [entryOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hval, hpow⟩, hall⟩ := h
  have hfs : ∀ r ∈ E.fs, r.1.Prime := fun r hr => by
    rcases (hall r hr).1 with h2 | hmem
    · rw [h2]; exact Nat.prime_two
    · exact hk _ hmem
  have hp2 : 2 ≤ E.p := by have := val_pos hfs; omega
  have h1 : 1 % E.p = 1 := Nat.mod_eq_of_lt (by omega)
  apply lucas_primality E.p (E.a : ZMod E.p)
  · rw [powMod_eq] at hpow
    have : ((E.a ^ (E.p - 1) : ℕ) : ZMod E.p) = ((1 : ℕ) : ZMod E.p) := by
      rw [ZMod.natCast_eq_natCast_iff', hpow, h1]
    simpa using this
  · intro q hq hdvd hpw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (prime_dvd_val hq hfs (hval ▸ hdvd))
    apply (hall r hr).2
    rw [powMod_eq]
    have : ((E.a ^ ((E.p - 1) / r.1) : ℕ) : ZMod E.p) = ((1 : ℕ) : ZMod E.p) := by
      push_cast; exact hpw
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [this, h1]

theorem prattOK_sound : ∀ (known : List ℕ), (∀ q ∈ known, q.Prime) → ∀ (L : List PEntry),
    prattOK known L = true → ∀ E ∈ L, E.p.Prime
  | _, _, [], _, _, hE => absurd hE List.not_mem_nil
  | known, hk, E' :: rest, h, E, hE => by
    simp only [prattOK, Bool.and_eq_true] at h
    have hE' := entryOK_sound hk h.1
    rcases List.mem_cons.1 hE with rfl | hmem
    · exact hE'
    · refine prattOK_sound (E'.p :: known) ?_ rest h.2 E hmem
      intro q hq
      rcases List.mem_cons.1 hq with rfl | h'
      · exact hE'
      · exact hk q h'

theorem prime_of_pratt (L : List PEntry) (h : prattOK [] L = true) {p : ℕ}
    (hp : (L.map PEntry.p).contains p = true) : p.Prime := by
  rw [List.contains_iff_mem, List.mem_map] at hp
  obtain ⟨E, hE, rfl⟩ := hp
  exact prattOK_sound [] (by simp) L h E hE

def goodB (l : List (ℕ × ℕ)) (L : List PEntry) : Bool :=
  decide (l.map Prod.fst).Nodup && (l.all fun q => q.1 == 2 || (L.map PEntry.p).contains q.1) &&
    prattOK [] L

theorem good_of_goodB {l : List (ℕ × ℕ)} {L : List PEntry} (h : goodB l L = true) : Good l := by
  simp only [goodB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨hnd, hall⟩, hL⟩ := h
  refine ⟨fun q hq => ?_, hnd⟩
  rcases hall q hq with h2 | hc
  · rw [h2]; exact Nat.prime_two
  · exact prime_of_pratt L hL hc

end ArithEval

namespace MO357473

open ArithEval ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

def excT : List (ℕ × List (ℕ × ℕ)) :=
  [(1, []),
   (7, [(7, 1)]),
   (11, [(11, 1)]),
   (17, [(17, 1)]),
   (19, [(19, 1)]),
   (27, [(3, 3)]),
   (29, [(29, 1)]),
   (31, [(31, 1)]),
   (35, [(5, 1), (7, 1)]),
   (39, [(3, 1), (13, 1)]),
   (41, [(41, 1)]),
   (43, [(43, 1)]),
   (47, [(47, 1)]),
   (49, [(7, 2)]),
   (51, [(3, 1), (17, 1)]),
   (55, [(5, 1), (11, 1)]),
   (65, [(5, 1), (13, 1)]),
   (67, [(67, 1)]),
   (71, [(71, 1)]),
   (75, [(3, 1), (5, 2)]),
   (77, [(7, 1), (11, 1)]),
   (79, [(79, 1)]),
   (87, [(3, 1), (29, 1)]),
   (89, [(89, 1)]),
   (97, [(97, 1)]),
   (101, [(101, 1)]),
   (103, [(103, 1)]),
   (107, [(107, 1)]),
   (109, [(109, 1)]),
   (111, [(3, 1), (37, 1)]),
   (119, [(7, 1), (17, 1)]),
   (123, [(3, 1), (41, 1)]),
   (125, [(5, 3)]),
   (127, [(127, 1)]),
   (129, [(3, 1), (43, 1)]),
   (131, [(131, 1)]),
   (139, [(139, 1)]),
   (147, [(3, 1), (7, 2)]),
   (151, [(151, 1)]),
   (155, [(5, 1), (31, 1)]),
   (161, [(7, 1), (23, 1)]),
   (169, [(13, 2)]),
   (171, [(3, 2), (19, 1)]),
   (173, [(173, 1)]),
   (175, [(5, 2), (7, 1)]),
   (179, [(179, 1)]),
   (181, [(181, 1)]),
   (185, [(5, 1), (37, 1)]),
   (187, [(11, 1), (17, 1)]),
   (191, [(191, 1)]),
   (195, [(3, 1), (5, 1), (13, 1)])]

def certT : List ArithEval.PEntry :=
  [⟨3, 2, [(2, 1)]⟩,
   ⟨5, 2, [(2, 2)]⟩,
   ⟨7, 3, [(2, 1), (3, 1)]⟩,
   ⟨11, 2, [(2, 1), (5, 1)]⟩,
   ⟨13, 2, [(2, 2), (3, 1)]⟩,
   ⟨17, 3, [(2, 4)]⟩,
   ⟨19, 2, [(2, 1), (3, 2)]⟩,
   ⟨23, 5, [(2, 1), (11, 1)]⟩,
   ⟨29, 2, [(2, 2), (7, 1)]⟩,
   ⟨31, 3, [(2, 1), (3, 1), (5, 1)]⟩,
   ⟨37, 2, [(2, 2), (3, 2)]⟩,
   ⟨41, 6, [(2, 3), (5, 1)]⟩,
   ⟨43, 3, [(2, 1), (3, 1), (7, 1)]⟩,
   ⟨47, 5, [(2, 1), (23, 1)]⟩,
   ⟨53, 2, [(2, 2), (13, 1)]⟩,
   ⟨59, 2, [(2, 1), (29, 1)]⟩,
   ⟨61, 2, [(2, 2), (3, 1), (5, 1)]⟩,
   ⟨67, 2, [(2, 1), (3, 1), (11, 1)]⟩,
   ⟨71, 7, [(2, 1), (5, 1), (7, 1)]⟩,
   ⟨73, 5, [(2, 3), (3, 2)]⟩,
   ⟨79, 3, [(2, 1), (3, 1), (13, 1)]⟩,
   ⟨83, 2, [(2, 1), (41, 1)]⟩,
   ⟨89, 3, [(2, 3), (11, 1)]⟩,
   ⟨97, 5, [(2, 5), (3, 1)]⟩,
   ⟨101, 2, [(2, 2), (5, 2)]⟩,
   ⟨103, 5, [(2, 1), (3, 1), (17, 1)]⟩,
   ⟨107, 2, [(2, 1), (53, 1)]⟩,
   ⟨109, 6, [(2, 2), (3, 3)]⟩,
   ⟨113, 3, [(2, 4), (7, 1)]⟩,
   ⟨127, 3, [(2, 1), (3, 2), (7, 1)]⟩,
   ⟨131, 2, [(2, 1), (5, 1), (13, 1)]⟩,
   ⟨137, 3, [(2, 3), (17, 1)]⟩,
   ⟨139, 2, [(2, 1), (3, 1), (23, 1)]⟩,
   ⟨149, 2, [(2, 2), (37, 1)]⟩,
   ⟨151, 6, [(2, 1), (3, 1), (5, 2)]⟩,
   ⟨157, 5, [(2, 2), (3, 1), (13, 1)]⟩,
   ⟨163, 2, [(2, 1), (3, 4)]⟩,
   ⟨167, 5, [(2, 1), (83, 1)]⟩,
   ⟨173, 2, [(2, 2), (43, 1)]⟩,
   ⟨179, 2, [(2, 1), (89, 1)]⟩,
   ⟨181, 2, [(2, 2), (3, 2), (5, 1)]⟩,
   ⟨191, 19, [(2, 1), (5, 1), (19, 1)]⟩,
   ⟨193, 5, [(2, 6), (3, 1)]⟩,
   ⟨197, 2, [(2, 2), (7, 2)]⟩,
   ⟨199, 3, [(2, 1), (3, 2), (11, 1)]⟩]

def witT : List ℕ :=
  [0, 0, 1, 2, 0, 3, 4, 0, 6, 5, 0, 0, 8, 7, 10, 9, 12, 0, 0, 0, 14, 11, 0, 15, 16, 13, 0, 0, 20, 0, 0, 0, 22, 17, 0, 0, 0, 19, 26, 0, 28, 0, 0, 0, 0, 23, 0, 0, 32, 0, 34, 0, 0, 33, 42, 0, 38, 29, 0, 35, 0, 31, 0, 39, 44, 0, 0, 0, 46, 45, 50, 0, 54, 37, 0, 0, 52, 0, 0, 0, 56, 41, 0, 51, 0, 43, 58, 0, 0, 0, 0, 49, 62, 47, 70, 55, 64, 0, 0, 63, 68, 0, 78, 0, 0, 53, 0, 0, 84, 0, 74, 0, 76, 65, 90, 75, 0, 59, 0, 0, 0, 61, 82, 0, 0, 0, 0, 0, 86, 0, 0, 0, 0, 67, 102, 81, 92, 77, 0, 0, 94, 71, 0, 87, 108, 73, 0, 0, 0, 85, 110, 0, 104, 93, 0, 0, 0, 79, 106, 99, 112, 0, 126, 91, 0, 83, 0, 95, 0, 0, 0, 0, 116, 0, 0, 0, 118, 89, 130, 0, 0, 0, 122, 111, 124, 0, 0, 0, 140, 117, 150, 0, 128, 97, 0, 0]

theorem card_pf (n : ℕ) : n.primeFactors.card = ω n := by
  rw [cardDistinctFactors_apply, ← Nat.toFinset_factors, List.card_toFinset]

theorem certT_ok : prattOK [] certT = true := by decide +kernel

theorem excT_ok : excT.all (fun e => goodB e.2 certT && e.2.all (fun q => q.2 != 0) &&
    val e.2 == e.1) = true := by decide +kernel

theorem excT_facts {e : ℕ × List (ℕ × ℕ)} (h : e ∈ excT) :
    Good e.2 ∧ (e.2.all fun q => q.2 != 0) = true ∧ val e.2 = e.1 := by
  have := List.all_eq_true.1 excT_ok e h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨good_of_goodB this.1.1, this.1.2, this.2⟩

theorem excT_card {e : ℕ × List (ℕ × ℕ)} (h : e ∈ excT) :
    e.1.primeFactors.card = e.2.length := by
  obtain ⟨hg, he, hv⟩ := excT_facts h
  rw [card_pf]
  exact cardDistinctFactors_eq e.2 hg he hv rfl

theorem excT_sqf {e : ℕ × List (ℕ × ℕ)} (h : e ∈ excT) (h1 : bigOmegaL e.2 = e.2.length) :
    Squarefree e.1 := by
  obtain ⟨hg, he, hv⟩ := excT_facts h
  have hN0 : e.1 ≠ 0 := by rw [← hv]; exact (val_pos hg.1).ne'
  rw [← cardDistinctFactors_eq_cardFactors_iff_squarefree hN0,
    cardDistinctFactors_eq e.2 hg he hv rfl, cardFactors_eq e.2 hg hv h1]

theorem not_attained (N : ℕ) (h : ∀ n < N + 1, n + Nat.totient n ≠ N) :
    ∀ n, n + Nat.totient n ≠ N := by
  intro n
  by_cases hn : n < N + 1
  · exact h n hn
  · omega

theorem cover : ∀ N < 196, N % 2 = 1 →
    N ∈ excT.map Prod.fst ∨ witT.getD N 0 + Nat.totient (witT.getD N 0) = N := by
  decide +kernel

theorem lower {r B : ℕ} (hB : B ≤ 196) (hexc : ∀ e ∈ excT, e.1 < B → e.2.length ≠ r) {N : ℕ}
    (hN : OMA.S_mo_357473.OddSqfreeProd r N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N) : B ≤ N := by
  obtain ⟨⟨hodd, -, hcard⟩, hno⟩ := hN
  by_contra hlt
  rw [not_le] at hlt
  rcases cover N (by omega) (Nat.odd_iff.1 hodd) with hmem | hw
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
    exact hexc e he hlt (by rw [← excT_card he]; exact hcard)
  · exact hno _ hw

theorem mem_of (r N : ℕ) (l : List (ℕ × ℕ)) (h : (N, l) ∈ excT)
    (h1 : bigOmegaL l = l.length) (hr : l.length = r) (hodd : N % 2 = 1) :
    OMA.S_mo_357473.OddSqfreeProd r N :=
  ⟨Nat.odd_iff.2 hodd, excT_sqf h h1, (excT_card h).trans hr⟩

end MO357473

theorem OMA.solution : type_of% @OMA.S_mo_357473.main := by
  refine ⟨⟨⟨MO357473.mem_of 1 7 [(7, 1)] (by decide) (by decide) (by decide) (by decide),
      MO357473.not_attained 7 (by decide +kernel)⟩,
      fun N hN => MO357473.lower (by norm_num) (by decide +kernel) hN⟩,
    ⟨⟨MO357473.mem_of 2 35 [(5, 1), (7, 1)] (by decide) (by decide) (by decide) (by decide),
      MO357473.not_attained 35 (by decide +kernel)⟩,
      fun N hN => MO357473.lower (by norm_num) (by decide +kernel) hN⟩,
    ⟨⟨MO357473.mem_of 3 195 [(3, 1), (5, 1), (13, 1)] (by decide) (by decide) (by decide)
        (by decide),
      MO357473.not_attained 195 (by decide +kernel)⟩,
      fun N hN => MO357473.lower (by norm_num) (by decide +kernel) hN⟩⟩
