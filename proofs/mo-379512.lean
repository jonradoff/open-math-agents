import OMAStatements.S_mo_379512

-- Problem: Two non-free groups each isomorphic to its free product with a free group
-- Upstream: formal-conjectures statements/mo-379512.lean:0 (declaration OMA.S_mo_379512.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)

namespace MO379512

open OMA.S_mo_379512 Polynomial

noncomputable section

/-! ## Shared helpers -/

/-- group commutator `a b a⁻¹ b⁻¹` -/
def gcomm {M : Type*} [Group M] (a b : M) : M := a * b * a⁻¹ * b⁻¹

lemma map_gcomm {M N : Type*} [Group M] [Group N] (f : M →* N) (a b : M) :
    f (gcomm a b) = gcomm (f a) (f b) := by
  simp [gcomm]

lemma lift_comm {α : Type} {M : Type*} [Group M] (f : FreeGroup α →* M) (a b : FreeGroup α) :
    f (comm a b) = gcomm (f a) (f b) := by
  show f (a * b * a⁻¹ * b⁻¹) = gcomm (f a) (f b)
  simp [gcomm]

/-- `g` starts an infinite chain of single commutators. -/
def Chain {M : Type*} [Group M] (g : M) : Prop :=
  ∃ x y : ℕ → M, x 0 = g ∧ ∀ k, x k = gcomm (x (k + 1)) (y k)

lemma chain_map {M N : Type*} [Group M] [Group N] (f : M →* N) {g : M} (h : Chain g) :
    Chain (f g) := by
  obtain ⟨x, y, h0, hk⟩ := h
  refine ⟨fun k => f (x k), fun k => f (y k), by simp [h0], fun k => ?_⟩
  show f (x k) = gcomm (f (x (k + 1))) (f (y k))
  rw [hk k, map_gcomm]

abbrev GG := PresentedGroup relG
abbrev HH := PresentedGroup relH

/-! ## The group G -/

lemma relG_eq (k : ℕ) : (PresentedGroup.of (Sum.inl k) : GG) =
    gcomm (PresentedGroup.of (Sum.inl (k + 1))) (PresentedGroup.of (Sum.inr k)) := by
  have h : PresentedGroup.mk relG
      (comm (FreeGroup.of (Sum.inl (k + 1))) (FreeGroup.of (Sum.inr k)) *
        (FreeGroup.of (Sum.inl k))⁻¹) = 1 :=
    PresentedGroup.one_of_mem ⟨k, rfl⟩
  rw [map_mul, map_inv, lift_comm] at h
  exact (mul_inv_eq_one.mp h).symm

lemma chain_G : Chain (PresentedGroup.of (Sum.inl 0) : GG) :=
  ⟨fun k => PresentedGroup.of (Sum.inl k), fun k => PresentedGroup.of (Sum.inr k), rfl, relG_eq⟩

/-- a 3-cycle and a transposition in `S₃` -/
def cyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
def trn : Equiv.Perm (Fin 3) := Equiv.swap 0 1

def fG : ℕ ⊕ ℕ → Equiv.Perm (Fin 3)
  | Sum.inl n => if n % 2 = 0 then cyc else cyc⁻¹
  | Sum.inr _ => trn

lemma fG_rel : ∀ r ∈ relG, FreeGroup.lift fG r = 1 := by
  rintro r ⟨n, rfl⟩
  simp only [map_mul, map_inv, lift_comm, FreeGroup.lift_apply_of, fG, gcomm]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_pos h, if_neg (show ¬ (n + 1) % 2 = 0 by omega)]
    decide
  · rw [if_neg (show ¬ n % 2 = 0 by omega), if_pos (show (n + 1) % 2 = 0 by omega)]
    decide

lemma G_ne : (PresentedGroup.of (Sum.inl 0) : GG) ≠ 1 := by
  intro h
  have := congrArg (PresentedGroup.toGroup fG_rel) h
  rw [PresentedGroup.toGroup.of, map_one] at this
  revert this
  decide

/-! ## Matrices over `ℤ[X]` -/

abbrev Mat := Matrix (Fin 2) (Fin 2) (Polynomial ℤ)
abbrev GL2 := Mat ˣ

/-- `M ≡ 1` modulo `c` -/
def Cong (c : Polynomial ℤ) (M : Mat) : Prop := ∃ A : Mat, M = 1 + c • A

lemma cong_comm {c d : Polynomial ℤ} {g h : GL2} (hg : Cong c (g : Mat)) (hh : Cong d (h : Mat)) :
    Cong (c * d) ((gcomm g h : GL2) : Mat) := by
  obtain ⟨A, hA⟩ := hg
  obtain ⟨B, hB⟩ := hh
  refine ⟨(A * B - B * A) * ((g⁻¹ : GL2) : Mat) * ((h⁻¹ : GL2) : Mat), ?_⟩
  have e1 : (g : Mat) * (h : Mat) = (h : Mat) * (g : Mat) + (c * d) • (A * B - B * A) := by
    rw [hA, hB]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, mul_comm d c, smul_sub]
    abel
  have e2 : (g : Mat) * ((g⁻¹ : GL2) : Mat) = 1 := Units.mul_inv g
  have e3 : (h : Mat) * ((h⁻¹ : GL2) : Mat) = 1 := Units.mul_inv h
  have e4 : ((gcomm g h : GL2) : Mat) =
      (g : Mat) * h * ((g⁻¹ : GL2) : Mat) * ((h⁻¹ : GL2) : Mat) := by
    simp [gcomm, Units.val_mul]
  rw [e4, e1, add_mul, add_mul, mul_assoc (h : Mat) (g : Mat), e2, mul_one, e3,
    smul_mul_assoc, smul_mul_assoc]

lemma chain_kill (x y : ℕ → GL2) (hxy : ∀ k, x k = gcomm (x (k + 1)) (y k))
    (hx : ∀ k, Cong X (x k : Mat)) (hy : ∀ k, Cong X (y k : Mat)) : x 0 = 1 := by
  have key : ∀ n k, Cong (X ^ (n + 1)) (x k : Mat) := by
    intro n
    induction n with
    | zero => intro k; simpa using hx k
    | succ n ih =>
      intro k
      rw [hxy k, pow_succ]
      exact cong_comm (ih (k + 1)) (hy k)
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hdvd : ∀ n, X ^ (n + 1) ∣ ((x 0 : Mat) i j - (1 : Mat) i j) := by
    intro n
    obtain ⟨A, hA⟩ := key n 0
    refine ⟨A i j, ?_⟩
    rw [hA]
    simp
  have hz : (x 0 : Mat) i j - (1 : Mat) i j = 0 := by
    ext d
    have := (Polynomial.X_pow_dvd_iff.mp (hdvd d)) d (by omega)
    simpa using this
  rw [Units.val_one]
  exact sub_eq_zero.mp hz

/-- the congruence subgroup of level `X` -/
def Gam : Subgroup GL2 where
  carrier := {g | Cong X (g : Mat)}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A + B + (X : Polynomial ℤ) • (A * B), ?_⟩
    rw [Units.val_mul, hA, hB]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, smul_add, smul_smul]
    abel
  inv_mem' := by
    rintro a ⟨A, hA⟩
    show ∃ B : Mat, ((a⁻¹ : GL2) : Mat) = 1 + X • B
    refine ⟨-(A * ((a⁻¹ : GL2) : Mat)), ?_⟩
    have h1 : (a : Mat) * ((a⁻¹ : GL2) : Mat) = 1 := Units.mul_inv a
    rw [hA, add_mul, one_mul, smul_mul_assoc] at h1
    rw [smul_neg, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq h1

lemma chain_kill' {M : Type*} [Group M] (f : M →* GL2) (hf : ∀ a, f a ∈ Gam) {g : M}
    (hg : Chain g) : f g = 1 := by
  obtain ⟨x, y, rfl, hk⟩ := hg
  exact chain_kill (fun k => f (x k)) (fun k => f (y k))
    (fun k => by show f (x k) = gcomm (f (x (k + 1))) (f (y k)); rw [hk k, map_gcomm]) (fun k => hf _) (fun k => hf _)

/-! ## Explicit elements -/

namespace WB

/-- entrywise check of a `2 x 2` matrix identity over `ℤ[X]` -/
lemma mat_ext {a b c d a' b' c' d' : Polynomial ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : (!![a, b; c, d] : Mat) = !![a', b'; c', d'] := by
  rw [h1, h2, h3, h4]

/-- `1 + c • A` written out entrywise -/
lemma one_add_smul (c a b d e : Polynomial ℤ) :
    (1 : Mat) + c • !![a, b; d, e] = !![1 + c * a, c * b; c * d, 1 + c * e] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end WB

def Zm : GL2 := ⟨!![1, X; 0, 1], !![1, -X; 0, 1],
  (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; apply WB.mat_ext <;> ring),
  (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; apply WB.mat_ext <;> ring)⟩
def Tm : GL2 := ⟨!![1, 0; X, 1], !![1, 0; -X, 1],
  (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; apply WB.mat_ext <;> ring),
  (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; apply WB.mat_ext <;> ring)⟩

def g0 : GL2 := gcomm Zm Tm

lemma g0_val : (g0 : Mat) = !![1 + X ^ 2 + X ^ 4, -X ^ 3; X ^ 3, 1 - X ^ 2] := by
  have hZ : (Zm : Mat) = !![1, X; 0, 1] := rfl
  have hZi : ((Zm⁻¹ : GL2) : Mat) = !![1, -X; 0, 1] := rfl
  have hT : (Tm : Mat) = !![1, 0; X, 1] := rfl
  have hTi : ((Tm⁻¹ : GL2) : Mat) = !![1, 0; -X, 1] := rfl
  rw [g0, gcomm, Units.val_mul, Units.val_mul, Units.val_mul, hZi, hTi, hZ, hT]
  simp only [Matrix.mul_fin_two]
  apply WB.mat_ext <;> ring

lemma g0_inv_val : ((g0⁻¹ : GL2) : Mat) = !![1 - X ^ 2, X ^ 3; -X ^ 3, 1 + X ^ 2 + X ^ 4] := by
  have hZ : (Zm : Mat) = !![1, X; 0, 1] := rfl
  have hZi : ((Zm⁻¹ : GL2) : Mat) = !![1, -X; 0, 1] := rfl
  have hT : (Tm : Mat) = !![1, 0; X, 1] := rfl
  have hTi : ((Tm⁻¹ : GL2) : Mat) = !![1, 0; -X, 1] := rfl
  rw [g0, gcomm]
  simp only [mul_inv_rev, inv_inv, Units.val_mul]
  rw [hZi, hTi, hZ, hT]
  simp only [Matrix.mul_fin_two]
  apply WB.mat_ext <;> ring

/-- parabolic element fixing `s` -/
def Par (s : ℤ) : GL2 :=
  ⟨!![1 + C s * X, -(C s) ^ 2 * X; X, 1 - C s * X],
   !![1 - C s * X, (C s) ^ 2 * X; -X, 1 + C s * X],
   (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; apply WB.mat_ext <;> ring),
   (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; apply WB.mat_ext <;> ring)⟩

lemma par_zpow (s n : ℤ) : ((Par s ^ n : GL2) : Mat) =
    !![1 + C n * C s * X, -(C n) * (C s) ^ 2 * X; C n * X, 1 - C n * C s * X] := by
  have hP : ((Par s : GL2) : Mat) = !![1 + C s * X, -(C s) ^ 2 * X; X, 1 - C s * X] := rfl
  have hPi : (((Par s)⁻¹ : GL2) : Mat) = !![1 - C s * X, (C s) ^ 2 * X; -X, 1 + C s * X] := rfl
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one, Matrix.one_fin_two]
    apply WB.mat_ext <;> simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, hP, Matrix.mul_fin_two]
    simp only [map_add, map_one]
    apply WB.mat_ext <;> ring
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hPi, Matrix.mul_fin_two]
    simp only [map_sub, map_neg, map_one]
    apply WB.mat_ext <;> ring

lemma Zm_mem : Zm ∈ Gam := by
  show Cong X (Zm : Mat)
  refine ⟨!![0, 1; 0, 0], ?_⟩
  rw [WB.one_add_smul]
  show (!![1, X; 0, 1] : Mat) = _
  apply WB.mat_ext <;> ring
lemma Tm_mem : Tm ∈ Gam := by
  show Cong X (Tm : Mat)
  refine ⟨!![0, 0; 1, 0], ?_⟩
  rw [WB.one_add_smul]
  show (!![1, 0; X, 1] : Mat) = _
  apply WB.mat_ext <;> ring
lemma Par_mem (s : ℤ) : Par s ∈ Gam := by
  show Cong X (Par s : Mat)
  refine ⟨!![C s, -(C s) ^ 2; 1, -C s], ?_⟩
  rw [WB.one_add_smul]
  show (!![1 + C s * X, -(C s) ^ 2 * X; X, 1 - C s * X] : Mat) = _
  apply WB.mat_ext <;> ring
lemma g0_mem : g0 ∈ Gam := by
  unfold g0 gcomm
  exact Gam.mul_mem (Gam.mul_mem (Gam.mul_mem Zm_mem Tm_mem) (Gam.inv_mem Zm_mem))
    (Gam.inv_mem Tm_mem)

/-! ## Ping-pong -/

def pc (M : GL2) : Polynomial ℤ := (M : Mat) 0 0
def qc (M : GL2) : Polynomial ℤ := (M : Mat) 1 0

namespace WA

lemma g0_00 : (g0 : Mat) 0 0 = 1 + X ^ 2 + X ^ 4 := by
  rw [g0_val]
  rfl

lemma g0_01 : (g0 : Mat) 0 1 = -X ^ 3 := by
  rw [g0_val]
  rfl

lemma g0_10 : (g0 : Mat) 1 0 = X ^ 3 := by
  rw [g0_val]
  rfl

lemma g0_11 : (g0 : Mat) 1 1 = 1 - X ^ 2 := by
  rw [g0_val]
  rfl

lemma gi_00 : ((g0⁻¹ : GL2) : Mat) 0 0 = 1 - X ^ 2 := by
  rw [g0_inv_val]
  rfl

lemma gi_01 : ((g0⁻¹ : GL2) : Mat) 0 1 = X ^ 3 := by
  rw [g0_inv_val]
  rfl

lemma gi_10 : ((g0⁻¹ : GL2) : Mat) 1 0 = -X ^ 3 := by
  rw [g0_inv_val]
  rfl

lemma gi_11 : ((g0⁻¹ : GL2) : Mat) 1 1 = 1 + X ^ 2 + X ^ 4 := by
  rw [g0_inv_val]
  rfl

lemma par_00 (s n : ℤ) : ((Par s ^ n : GL2) : Mat) 0 0 = 1 + C n * C s * X := by
  rw [par_zpow]
  rfl

lemma par_01 (s n : ℤ) : ((Par s ^ n : GL2) : Mat) 0 1 = -(C n) * (C s) ^ 2 * X := by
  rw [par_zpow]
  rfl

lemma par_10 (s n : ℤ) : ((Par s ^ n : GL2) : Mat) 1 0 = C n * X := by
  rw [par_zpow]
  rfl

lemma par_11 (s n : ℤ) : ((Par s ^ n : GL2) : Mat) 1 1 = 1 - C n * C s * X := by
  rw [par_zpow]
  rfl

end WA

lemma col_ne (M : GL2) : pc M ≠ 0 ∨ qc M ≠ 0 := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  obtain ⟨hp, hq⟩ := hc
  have hp' : (M : Mat) 0 0 = 0 := hp
  have hq' : (M : Mat) 1 0 = 0 := hq
  have h1 : ((M⁻¹ : GL2) : Mat) * (M : Mat) = 1 := Units.inv_mul M
  have h2 := congrFun (congrFun h1 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, hp', hq', mul_zero, mul_zero, add_zero,
    Matrix.one_apply_eq] at h2
  exact zero_ne_one h2

lemma pc_mul (g M : GL2) : pc (g * M) = (g : Mat) 0 0 * pc M + (g : Mat) 0 1 * qc M := by
  simp [pc, qc, Matrix.mul_apply, Fin.sum_univ_two]

lemma qc_mul (g M : GL2) : qc (g * M) = (g : Mat) 1 0 * pc M + (g : Mat) 1 1 * qc M := by
  simp [pc, qc, Matrix.mul_apply, Fin.sum_univ_two]

lemma deg_key (p q : Polynomial ℤ) (hp : p ≠ 0) (h : q.degree ≤ p.degree) :
    (X ^ 3 * p + (1 - X ^ 2) * q).degree < ((1 + X ^ 2 + X ^ 4) * p - X ^ 3 * q).degree := by
  have hd : p.degree = (p.natDegree : WithBot ℕ) := degree_eq_natDegree hp
  have hq : q.degree ≤ (p.natDegree : WithBot ℕ) := h.trans hd.le
  have e4 : (1 + X ^ 2 + X ^ 4 : Polynomial ℤ).degree = 4 := by
    compute_degree!
  have e2 : (1 - X ^ 2 : Polynomial ℤ).degree = 2 := by
    compute_degree!
  have hA : ((1 + X ^ 2 + X ^ 4) * p).degree = ((4 + p.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_mul, e4, hd]
    norm_cast
  have hB : (X ^ 3 * q).degree ≤ ((3 + p.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_X_pow]
    push_cast
    gcongr
  have hC : (X ^ 3 * p).degree = ((3 + p.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_X_pow, hd]
    norm_cast
  have hD : ((1 - X ^ 2) * q).degree ≤ ((2 + p.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_mul, e2]
    push_cast
    gcongr
  have h34 : ((3 + p.natDegree : ℕ) : WithBot ℕ) < ((4 + p.natDegree : ℕ) : WithBot ℕ) := by
    exact_mod_cast (show 3 + p.natDegree < 4 + p.natDegree by omega)
  have h23 : ((2 + p.natDegree : ℕ) : WithBot ℕ) < ((3 + p.natDegree : ℕ) : WithBot ℕ) := by
    exact_mod_cast (show 2 + p.natDegree < 3 + p.natDegree by omega)
  rw [degree_sub_eq_left_of_degree_lt (lt_of_le_of_lt hB (h34.trans_eq hA.symm)), hA,
    degree_add_eq_left_of_degree_lt (lt_of_le_of_lt hD (h23.trans_eq hC.symm)), hC]
  exact h34

lemma deg_par (q h : Polynomial ℤ) (n : ℤ) (hn : n ≠ 0) (hh : h ≠ 0) (hq : q.degree ≤ h.degree) :
    h.degree < (q + C n * X * h).degree := by
  have hd : h.degree = (h.natDegree : WithBot ℕ) := degree_eq_natDegree hh
  have e : (C n * X * h).degree = ((1 + h.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_C_mul_X hn, hd]
    norm_cast
  have hlt : h.degree < ((1 + h.natDegree : ℕ) : WithBot ℕ) := by
    rw [hd]
    exact_mod_cast (show h.natDegree < 1 + h.natDegree by omega)
  rw [degree_add_eq_right_of_degree_lt (lt_of_le_of_lt hq (hlt.trans_eq e.symm)), e]
  exact hlt

lemma deg_eq_of_mem (s : ℤ) (hs : s ≠ 0) (p q : Polynomial ℤ) (hlt : (p - C s * q).degree < q.degree) :
    p.degree = q.degree := by
  have e : (C s * q).degree = q.degree := degree_C_mul hs
  calc p.degree = ((p - C s * q) + C s * q).degree := by rw [sub_add_cancel]
    _ = (C s * q).degree := degree_add_eq_right_of_degree_lt (hlt.trans_eq e.symm)
    _ = q.degree := e

lemma deg_disj (s s' : ℤ) (hss : s ≠ s') (p q : Polynomial ℤ) (h1 : (p - C s * q).degree < q.degree)
    (h2 : (p - C s' * q).degree < q.degree) : False := by
  have hne : s' - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hss)
  have e : C (s' - s) * q = (p - C s * q) - (p - C s' * q) := by
    rw [C_sub]
    ring
  have h3 : (C (s' - s) * q).degree < q.degree := by
    rw [e]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt h1 h2)
  rw [degree_C_mul hne] at h3
  exact lt_irrefl _ h3

def Xh : Set GL2 := {M | (pc M).degree ≠ (qc M).degree}
def Xp (s : ℤ) : Set GL2 := {M | (pc M - C s * qc M).degree < (qc M).degree}

lemma g0_pow_pos (k : ℕ) (M : GL2) (hM : (qc M).degree ≤ (pc M).degree) :
    (qc (g0 ^ (k + 1) * M)).degree < (pc (g0 ^ (k + 1) * M)).degree := by
  have step : ∀ N : GL2, (qc N).degree ≤ (pc N).degree →
      (qc (g0 * N)).degree < (pc (g0 * N)).degree := by
    intro N hN
    have hp : pc N ≠ 0 := by
      intro h0
      rw [h0, degree_zero, le_bot_iff, degree_eq_bot] at hN
      rcases col_ne N with h | h
      · exact h h0
      · exact h hN
    have e1 : pc (g0 * N) = (1 + X ^ 2 + X ^ 4) * pc N - X ^ 3 * qc N := by
      rw [pc_mul, WA.g0_00, WA.g0_01]
      ring
    have e2 : qc (g0 * N) = X ^ 3 * pc N + (1 - X ^ 2) * qc N := by
      rw [qc_mul, WA.g0_10, WA.g0_11]
    rw [e1, e2]
    exact deg_key (pc N) (qc N) hp hN
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    exact step M hM
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact step _ ih.le

lemma g0_pow_neg (k : ℕ) (M : GL2) (hM : (pc M).degree ≤ (qc M).degree) :
    (pc (g0⁻¹ ^ (k + 1) * M)).degree < (qc (g0⁻¹ ^ (k + 1) * M)).degree := by
  have step : ∀ N : GL2, (pc N).degree ≤ (qc N).degree →
      (pc (g0⁻¹ * N)).degree < (qc (g0⁻¹ * N)).degree := by
    intro N hN
    have hq : qc N ≠ 0 := by
      intro h0
      rw [h0, degree_zero, le_bot_iff, degree_eq_bot] at hN
      rcases col_ne N with h | h
      · exact h hN
      · exact h h0
    have e1 : pc (g0⁻¹ * N) = X ^ 3 * qc N + (1 - X ^ 2) * pc N := by
      rw [pc_mul, WA.gi_00, WA.gi_01]
      ring
    have e2 : qc (g0⁻¹ * N) = (1 + X ^ 2 + X ^ 4) * qc N - X ^ 3 * pc N := by
      rw [qc_mul, WA.gi_10, WA.gi_11]
      ring
    rw [e1, e2]
    exact deg_key (qc N) (pc N) hq hN
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    exact step M hM
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact step _ ih.le

lemma g0_zpow_mem (s : ℤ) (hs : s ≠ 0) (n : ℤ) (hn : n ≠ 0) (M : GL2) (hM : M ∈ Xp s) :
    g0 ^ n * M ∈ Xh := by
  have hM' : (pc M - C s * qc M).degree < (qc M).degree := hM
  have he : (pc M).degree = (qc M).degree := deg_eq_of_mem s hs (pc M) (qc M) hM'
  show (pc (g0 ^ n * M)).degree ≠ (qc (g0 ^ n * M)).degree
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (g0_pow_neg k M he.le).ne
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    rw [zpow_natCast]
    exact (g0_pow_pos k M he.ge).ne'

lemma par_zpow_mem (s : ℤ) (n : ℤ) (hn : n ≠ 0) (M : GL2) (hM : M ∉ Xp s) :
    Par s ^ n * M ∈ Xp s := by
  have hM1 : ¬ (pc M - C s * qc M).degree < (qc M).degree := hM
  have hM' : (qc M).degree ≤ (pc M - C s * qc M).degree := not_lt.mp hM1
  have hh : pc M - C s * qc M ≠ 0 := by
    intro h0
    have hq0 : qc M = 0 := by
      rw [h0, degree_zero, le_bot_iff, degree_eq_bot] at hM'
      exact hM'
    have hp0 : pc M = 0 := by
      rw [hq0, mul_zero, sub_zero] at h0
      exact h0
    rcases col_ne M with h | h
    · exact h hp0
    · exact h hq0
  have eqq : qc (Par s ^ n * M) = qc M + C n * X * (pc M - C s * qc M) := by
    rw [qc_mul, WA.par_10, WA.par_11]
    ring
  have eqp : pc (Par s ^ n * M) - C s * qc (Par s ^ n * M) = pc M - C s * qc M := by
    rw [pc_mul, qc_mul, WA.par_00, WA.par_01, WA.par_10, WA.par_11]
    ring
  show (pc (Par s ^ n * M) - C s * qc (Par s ^ n * M)).degree < (qc (Par s ^ n * M)).degree
  rw [eqp, eqq]
  exact deg_par (qc M) (pc M - C s * qc M) n hn hh hM'

lemma Xh_ne : Xh.Nonempty := by
  refine ⟨1, ?_⟩
  have e1 : pc 1 = 1 := by
    simp [pc]
  have e2 : qc 1 = 0 := by
    simp [qc]
  show (pc 1).degree ≠ (qc 1).degree
  rw [e1, e2, degree_one, degree_zero]
  exact WithBot.coe_ne_bot

lemma Xp_ne (s : ℤ) : (Xp s).Nonempty := by
  refine ⟨⟨!![C s, -1; 1, 0], !![0, 1; -1, C s], ?_, ?_⟩, ?_⟩
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp
  · show (C s - C s * 1).degree < (1 : Polynomial ℤ).degree
    rw [mul_one, sub_self, degree_zero, degree_one]
    exact WithBot.bot_lt_coe 0

lemma Xh_Xp (s : ℤ) (hs : s ≠ 0) : Disjoint Xh (Xp s) := by
  rw [Set.disjoint_left]
  intro M h1 h2
  have h1' : (pc M).degree ≠ (qc M).degree := h1
  have h2' : (pc M - C s * qc M).degree < (qc M).degree := h2
  exact h1' (deg_eq_of_mem s hs (pc M) (qc M) h2')

lemma Xp_Xp (s s' : ℤ) (hss : s ≠ s') : Disjoint (Xp s) (Xp s') := by
  rw [Set.disjoint_left]
  intro M h1 h2
  exact deg_disj s s' hss (pc M) (qc M) h1 h2

open Monoid in
lemma pp_inj {ι : Type*} [Nontrivial ι] (a : ι → GL2) (Xs : ι → Set GL2)
    (hne : ∀ i, (Xs i).Nonempty) (hdisj : Pairwise (Function.onFun Disjoint Xs))
    (hpp : ∀ i j, i ≠ j → ∀ n : ℤ, n ≠ 0 → ∀ M ∈ Xs j, a i ^ n * M ∈ Xs i) :
    Function.Injective (FreeGroup.lift a) := by
  have hfac : FreeGroup.lift a =
      (CoprodI.lift fun i => FreeGroup.lift fun _ => a i).comp
        (@freeGroupEquivCoprodI ι).toMonoidHom := by
    ext i
    simp
  rw [hfac, MonoidHom.coe_comp]
  clear hfac
  refine Function.Injective.comp ?_ (MulEquiv.injective freeGroupEquivCoprodI)
  refine CoprodI.lift_injective_of_ping_pong (fun i => FreeGroup.lift fun _ => a i) ?_ Xs hne
    hdisj ?_
  · inhabit ι
    right
    use Inhabited.default
    rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact Cardinal.natCast_le_aleph0
  · intro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n hne1
    rw [show FreeGroup.freeGroupUnitEquivInt.symm n = FreeGroup.of () ^ n from rfl]
    simp only [map_zpow, FreeGroup.lift_apply_of]
    have hnne0 : n ≠ 0 := by
      rintro rfl
      apply hne1
      simp [FreeGroup.freeGroupUnitEquivInt]
    rintro _ ⟨M, hM, rfl⟩
    exact hpp i j hij n hnne0 M hM

/-! ## The group H -/

/-- generators of the `m`-th free stage: `none` is `a_m`, `some (k, j)` with `k < m` -/
abbrev Iota (m : ℕ) := Option {p : ℕ × Fin 3 // p.1 < m}

def sv (p : ℕ × Fin 3) : ℤ := 3 * (p.1 : ℤ) + (p.2 : ℤ) + 1

lemma sv_ne (p : ℕ × Fin 3) : sv p ≠ 0 := by
  unfold sv; omega

lemma sv_inj {p p' : ℕ × Fin 3} (h : sv p = sv p') : p = p' := by
  obtain ⟨k, j⟩ := p
  obtain ⟨k', j'⟩ := p'
  unfold sv at h
  have hj := j.isLt
  have hj' := j'.isLt
  simp only at h
  have h1 : k = k' := by omega
  have h2 : (j : ℕ) = j' := by omega
  exact Prod.ext h1 (Fin.ext h2)

def aH (m : ℕ) : Iota m → GL2
  | none => g0
  | some p => Par (sv p.1)

def XH (m : ℕ) : Iota m → Set GL2
  | none => Xh
  | some p => Xp (sv p.1)

lemma rho_inj (m : ℕ) (hm : 0 < m) : Function.Injective (FreeGroup.lift (aH m)) := by
  have : Nontrivial (Iota m) := ⟨⟨none, some ⟨(0, 0), hm⟩, by simp⟩⟩
  apply pp_inj (aH m) (XH m)
  · intro i
    cases i with
    | none => exact Xh_ne
    | some p => exact Xp_ne _
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some q => exact Xh_Xp _ (sv_ne _)
    | some p =>
      cases j with
      | none => exact (Xh_Xp _ (sv_ne _)).symm
      | some q =>
        apply Xp_Xp
        intro h
        apply hij
        congr 1
        exact Subtype.ext (sv_inj h)
  · intro i j hij n hn M hM
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some q => exact g0_zpow_mem _ (sv_ne _) n hn M hM
    | some p =>
      apply par_zpow_mem _ n hn M
      intro hM'
      cases j with
      | none => exact Set.disjoint_left.mp (Xh_Xp _ (sv_ne _)) hM hM'
      | some q =>
        have hpq : sv q.1 ≠ sv p.1 := by
          intro h
          apply hij
          congr 1
          exact Subtype.ext (sv_inj h).symm
        exact Set.disjoint_left.mp (Xp_Xp _ _ hpq) hM hM'

def phiH (m : ℕ) : FreeGroup (Iota m) →* HH :=
  FreeGroup.lift fun i => match i with
    | none => PresentedGroup.of (Sum.inl m)
    | some p => PresentedGroup.of (Sum.inr p.1)

lemma relH_eq (k : ℕ) : (PresentedGroup.of (Sum.inl k) : HH) =
    gcomm (PresentedGroup.of (Sum.inl (k + 1))) (PresentedGroup.of (Sum.inr (k, 0))) *
      gcomm (PresentedGroup.of (Sum.inr (k, 1))) (PresentedGroup.of (Sum.inr (k, 2))) := by
  have h : PresentedGroup.mk relH
      (comm (FreeGroup.of (Sum.inl (k + 1))) (FreeGroup.of (Sum.inr (k, 0))) *
        comm (FreeGroup.of (Sum.inr (k, 1))) (FreeGroup.of (Sum.inr (k, 2))) *
        (FreeGroup.of (Sum.inl k))⁻¹) = 1 :=
    PresentedGroup.one_of_mem ⟨k, rfl⟩
  rw [map_mul, map_mul, map_inv, lift_comm, lift_comm] at h
  exact (mul_inv_eq_one.mp h).symm

lemma of_inr_mem (p : ℕ × Fin 3) (m : ℕ) (h : p.1 < m) :
    (PresentedGroup.of (Sum.inr p) : HH) ∈ (phiH m).range :=
  ⟨FreeGroup.of (some ⟨p, h⟩), by simp [phiH]⟩

lemma of_inl_mem (d : ℕ) : ∀ k m, k + d = m →
    (PresentedGroup.of (Sum.inl k) : HH) ∈ (phiH m).range := by
  induction d with
  | zero =>
    intro k m h
    have hm : m = k := by omega
    subst hm
    exact ⟨FreeGroup.of none, by simp [phiH]⟩
  | succ d ih =>
    intro k m h
    rw [relH_eq k]
    have h1 := ih (k + 1) m (by omega)
    have hk : k < m := by omega
    have q0 := of_inr_mem (k, 0) m hk
    have q1 := of_inr_mem (k, 1) m hk
    have q2 := of_inr_mem (k, 2) m hk
    unfold gcomm
    exact mul_mem (mul_mem (mul_mem (mul_mem h1 q0) (inv_mem h1)) (inv_mem q0))
      (mul_mem (mul_mem (mul_mem q1 q2) (inv_mem q1)) (inv_mem q2))

def Cov : Subgroup HH where
  carrier := {h | ∃ n, ∀ m, n ≤ m → h ∈ (phiH m).range}
  one_mem' := ⟨0, fun m _ => one_mem _⟩
  mul_mem' := by
    rintro a b ⟨n1, h1⟩ ⟨n2, h2⟩
    exact ⟨max n1 n2, fun m hm => mul_mem (h1 m (le_of_max_le_left hm))
      (h2 m (le_of_max_le_right hm))⟩
  inv_mem' := by
    rintro a ⟨n, h⟩
    exact ⟨n, fun m hm => inv_mem (h m hm)⟩

lemma cover (h : HH) : ∃ n, ∀ m, n ≤ m → h ∈ (phiH m).range := by
  have : h ∈ Cov := by
    apply PresentedGroup.generated_by relH Cov
    intro j
    cases j with
    | inl k =>
      show ∃ n, ∀ m, n ≤ m → _ ∈ (phiH m).range
      exact ⟨k, fun m hm => of_inl_mem (m - k) k m (by omega)⟩
    | inr p =>
      show ∃ n, ∀ m, n ≤ m → _ ∈ (phiH m).range
      exact ⟨p.1 + 1, fun m hm => of_inr_mem p m (by omega)⟩
  exact this

def Bseq (m : ℕ) : ℕ → GL2
  | 0 => g0
  | d + 1 => gcomm (Bseq m d) (Par (sv (m - d - 1, 0))) *
      gcomm (Par (sv (m - d - 1, 1))) (Par (sv (m - d - 1, 2)))

def fH (m : ℕ) : ℕ ⊕ (ℕ × Fin 3) → GL2
  | Sum.inl k => if k ≤ m then Bseq m (m - k) else 1
  | Sum.inr p => if p.1 < m then Par (sv p) else
      if p.1 = m then (if p.2 = 1 then Zm else if p.2 = 2 then Tm else 1) else 1

lemma fH_rel (m : ℕ) : ∀ r ∈ relH, FreeGroup.lift (fH m) r = 1 := by
  rintro r ⟨k, rfl⟩
  simp only [map_mul, map_inv, lift_comm, FreeGroup.lift_apply_of]
  rw [mul_inv_eq_one]
  rcases lt_trichotomy k m with hk | hk | hk
  · have hd : m - k = (m - (k + 1)) + 1 := by omega
    have e1 : fH m (Sum.inl (k + 1)) = Bseq m (m - (k + 1)) := by
      simp only [fH]
      rw [if_pos (show k + 1 ≤ m by omega)]
    have e2 : fH m (Sum.inl k) = Bseq m ((m - (k + 1)) + 1) := by
      simp only [fH]
      rw [if_pos (show k ≤ m by omega), hd]
    have e3 : ∀ j : Fin 3, fH m (Sum.inr (k, j)) = Par (sv (k, j)) := by
      intro j
      simp only [fH]
      rw [if_pos hk]
    have e4 : m - (m - (k + 1)) - 1 = k := by omega
    rw [e1, e2, e3, e3, e3]
    show _ = gcomm (Bseq m (m - (k + 1))) (Par (sv (m - (m - (k + 1)) - 1, 0))) *
      gcomm (Par (sv (m - (m - (k + 1)) - 1, 1))) (Par (sv (m - (m - (k + 1)) - 1, 2)))
    rw [e4]
  · subst hk
    have e1 : fH k (Sum.inl (k + 1)) = 1 := by simp [fH]
    have e2 : fH k (Sum.inl k) = g0 := by simp [fH, Bseq]
    have e5 : fH k (Sum.inr (k, 0)) = 1 := by simp [fH]
    have e6 : fH k (Sum.inr (k, 1)) = Zm := by simp [fH]
    have e7 : fH k (Sum.inr (k, 2)) = Tm := by simp [fH]
    rw [e1, e2, e5, e6, e7]
    simp [gcomm, g0]
  · have e1 : fH m (Sum.inl (k + 1)) = 1 := by
      simp only [fH]
      rw [if_neg (show ¬ k + 1 ≤ m by omega)]
    have e2 : fH m (Sum.inl k) = 1 := by
      simp only [fH]
      rw [if_neg (show ¬ k ≤ m by omega)]
    have e3 : ∀ j : Fin 3, fH m (Sum.inr (k, j)) = 1 := by
      intro j
      simp only [fH]
      rw [if_neg (show ¬ k < m by omega), if_neg (show ¬ k = m by omega)]
    rw [e1, e2, e3, e3, e3]
    simp [gcomm]

def psiH (m : ℕ) : HH →* GL2 := PresentedGroup.toGroup (fH_rel m)

lemma psi_phi (m : ℕ) : (psiH m).comp (phiH m) = FreeGroup.lift (aH m) := by
  ext i
  cases i with
  | none => simp [psiH, phiH, aH, fH, Bseq]
  | some p => simp [psiH, phiH, aH, fH, p.2]

lemma gcomm_mem {a b : GL2} (ha : a ∈ Gam) (hb : b ∈ Gam) : gcomm a b ∈ Gam :=
  Gam.mul_mem (Gam.mul_mem (Gam.mul_mem ha hb) (Gam.inv_mem ha)) (Gam.inv_mem hb)

lemma Bseq_mem (m d : ℕ) : Bseq m d ∈ Gam := by
  induction d with
  | zero => exact g0_mem
  | succ d ih =>
    exact Gam.mul_mem (gcomm_mem ih (Par_mem _)) (gcomm_mem (Par_mem _) (Par_mem _))

lemma fH_mem (m : ℕ) (x : ℕ ⊕ (ℕ × Fin 3)) : fH m x ∈ Gam := by
  cases x with
  | inl k =>
    simp only [fH]
    split_ifs
    all_goals first
      | exact Bseq_mem _ _
      | exact Gam.one_mem
  | inr p =>
    simp only [fH]
    split_ifs
    all_goals first
      | exact Par_mem _
      | exact Zm_mem
      | exact Tm_mem
      | exact Gam.one_mem

lemma psi_mem (m : ℕ) (h : HH) : psiH m h ∈ Gam := by
  have : h ∈ Gam.comap (psiH m) := by
    apply PresentedGroup.generated_by relH (Gam.comap (psiH m))
    intro j
    show psiH m (PresentedGroup.of j) ∈ Gam
    simp only [psiH, PresentedGroup.toGroup.of]
    exact fH_mem m j
  exact this

lemma H_no_chain (h : HH) (hc : Chain h) : h = 1 := by
  obtain ⟨n, hn⟩ := cover h
  obtain ⟨w, rfl⟩ := hn (n + 1) (by omega)
  have h1 : psiH (n + 1) (phiH (n + 1) w) = 1 :=
    chain_kill' (psiH (n + 1)) (psi_mem (n + 1)) hc
  have h2 : FreeGroup.lift (aH (n + 1)) w = 1 := by
    rw [← psi_phi]; exact h1
  have h3 : w = 1 := rho_inj (n + 1) (by omega) (h2.trans (map_one _).symm)
  rw [h3, map_one]

end

end MO379512

theorem OMA.solution : type_of% @OMA.S_mo_379512.main := by
  refine ⟨fun e => ?_⟩
  have h1 := MO379512.chain_map e.toMonoidHom MO379512.chain_G
  have h2 := MO379512.H_no_chain _ h1
  exact MO379512.G_ne (e.injective (h2.trans (map_one e).symm))
