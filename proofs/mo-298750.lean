import OMAStatements.S_mo_298750

open Set Metric Filter Topology
open scoped ENNReal NNReal

namespace OMA.P_mo_298750

/-- Scales: `R 0 = 2`, `R (B + 1) = R B ^ (B + 2)`. -/
def R : ℕ → ℕ
  | 0 => 2
  | B + 1 => R B ^ (B + 2)

lemma R_succ (B : ℕ) : R (B + 1) = R B ^ (B + 2) := rfl

lemma R_ge (B : ℕ) : B + 2 ≤ R B ∧ 2 * R B ≤ R (B + 1) := by
  induction B with
  | zero => norm_num [R]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by omega, ?_⟩
    rw [R_succ (n + 1)]
    have h3 : 2 ≤ R (n + 1) := by omega
    calc 2 * R (n + 1) ≤ R (n + 1) * R (n + 1) := Nat.mul_le_mul_right _ h3
      _ = R (n + 1) ^ 2 := by ring
      _ ≤ R (n + 1) ^ (n + 1 + 2) := Nat.pow_le_pow_right (by omega) (by omega)

lemma Rr_pos (B : ℕ) : (0 : ℝ) < R B := by
  have := (R_ge B).1
  exact_mod_cast (show 0 < R B by omega)

lemma Rr_ge (B : ℕ) : (B : ℝ) + 2 ≤ R B := by
  exact_mod_cast (R_ge B).1

lemma two_div_le (B : ℕ) : 2 / (R (B + 1) : ℝ) ≤ 1 / R B := by
  rw [div_le_div_iff₀ (Rr_pos _) (Rr_pos _)]
  have h : (2 : ℝ) * R B ≤ R (B + 1) := by exact_mod_cast (R_ge B).2
  linarith

/-- The grid of mesh `1 / R B`. -/
def G (B : ℕ) : Set ℝ := range (fun m : ℤ => (m : ℝ) / R B)

/-- Points close to the grid `G B` for every block `B` assigned to `k`. -/
def Z (k : ℕ) : Set ℝ :=
  ⋂ B ∈ {B : ℕ | B.unpair.1 = k}, {x : ℝ | infDist x (G B) ≤ 2 / R (B + 1)}

def F (k : ℕ) : Set ℝ := (Ici 0 ∩ {x : ℝ | (k : ℝ) ≤ (x + 1) ^ 2}) ∩ Z k

def AA : Set ℝ := ⋃ k, F k

lemma Z_closed (k : ℕ) : IsClosed (Z k) :=
  isClosed_biInter fun _ _ => isClosed_le (continuous_infDist_pt _) continuous_const

lemma F_closed (k : ℕ) : IsClosed (F k) :=
  (isClosed_Ici.inter (isClosed_le continuous_const (by fun_prop))).inter (Z_closed k)

lemma F_locFin : LocallyFinite F := by
  intro x
  refine ⟨Iio (x + 1), Iio_mem_nhds (by linarith), ?_⟩
  apply (Set.finite_Iio ⌈(x + 2) ^ 2⌉₊).subset
  intro k hk
  obtain ⟨y, hyF, hyx⟩ := hk
  simp only [F, mem_inter_iff, mem_Ici, mem_ofPred_eq] at hyF
  simp only [mem_Iio] at hyx ⊢
  apply Nat.lt_ceil.mpr
  have h1 : 0 < x + 1 - y := by linarith
  have h2 : 0 < x + y + 3 := by linarith
  nlinarith [mul_pos h1 h2, hyF.1.2]

lemma AA_closed : IsClosed AA := F_locFin.isClosed_iUnion F_closed

lemma AA_sub : AA ⊆ Ici 0 := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  exact hk.1.1

/-- The approximating sequence for the start of the progression with gap `d`. -/
noncomputable def S (d : ℝ) : ℕ → ℝ
  | 0 => 1 / d + 1
  | B + 1 => (⌈(S d B + (B.unpair.1 : ℝ) * d) * R B⌉ : ℝ) / R B - (B.unpair.1 : ℝ) * d

lemma S_succ (d : ℝ) (B : ℕ) :
    S d (B + 1) = (⌈(S d B + (B.unpair.1 : ℝ) * d) * R B⌉ : ℝ) / R B - (B.unpair.1 : ℝ) * d :=
  rfl

lemma S_step (d : ℝ) (B : ℕ) : S d B ≤ S d (B + 1) ∧ S d (B + 1) < S d B + 1 / R B := by
  have hR := Rr_pos B
  rw [S_succ]
  set y := (S d B + (B.unpair.1 : ℝ) * d) * R B with hy
  have h1 : y ≤ ⌈y⌉ := Int.le_ceil y
  have h2 : (⌈y⌉ : ℝ) < y + 1 := Int.ceil_lt_add_one y
  have hyR : y / R B = S d B + (B.unpair.1 : ℝ) * d := by
    rw [hy, mul_div_assoc, div_self hR.ne', mul_one]
  have key : (⌈y⌉ : ℝ) / R B = (S d B + (B.unpair.1 : ℝ) * d) + (⌈y⌉ - y) / R B := by
    rw [sub_div, hyR]; ring
  rw [key]
  constructor
  · have : 0 ≤ ((⌈y⌉ : ℝ) - y) / R B := div_nonneg (by linarith) hR.le
    linarith
  · have : ((⌈y⌉ : ℝ) - y) / R B < 1 / R B := div_lt_div_of_pos_right (by linarith) hR
    linarith

lemma S_mono (d : ℝ) : Monotone (S d) := monotone_nat_of_le_succ fun B => (S_step d B).1

lemma S_tail (d : ℝ) (n : ℕ) : ∀ m : ℕ, S d (n + m) ≤ S d n + 2 / R n - 2 / R (n + m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := (S_step d (n + m)).2
    have h2 := two_div_le (n + m)
    have h3 : 2 / (R (n + m) : ℝ) = 2 * (1 / R (n + m)) := by ring
    rw [← add_assoc]
    linarith

lemma S_le (d : ℝ) (n m : ℕ) (h : n ≤ m) : S d m ≤ S d n + 2 / R n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := S_tail d n j
  have h2 : 0 ≤ 2 / (R (n + j) : ℝ) := div_nonneg (by norm_num) (Rr_pos _).le
  linarith

lemma S_bdd (d : ℝ) : BddAbove (range (S d)) :=
  ⟨S d 0 + 2 / R 0, by rintro _ ⟨m, rfl⟩; exact S_le d 0 m (Nat.zero_le m)⟩

/-- The start of the progression with gap `d`. -/
noncomputable def T (d : ℝ) : ℝ := ⨆ m, S d m

lemma S_le_T (d : ℝ) (n : ℕ) : S d n ≤ T d := le_ciSup (S_bdd d) n

lemma T_le (d : ℝ) (n : ℕ) : T d ≤ S d n + 2 / R n := by
  apply ciSup_le
  intro m
  rcases le_total n m with h | h
  · exact S_le d n m h
  · have := S_mono d h
    have h2 : 0 ≤ 2 / (R n : ℝ) := div_nonneg (by norm_num) (Rr_pos _).le
    linarith

lemma ap (d : ℝ) (hd : 0 < d) : ∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, t + k * d ∈ AA := by
  have hT0 : 1 / d + 1 ≤ T d := S_le_T d 0
  have hdinv : 0 < 1 / d := by positivity
  refine ⟨T d, by linarith, fun k => ?_⟩
  have hk0 : 0 ≤ (k : ℝ) * d := by positivity
  refine mem_iUnion.2 ⟨k, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · show 0 ≤ T d + k * d
    linarith
  · show (k : ℝ) ≤ (T d + k * d + 1) ^ 2
    have hprod : 1 / d * ((k : ℝ) * d) = k := by field_simp
    have hle : 1 / d + k * d ≤ T d + k * d + 1 := by linarith
    have hsq : (1 / d + k * d) ^ 2 ≤ (T d + k * d + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    have h4 : 4 * (k : ℝ) ≤ (1 / d + k * d) ^ 2 := by
      nlinarith [sq_nonneg (1 / d - k * d)]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  · show T d + k * d ∈ Z k
    simp only [Z, mem_iInter, mem_ofPred_eq]
    intro B hB
    have hmem : (⌈(S d B + (B.unpair.1 : ℝ) * d) * R B⌉ : ℝ) / R B ∈ G B := ⟨_, rfl⟩
    refine (infDist_le_dist_of_mem hmem).trans ?_
    have e : (⌈(S d B + (B.unpair.1 : ℝ) * d) * R B⌉ : ℝ) / R B = S d (B + 1) + k * d := by
      rw [S_succ, hB]; ring
    rw [e, Real.dist_eq]
    have h1 := S_le_T d (B + 1)
    have h2 := T_le d (B + 1)
    rw [abs_le]
    constructor <;> linarith

/-! Hausdorff dimension zero. -/

/-- Radius of the covering intervals at level `j` for the blocks of `k`. -/
noncomputable def rad (k j : ℕ) : ℝ := 3 / R (Nat.pair k j + 1)

/-- Number of grid points needed on each side. -/
def Kc (N k j : ℕ) : ℕ := (N + 1) * R (Nat.pair k j)

/-- The covering intervals. -/
def cov (N k j : ℕ) (i : Fin (2 * Kc N k j + 1)) : Set ℝ :=
  Icc ((((i : ℕ) : ℝ) - Kc N k j) / R (Nat.pair k j) - rad k j)
    ((((i : ℕ) : ℝ) - Kc N k j) / R (Nat.pair k j) + rad k j)

lemma rad_pos (k j : ℕ) : 0 < rad k j := div_pos (by norm_num) (Rr_pos _)

lemma rad_le_one (k j : ℕ) : rad k j ≤ 1 := by
  have h := Rr_ge (Nat.pair k j + 1)
  have h0 : (0 : ℝ) ≤ (Nat.pair k j : ℝ) := Nat.cast_nonneg _
  push_cast at h
  unfold rad
  rw [div_le_one (Rr_pos _)]
  linarith

lemma cov_ediam (N k j : ℕ) (i : Fin (2 * Kc N k j + 1)) :
    Metric.ediam (cov N k j i) = ENNReal.ofReal (2 * rad k j) := by
  rw [cov, Real.ediam_Icc]
  congr 1
  ring

lemma cover (k N j : ℕ) : Z k ∩ Icc (-(N : ℝ)) N ⊆ ⋃ i, cov N k j i := by
  intro x hx
  obtain ⟨hxZ, hxI⟩ := hx
  simp only [Z, mem_iInter, mem_ofPred_eq] at hxZ
  have hB : (Nat.pair k j).unpair.1 = k := by simp [Nat.unpair_pair]
  have h1 := hxZ (Nat.pair k j) hB
  have hRB := Rr_pos (Nat.pair k j)
  have hlt : infDist x (G (Nat.pair k j)) < rad k j := by
    have : 2 / (R (Nat.pair k j + 1) : ℝ) < rad k j := by
      unfold rad; exact div_lt_div_of_pos_right (by norm_num) (Rr_pos _)
    linarith
  have hne : (G (Nat.pair k j)).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  obtain ⟨y, ⟨m, rfl⟩, hy⟩ := (infDist_lt_iff hne).1 hlt
  rw [Real.dist_eq] at hy
  simp only [mem_Icc] at hxI
  have habs := abs_lt.1 hy
  have hr1 := rad_le_one k j
  have hm1 : (m : ℝ) / R (Nat.pair k j) < N + 1 := by
    linarith [habs.1, habs.2, hxI.1, hxI.2]
  have hm2 : -((N : ℝ) + 1) < (m : ℝ) / R (Nat.pair k j) := by
    linarith [habs.1, habs.2, hxI.1, hxI.2]
  have hm1' : (m : ℝ) < (N + 1) * R (Nat.pair k j) := by rwa [div_lt_iff₀ hRB] at hm1
  have hm2' : -((N : ℝ) + 1) * R (Nat.pair k j) < m := by rwa [lt_div_iff₀ hRB] at hm2
  have hK : ((Kc N k j : ℕ) : ℝ) = ((N : ℝ) + 1) * R (Nat.pair k j) := by
    unfold Kc; push_cast; ring
  have hmK : m < (Kc N k j : ℤ) := by
    have : (m : ℝ) < ((Kc N k j : ℕ) : ℝ) := by rw [hK]; exact hm1'
    exact_mod_cast this
  have hmK' : -(Kc N k j : ℤ) < m := by
    have : -((Kc N k j : ℕ) : ℝ) < (m : ℝ) := by rw [hK]; linarith
    exact_mod_cast this
  refine mem_iUnion.2 ⟨⟨(m + Kc N k j).toNat, by omega⟩, ?_⟩
  have hidx : (((m + Kc N k j).toNat : ℕ) : ℝ) = (m : ℝ) + (Kc N k j : ℕ) := by
    have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ m + Kc N k j by omega)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    exact h'
  simp only [cov, mem_Icc]
  rw [hidx, add_sub_cancel_right]
  constructor <;> linarith [habs.1, habs.2]

lemma rad_tendsto (k : ℕ) :
    Tendsto (fun j => ENNReal.ofReal (2 * rad k j)) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  apply ENNReal.tendsto_ofReal
  have hg : Tendsto (fun j : ℕ => 6 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (6 : ℝ)
    rwa [mul_zero] at this
  apply squeeze_zero (fun j => ?_) (fun j => ?_) hg
  · exact (mul_pos two_pos (rad_pos k j)).le
  · have h := Rr_ge (Nat.pair k j + 1)
    have hj : (j : ℝ) ≤ Nat.pair k j := by exact_mod_cast Nat.right_le_pair k j
    push_cast at h
    have e : 2 * rad k j = 6 / R (Nat.pair k j + 1) := by unfold rad; ring
    rw [e, mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

lemma sum_tendsto (k N : ℕ) (s : ℝ≥0) (hs : 0 < s) :
    Tendsto (fun j => ∑ i, Metric.ediam (cov N k j i) ^ (s : ℝ)) atTop (𝓝 0) := by
  have hsr : (0 : ℝ) < s := hs
  simp only [cov_ediam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : ∀ j, ((2 * Kc N k j + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * rad k j) ^ (s : ℝ)
      = ENNReal.ofReal (((2 * Kc N k j + 1 : ℕ) : ℝ) * (2 * rad k j) ^ (s : ℝ)) := by
    intro j
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_pos two_pos (rad_pos k j)).le hsr.le,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp only [e]
  rw [← ENNReal.ofReal_zero]
  apply ENNReal.tendsto_ofReal
  have hC : (0 : ℝ) ≤ (2 * (N : ℝ) + 3) * (6 : ℝ) ^ (s : ℝ) := by positivity
  have hg : Tendsto (fun j : ℕ => ((2 * (N : ℝ) + 3) * (6 : ℝ) ^ (s : ℝ)) * (1 / ((j : ℝ) + 1)))
      atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      ((2 * (N : ℝ) + 3) * (6 : ℝ) ^ (s : ℝ))
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (mul_pos two_pos (rad_pos k j)).le _)) ?_ hg
  filter_upwards [eventually_ge_atTop ⌈2 / (s : ℝ)⌉₊] with j hj
  have hBj : j ≤ Nat.pair k j := Nat.right_le_pair k j
  have ha := Rr_ge (Nat.pair k j)
  have hB0 : (0 : ℝ) ≤ (Nat.pair k j : ℝ) := Nat.cast_nonneg _
  have ha1 : (1 : ℝ) ≤ R (Nat.pair k j) := by linarith
  have hapos : (0 : ℝ) < R (Nat.pair k j) := by linarith
  have hexp : (2 : ℝ) ≤ ((Nat.pair k j + 2 : ℕ) : ℝ) * s := by
    have h1 : 2 / (s : ℝ) ≤ j := Nat.ceil_le.mp hj
    have h2 : 2 ≤ (j : ℝ) * s := by rwa [div_le_iff₀ hsr] at h1
    have h3 : (j : ℝ) ≤ ((Nat.pair k j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith
  have hR1 : (R (Nat.pair k j + 1) : ℝ) = (R (Nat.pair k j) : ℝ) ^ (Nat.pair k j + 2) := by
    rw [R_succ]; push_cast; ring
  have e2 : 2 * rad k j = 6 / (R (Nat.pair k j) : ℝ) ^ (Nat.pair k j + 2) := by
    unfold rad; rw [hR1]; ring
  rw [e2]
  have hpow : (6 / (R (Nat.pair k j) : ℝ) ^ (Nat.pair k j + 2)) ^ (s : ℝ)
      ≤ 6 ^ (s : ℝ) / (R (Nat.pair k j) : ℝ) ^ 2 := by
    rw [Real.div_rpow (by norm_num) (by positivity)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [← Real.rpow_natCast (R (Nat.pair k j) : ℝ) (Nat.pair k j + 2), ← Real.rpow_mul hapos.le]
    calc (R (Nat.pair k j) : ℝ) ^ 2 = (R (Nat.pair k j) : ℝ) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ha1 hexp
  have hM : ((2 * Kc N k j + 1 : ℕ) : ℝ) ≤ (2 * N + 3) * (R (Nat.pair k j) : ℝ) := by
    unfold Kc; push_cast; nlinarith
  have hj' : (j : ℝ) ≤ Nat.pair k j := by exact_mod_cast hBj
  calc ((2 * Kc N k j + 1 : ℕ) : ℝ) * (6 / (R (Nat.pair k j) : ℝ) ^ (Nat.pair k j + 2)) ^ (s : ℝ)
      ≤ ((2 * N + 3) * (R (Nat.pair k j) : ℝ)) * (6 ^ (s : ℝ) / (R (Nat.pair k j) : ℝ) ^ 2) :=
        mul_le_mul hM hpow (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = ((2 * N + 3) * 6 ^ (s : ℝ)) / (R (Nat.pair k j) : ℝ) := by
        field_simp
    _ ≤ ((2 * N + 3) * 6 ^ (s : ℝ)) * (1 / ((j : ℝ) + 1)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hC (by positivity) (by linarith)

lemma Z_hm (k N : ℕ) (s : ℝ≥0) (hs : 0 < s) :
    MeasureTheory.Measure.hausdorffMeasure (s : ℝ) (Z k ∩ Icc (-(N : ℝ)) N) = 0 := by
  refine le_antisymm ?_ zero_le
  have h := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (s : ℝ)
    (Z k ∩ Icc (-(N : ℝ)) N) (l := atTop) (fun j => ENNReal.ofReal (2 * rad k j))
    (rad_tendsto k) (cov N k) (Eventually.of_forall fun j i => (cov_ediam N k j i).le)
    (Eventually.of_forall fun j => cover k N j)
  rwa [(sum_tendsto k N s hs).liminf_eq] at h

lemma dimH_piece (k N : ℕ) : dimH (Z k ∩ Icc (-(N : ℝ)) N) = 0 := by
  refine le_antisymm ?_ zero_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [zero_add]
  apply dimH_le_of_hausdorffMeasure_ne_top
  rw [Z_hm k N ε hε]
  exact ENNReal.zero_ne_top

lemma AA_dim : dimH AA = 0 := by
  refine le_antisymm ?_ zero_le
  have hsub : AA ⊆ ⋃ k : ℕ, ⋃ N : ℕ, Z k ∩ Icc (-(N : ℝ)) N := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨N, hk.2, ?_, ?_⟩⟩
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]
  calc dimH AA ≤ dimH (⋃ k : ℕ, ⋃ N : ℕ, Z k ∩ Icc (-(N : ℝ)) N) := dimH_mono hsub
    _ = 0 := by simp [dimH_piece]

theorem main' : ∃ A : Set ℝ, IsClosed A ∧ A ⊆ Set.Ici 0 ∧ dimH A = 0 ∧
    ∀ d : ℝ, 0 < d → ∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, t + k * d ∈ A :=
  ⟨AA, AA_closed, AA_sub, AA_dim, ap⟩

end OMA.P_mo_298750

theorem OMA.solution : type_of% @OMA.S_mo_298750.main := by
  exact OMA.P_mo_298750.main'
