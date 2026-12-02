import OMAStatements.S_mo_409188

open OMA.S_mo_409188

namespace MO409188

/-- The fourth root of the Koranyi gauge. -/
noncomputable def N (g : H) : ℝ := Real.sqrt (Real.sqrt (rho g))

/-- The Cygan complex coordinate: its norm squared is the gauge to the fourth power. -/
def cA (g : H) : ℂ := ⟨g.1 ^ 2 + g.2.1 ^ 2, 4 * g.2.2⟩

/-- The cross term in the Cygan coordinate of a product. -/
def cross (g h : H) : ℂ :=
  ⟨2 * (g.1 * h.1 + g.2.1 * h.2.1), 2 * (g.1 * h.2.1 - g.2.1 * h.1)⟩

lemma kdist_eq (p q : H) : Kdist p q = N (hmul (hinv p) q) := rfl

lemma rho_nonneg (g : H) : 0 ≤ rho g := by
  unfold rho; positivity

lemma N_nonneg (g : H) : 0 ≤ N g := Real.sqrt_nonneg _

lemma norm_cA (g : H) : ‖cA g‖ = Real.sqrt (rho g) := by
  rw [Complex.norm_def]
  congr 1
  simp only [cA, rho, Complex.normSq_mk]
  ring

lemma cA_mul (g h : H) : cA (hmul g h) = cA g + cA h + cross g h := by
  apply Complex.ext <;> simp [cA, cross, hmul] <;> ring

lemma norm_cross (g h : H) :
    ‖cross g h‖ = Real.sqrt (4 * ((g.1 ^ 2 + g.2.1 ^ 2) * (h.1 ^ 2 + h.2.1 ^ 2))) := by
  rw [Complex.norm_def]
  congr 1
  simp only [cross, Complex.normSq_mk]
  ring

lemma horiz_le (g : H) : g.1 ^ 2 + g.2.1 ^ 2 ≤ Real.sqrt (rho g) := by
  apply Real.le_sqrt_of_sq_le
  unfold rho
  nlinarith [sq_nonneg g.2.2]

/-- The numerical core of the Cygan argument. -/
lemma key (P Q R c : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h1 : R ≤ P + Q + c)
    (h2 : c ≤ 2 * (Real.sqrt P * Real.sqrt Q)) : Real.sqrt R ≤ Real.sqrt P + Real.sqrt Q := by
  have e : (Real.sqrt P + Real.sqrt Q) ^ 2 = P + Q + 2 * (Real.sqrt P * Real.sqrt Q) := by
    rw [add_sq, Real.sq_sqrt hP, Real.sq_sqrt hQ]; ring
  have h3 : R ≤ (Real.sqrt P + Real.sqrt Q) ^ 2 := by rw [e]; linarith
  calc Real.sqrt R ≤ Real.sqrt ((Real.sqrt P + Real.sqrt Q) ^ 2) := Real.sqrt_le_sqrt h3
    _ = Real.sqrt P + Real.sqrt Q := Real.sqrt_sq (by positivity)

/-- Triangle inequality for the Koranyi gauge (Cygan). -/
lemma N_mul_le (g h : H) : N (hmul g h) ≤ N g + N h := by
  have hP := Real.sqrt_nonneg (rho g)
  have hQ := Real.sqrt_nonneg (rho h)
  unfold N
  apply key (Real.sqrt (rho g)) (Real.sqrt (rho h)) (Real.sqrt (rho (hmul g h)))
    ‖cross g h‖ hP hQ
  · rw [← norm_cA, cA_mul, ← norm_cA, ← norm_cA]
    exact norm_add₃_le
  · rw [norm_cross]
    have e : 2 * (Real.sqrt (Real.sqrt (rho g)) * Real.sqrt (Real.sqrt (rho h)))
        = Real.sqrt ((2 * (Real.sqrt (Real.sqrt (rho g)) * Real.sqrt (Real.sqrt (rho h)))) ^ 2) := by
      rw [Real.sqrt_sq]; positivity
    rw [e]
    apply Real.sqrt_le_sqrt
    have e2 : (2 * (Real.sqrt (Real.sqrt (rho g)) * Real.sqrt (Real.sqrt (rho h)))) ^ 2
        = 4 * (Real.sqrt (rho g) * Real.sqrt (rho h)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hQ]; ring
    rw [e2]
    have a1 := horiz_le g
    have a2 := horiz_le h
    have b2 : 0 ≤ h.1 ^ 2 + h.2.1 ^ 2 := by positivity
    have := mul_le_mul a1 a2 b2 hP
    linarith

lemma inv_mul_split (a b c : H) :
    hmul (hinv a) c = hmul (hmul (hinv a) b) (hmul (hinv b) c) := by
  simp only [hmul, hinv, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma rho_dil (t : ℝ) (g : H) : rho (dil t g) = (t ^ 2) ^ 2 * rho g := by
  simp only [rho, dil]
  ring

lemma N_dil (t : ℝ) (ht : 0 ≤ t) (g : H) : N (dil t g) = t * N g := by
  unfold N
  rw [rho_dil, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq ht]

lemma inv_mul_dil (t : ℝ) (a b : H) :
    hmul (hinv (dil t a)) (dil t b) = dil t (hmul (hinv a) b) := by
  simp only [hmul, hinv, dil, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma kdist_dil (t : ℝ) (ht : 0 < t) (a b : H) :
    Kdist (dil t a) (dil t b) = t * Kdist a b := by
  rw [kdist_eq, kdist_eq, inv_mul_dil, N_dil t ht.le]

lemma dil_zero (t : ℝ) : dil t (0 : H) = 0 := by
  ext <;> simp [dil]

lemma model : ModelChecks where
  assoc := by
    intro a b c
    simp only [hmul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  unit := by
    intro a
    constructor <;> ext <;> simp [hmul]
  inverse := by
    intro a
    constructor <;> ext <;> simp [hmul, hinv] <;> ring
  mul_smooth := by
    unfold hmul
    fun_prop
  inv_smooth := by
    show ContDiff ℝ ⊤ (fun g : H => hinv g)
    simp only [hinv]
    fun_prop
  commutator_central := by
    intro a b c
    simp only [hmul, hinv, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  metric_nonneg := by
    intro a b
    exact Real.sqrt_nonneg _
  metric_zero := by
    intro a b
    rw [kdist_eq]
    unfold N
    rw [Real.sqrt_eq_zero (Real.sqrt_nonneg _), Real.sqrt_eq_zero (rho_nonneg _)]
    constructor
    · intro h
      simp only [rho, hmul, hinv] at h
      have hx0 : 0 ≤ ((-a.1 + b.1) ^ 2 + (-a.2.1 + b.2.1) ^ 2) ^ 2 := by positivity
      have hz0 : 0 ≤ (-a.2.2 + b.2.2 + (-a.1 * b.2.1 - -a.2.1 * b.1) / 2) ^ 2 := by positivity
      have hx : ((-a.1 + b.1) ^ 2 + (-a.2.1 + b.2.1) ^ 2) ^ 2 = 0 := by linarith
      have hz : (-a.2.2 + b.2.2 + (-a.1 * b.2.1 - -a.2.1 * b.1) / 2) ^ 2 = 0 := by linarith
      have hx' : (-a.1 + b.1) ^ 2 + (-a.2.1 + b.2.1) ^ 2 = 0 := pow_eq_zero_iff (by norm_num) |>.1 hx
      have hz' : -a.2.2 + b.2.2 + (-a.1 * b.2.1 - -a.2.1 * b.1) / 2 = 0 :=
        pow_eq_zero_iff (by norm_num) |>.1 hz
      have u1 : (-a.1 + b.1) ^ 2 = 0 := by nlinarith [sq_nonneg (-a.1 + b.1), sq_nonneg (-a.2.1 + b.2.1)]
      have u2 : (-a.2.1 + b.2.1) ^ 2 = 0 := by nlinarith [sq_nonneg (-a.1 + b.1), sq_nonneg (-a.2.1 + b.2.1)]
      have v1 : -a.1 + b.1 = 0 := pow_eq_zero_iff (by norm_num) |>.1 u1
      have v2 : -a.2.1 + b.2.1 = 0 := pow_eq_zero_iff (by norm_num) |>.1 u2
      have w1 : b.1 = a.1 := by linarith
      have w2 : b.2.1 = a.2.1 := by linarith
      rw [w1, w2] at hz'
      have w3 : b.2.2 = a.2.2 := by linear_combination hz'
      ext
      · exact w1.symm
      · exact w2.symm
      · exact w3.symm
    · intro h
      subst h
      simp only [rho, hmul, hinv]
      ring
  metric_symm := by
    intro a b
    rw [kdist_eq, kdist_eq]
    unfold N
    congr 2
    simp only [rho, hmul, hinv]
    ring
  metric_triangle := by
    intro a b c
    rw [kdist_eq, kdist_eq, kdist_eq, inv_mul_split a b c]
    exact N_mul_le _ _
  metric_left := by
    intro a b c
    rw [kdist_eq, kdist_eq]
    congr 1
    simp only [hmul, hinv, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  metric_continuous := by
    simp only [Kdist, rho, hmul, hinv]
    fun_prop
  dil_smooth := by
    unfold dil
    fun_prop
  dil_mul := by
    intro t a b
    simp only [hmul, dil, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  dil_one := by
    intro a
    simp [dil]
  dil_comp := by
    intro s t a
    simp only [dil, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  homothety := by
    intro t ht a b
    exact kdist_dil t ht a b

/-- The base site, the base point and the half-dilate of the base point. -/
def a0 : H := (-2, 0, -2)
noncomputable def g0 : H := (-5 / 2, -7 / 2, -4)

lemma base_far : 1 ≤ Kdist 0 a0 := by
  rw [kdist_eq]
  unfold N
  have e : rho (hmul (hinv 0) a0) = 80 := by
    simp only [rho, hmul, hinv, a0, Prod.fst_zero, Prod.snd_zero]
    norm_num
  rw [e]
  rw [Real.one_le_sqrt, Real.one_le_sqrt]
  norm_num

lemma base_win : Kdist 0 g0 < Kdist a0 g0 := by
  rw [kdist_eq, kdist_eq]
  unfold N
  apply Real.sqrt_lt_sqrt (Real.sqrt_nonneg _)
  apply Real.sqrt_lt_sqrt (rho_nonneg _)
  simp only [rho, hmul, hinv, a0, g0, Prod.fst_zero, Prod.snd_zero]
  norm_num

lemma half_lose : Kdist a0 (dil (1 / 2) g0) < Kdist 0 (dil (1 / 2) g0) := by
  rw [kdist_eq, kdist_eq]
  unfold N
  apply Real.sqrt_lt_sqrt (Real.sqrt_nonneg _)
  apply Real.sqrt_lt_sqrt (rho_nonneg _)
  simp only [rho, hmul, hinv, dil, a0, g0, Prod.fst_zero, Prod.snd_zero]
  norm_num

lemma dil_half_comm (s : ℝ) (g : H) : dil (1 / 2) (dil s g) = dil s (dil (1 / 2) g) := by
  simp only [dil, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

end MO409188

open MO409188 in
theorem OMA.solution : type_of% @OMA.S_mo_409188.main := by
  refine ⟨model, ?_⟩
  intro M hM
  have hs : (0 : ℝ) < M + 1 := by linarith
  refine ⟨dil (M + 1) a0, dil (M + 1) g0, ?_, ?_, ?_⟩
  · rw [← dil_zero (M + 1), kdist_dil _ hs]
    have := base_far
    nlinarith
  · rw [← dil_zero (M + 1), kdist_dil _ hs, kdist_dil _ hs]
    exact mul_lt_mul_of_pos_left base_win hs
  · rw [dil_half_comm, ← dil_zero (M + 1), kdist_dil _ hs, kdist_dil _ hs]
    exact mul_lt_mul_of_pos_left half_lose hs
