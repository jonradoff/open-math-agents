import OMAStatements.S_mo_182758

noncomputable section
namespace OMA.H182758
open Matrix OMA.S_mo_182758

lemma qform_nonneg {n : ℕ} {P : Mat n} (hP : P.PosDef) (u : Vec n) : 0 ≤ qform P u := by
  have := hP.posSemidef.dotProduct_mulVec_nonneg u
  simpa [qform] using this

lemma qform_pos {n : ℕ} {P : Mat n} (hP : P.PosDef) {u : Vec n} (hu : u ≠ 0) :
    0 < qform P u := by
  have := hP.dotProduct_mulVec_pos hu
  simpa [qform] using this

lemma qform_neg {n : ℕ} (P : Mat n) (u : Vec n) : qform P (-u) = qform P u := by
  simp [qform, Matrix.mulVec_neg]

lemma qform_smul {n : ℕ} (P : Mat n) (t : ℝ) (u : Vec n) :
    qform P (t • u) = t ^ 2 * qform P u := by
  simp [qform, Matrix.mulVec_smul, smul_eq_mul]
  ring

/-- Cauchy-Schwarz for a positive definite form and its inverse. -/
lemma cs {n : ℕ} {Q : Mat n} (hQ : Q.PosDef) (u w : Vec n) :
    dotProduct u w ≤ Real.sqrt (qform Q u) * Real.sqrt (qform Q⁻¹ w) := by
  by_cases hu : u = 0
  · subst u
    simp [qform]
  have ha : 0 < qform Q u := qform_pos hQ hu
  let v : Vec n := Q⁻¹ *ᵥ w
  have hv : Q *ᵥ v = w := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit),
      Matrix.one_mulVec]
  have ht : Qᵀ = Q := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.1
  have hvQ : v ᵥ* Q = Q *ᵥ v := by
    simpa only [ht] using (Matrix.vecMul_transpose Q v)
  have hs : dotProduct v (Q *ᵥ u) = dotProduct u w := by
    rw [Matrix.dotProduct_mulVec, hvQ, hv, dotProduct_comm]
  have hc : qform Q v = qform Q⁻¹ w := by
    unfold qform
    rw [hv, dotProduct_comm]
  let a : ℝ := qform Q u
  let b : ℝ := dotProduct u w
  have hp := qform_nonneg hQ (a • v - b • u)
  simp only [qform, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hp
  rw [hs, hv] at hp
  have hvw : dotProduct v w = qform Q⁻¹ w := by
    change dotProduct (Q⁻¹ *ᵥ w) w = dotProduct w (Q⁻¹ *ᵥ w)
    exact dotProduct_comm _ _
  rw [hvw] at hp
  change 0 ≤ a * (a * qform Q⁻¹ w - b * b) -
    b * (a * b - b * a) at hp
  have hp' : 0 ≤ a * (a * qform Q⁻¹ w - b ^ 2) := by
    nlinarith [hp]
  have hb : b ^ 2 ≤ a * qform Q⁻¹ w := by
    have := nonneg_of_mul_nonneg_right hp' ha
    linarith
  have hr := Real.le_sqrt_of_sq_le hb
  rw [Real.sqrt_mul (le_of_lt ha)] at hr
  exact hr

lemma supp_of_mem {n : ℕ} {Q : Mat n} (hQ : Q.PosDef) {c x : Vec n} (hx : x ∈ ell c Q)
    (u : Vec n) : dotProduct u (x - c) ≤ Real.sqrt (qform Q u) := by
  have h1 := cs hQ u (x - c)
  have hx' : qform Q⁻¹ (x - c) ≤ 1 := hx
  have h2 : Real.sqrt (qform Q⁻¹ (x - c)) ≤ 1 :=
    (Real.sqrt_le_sqrt hx').trans (le_of_eq Real.sqrt_one)
  have h3 := Real.sqrt_nonneg (qform Q u)
  calc dotProduct u (x - c) ≤ Real.sqrt (qform Q u) * Real.sqrt (qform Q⁻¹ (x - c)) := h1
    _ ≤ Real.sqrt (qform Q u) * 1 := mul_le_mul_of_nonneg_left h2 h3
    _ = Real.sqrt (qform Q u) := mul_one _

lemma mem_of_supp {n : ℕ} {Q : Mat n} (hQ : Q.PosDef) {c x : Vec n}
    (h : ∀ u, dotProduct u (x - c) ≤ Real.sqrt (qform Q u)) : x ∈ ell c Q := by
  show qform Q⁻¹ (x - c) ≤ 1
  have key1 : dotProduct (Q⁻¹ *ᵥ (x - c)) (x - c) = qform Q⁻¹ (x - c) := by
    unfold qform
    rw [dotProduct_comm]
  have key2 : qform Q (Q⁻¹ *ᵥ (x - c)) = qform Q⁻¹ (x - c) := by
    unfold qform
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit),
      Matrix.one_mulVec, dotProduct_comm]
  have hq0 : 0 ≤ qform Q⁻¹ (x - c) := qform_nonneg hQ.inv (x - c)
  have hle := h (Q⁻¹ *ᵥ (x - c))
  rw [key1, key2] at hle
  by_contra hcon
  push_neg at hcon
  have hs : Real.sqrt (qform Q⁻¹ (x - c)) < qform Q⁻¹ (x - c) := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

lemma supp_point {n : ℕ} {P : Mat n} (hP : P.PosDef) (c u : Vec n) :
    ∃ z ∈ ell c P, dotProduct u (z - c) = Real.sqrt (qform P u) := by
  by_cases hu : u = 0
  · subst hu
    refine ⟨c, ?_, ?_⟩
    · show qform P⁻¹ (c - c) ≤ 1
      simp [qform]
    · simp [qform]
  · have ha := qform_pos hP hu
    have hsa : 0 < Real.sqrt (qform P u) := Real.sqrt_pos.2 ha
    refine ⟨c + (Real.sqrt (qform P u))⁻¹ • (P *ᵥ u), ?_, ?_⟩
    · show qform P⁻¹ (c + (Real.sqrt (qform P u))⁻¹ • (P *ᵥ u) - c) ≤ 1
      rw [add_sub_cancel_left, qform_smul]
      have hPP : qform P⁻¹ (P *ᵥ u) = qform P u := by
        unfold qform
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit),
          Matrix.one_mulVec, dotProduct_comm]
      rw [hPP, inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
    · rw [add_sub_cancel_left, dotProduct_smul, smul_eq_mul]
      have h2 := Real.mul_self_sqrt ha.le
      have h3 : dotProduct u (P *ᵥ u) = qform P u := rfl
      rw [h3, inv_mul_eq_iff_eq_mul₀ hsa.ne']
      exact h2.symm

lemma signedCenter_mem {n : ℕ} {o r : Vec n} (hr : ∀ i, 0 ≤ r i) (s : Fin n → Bool) :
    signedCenter o r s ∈ centerBox o r := by
  show ∀ i, |signedCenter o r s i - o i| ≤ r i
  intro i
  simp only [signedCenter]
  split_ifs <;> simp [abs_of_nonneg (hr i)]

lemma signedShape_box {n : ℕ} {M R : Mat n} (hR : ∀ i j, 0 ≤ R i j) (s : Fin n → Bool)
    (i j : Fin n) : |signedShape M R s i j - M i j| ≤ R i j := by
  simp only [signedShape]
  split_ifs <;> simp [abs_of_nonneg (hR i j)]

lemma center_dot_le {n : ℕ} {o r c : Vec n} (hc : c ∈ centerBox o r) (u : Vec n) :
    dotProduct u (c - o) ≤ boxRadius r u := by
  unfold boxRadius
  simp only [dotProduct, Pi.sub_apply]
  apply Finset.sum_le_sum
  intro i _
  have h1 : |c i - o i| ≤ r i := hc i
  calc u i * (c i - o i) ≤ |u i * (c i - o i)| := le_abs_self _
    _ = |u i| * |c i - o i| := abs_mul _ _
    _ ≤ |u i| * r i := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = r i * |u i| := mul_comm _ _

lemma signedCenter_dot {n : ℕ} {o r : Vec n} (hr : ∀ i, 0 ≤ r i) (u : Vec n) :
    dotProduct u (signedCenter o r (fun i => decide (0 ≤ u i)) - o) = boxRadius r u := by
  unfold boxRadius
  simp only [dotProduct, Pi.sub_apply, signedCenter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 ≤ u i
  · have hd : decide (0 ≤ u i) = true := decide_eq_true h
    rw [if_pos hd, abs_of_nonneg h]
    ring
  · push_neg at h
    have hd : ¬ decide (0 ≤ u i) = true := by simpa using h
    rw [if_neg hd, abs_of_neg h]
    ring

lemma shape_le_signed {n : ℕ} {M R P : Mat n} (hP : ∀ i j, |P i j - M i j| ≤ R i j)
    (u : Vec n) : qform P u ≤ qform (signedShape M R (fun i => decide (0 ≤ u i))) u := by
  unfold qform
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simp only [signedShape]
  have hab := abs_le.1 (hP i j)
  rcases le_or_gt 0 (u i) with hi | hi <;> rcases le_or_gt 0 (u j) with hj | hj
  · have hc : decide (0 ≤ u i) = decide (0 ≤ u j) := by simp [hi, hj]
    rw [if_pos hc]
    nlinarith [mul_nonneg (mul_nonneg hi hj)
      (show 0 ≤ M i j + R i j - P i j by linarith [hab.2])]
  · have hc : ¬ decide (0 ≤ u i) = decide (0 ≤ u j) := by simp [hi, not_le.2 hj]
    rw [if_neg hc]
    nlinarith [mul_nonneg (mul_nonneg hi (neg_nonneg.2 hj.le))
      (show 0 ≤ P i j - (M i j - R i j) by linarith [hab.1])]
  · have hc : ¬ decide (0 ≤ u i) = decide (0 ≤ u j) := by simp [not_le.2 hi, hj]
    rw [if_neg hc]
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 hi.le) hj)
      (show 0 ≤ P i j - (M i j - R i j) by linarith [hab.1])]
  · have hc : decide (0 ≤ u i) = decide (0 ≤ u j) := by simp [not_le.2 hi, not_le.2 hj]
    rw [if_pos hc]
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 hi.le) (neg_nonneg.2 hj.le))
      (show 0 ≤ M i j + R i j - P i j by linarith [hab.2])]

lemma shape_le_env {n : ℕ} {M R P : Mat n} (hR : ∀ i j, 0 ≤ R i j)
    (hsym : ∀ i j, R i j = R j i) (hP : ∀ i j, |P i j - M i j| ≤ R i j) (u : Vec n) :
    qform P u ≤ qform (row_envelope M R) u := by
  have hexpand (A : Mat n) :
      qform A u = ∑ i, ∑ j, u i * A i j * u j := by
    simp only [qform, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hdiff : qform P u - qform M u =
      ∑ i, ∑ j, u i * (P i j - M i j) * u j := by
    simp only [hexpand, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have henv : qform (row_envelope M R) u =
      qform M u + ∑ i, ∑ j, R i j * u i ^ 2 := by
    simp only [row_envelope, qform, Matrix.add_mulVec, dotProduct_add]
    congr 1
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i hi
    rw [Matrix.mulVec_diagonal]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hterm (i j : Fin n) :
      u i * (P i j - M i j) * u j ≤
        (R i j * u i ^ 2 + R i j * u j ^ 2) / 2 := by
    have hab : u i * (P i j - M i j) * u j ≤
        R i j * |u i| * |u j| := by
      calc
        _ ≤ |u i * (P i j - M i j) * u j| := le_abs_self _
        _ = |P i j - M i j| * |u i| * |u j| := by
          simp only [abs_mul]
          ring
        _ ≤ R i j * |u i| * |u j| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hP i j) (abs_nonneg _)) (abs_nonneg _)
    have hs : 2 * |u i| * |u j| ≤ u i ^ 2 + u j ^ 2 := by
      nlinarith [sq_nonneg (|u i| - |u j|), sq_abs (u i), sq_abs (u j)]
    have ht := mul_le_mul_of_nonneg_left hs (hR i j)
    nlinarith
  have hswap : (∑ i, ∑ j, R i j * u j ^ 2) =
      ∑ i, ∑ j, R i j * u i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j i]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm i j))
  simp only [← Finset.sum_div, Finset.sum_add_distrib] at hsum
  rw [hswap] at hsum
  rw [henv]
  rw [← hdiff] at hsum
  linarith

lemma fuzzy_symm {n : ℕ} {o r : Vec n} {M R : Mat n} {x : Vec n}
    (hx : x ∈ fuzzy o r M R) : (2 : ℝ) • o - x ∈ fuzzy o r M R := by
  obtain ⟨c, hc, P, hP, hxP⟩ := hx
  refine ⟨(2 : ℝ) • o - c, ?_, P, hP, ?_⟩
  · show ∀ i, |((2 : ℝ) • o - c) i - o i| ≤ r i
    intro i
    have h1 : |c i - o i| ≤ r i := hc i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show 2 * o i - c i - o i = -(c i - o i) by ring, abs_neg]
    exact h1
  · show qform P⁻¹ ((2 : ℝ) • o - x - ((2 : ℝ) • o - c)) ≤ 1
    have e : (2 : ℝ) • o - x - ((2 : ℝ) • o - c) = -(x - c) := by abel
    rw [e, qform_neg]
    exact hxP

lemma encloses_center {n : ℕ} {o r : Vec n} {M R L : Mat n} {b : Vec n} (hL : L.PosDef)
    (h : encloses o r M R b L) : encloses o r M R o L := by
  intro x hx
  have h1 : x ∈ ell b L := h hx
  have h2 : (2 : ℝ) • o - x ∈ ell b L := h (fuzzy_symm hx)
  apply mem_of_supp hL
  intro u
  have a1 := supp_of_mem hL h1 u
  have a2 := supp_of_mem hL h2 (-u)
  rw [qform_neg] at a2
  have e : dotProduct u (x - o) * 2 =
      dotProduct u (x - b) + dotProduct (-u) ((2 : ℝ) • o - x - b) := by
    simp only [dotProduct, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

lemma encloses_iff_directional {n : ℕ} {o r : Vec n} {M R Q : Mat n} (hr : ∀ i, 0 ≤ r i)
    (hQ : Q.PosDef) : encloses o r M R o Q ↔ directional r M R Q := by
  constructor
  · intro h u P hP
    obtain ⟨z, hz, hzu⟩ :=
      supp_point hP.1 (signedCenter o r (fun i => decide (0 ≤ u i))) u
    have hzF : z ∈ fuzzy o r M R := ⟨_, signedCenter_mem hr _, P, hP, hz⟩
    have h1 := supp_of_mem hQ (h hzF) u
    have h2 := signedCenter_dot (o := o) hr u
    have e : dotProduct u (z - o) =
        dotProduct u (z - signedCenter o r (fun i => decide (0 ≤ u i))) +
          dotProduct u (signedCenter o r (fun i => decide (0 ≤ u i)) - o) := by
      rw [← dotProduct_add, sub_add_sub_cancel]
    linarith
  · intro h x hx
    obtain ⟨c, hc, P, hP, hxP⟩ := hx
    apply mem_of_supp hQ
    intro u
    have h1 := supp_of_mem hP.1 hxP u
    have h2 := center_dot_le hc u
    have h3 := h u P hP
    have e : dotProduct u (x - o) = dotProduct u (x - c) + dotProduct u (c - o) := by
      rw [← dotProduct_add, sub_add_sub_cancel]
    linarith

lemma optimal_center {n : ℕ} {o r : Vec n} {M R : Mat n} (hr : ∀ i, 0 ≤ r i)
    (hne : (shapeBox M R).Nonempty) {c : Vec n} {Q : Mat n} (h : optimal o r M R c Q) :
    c = o := by
  classical
  by_contra hco
  obtain ⟨hQ, henc, hmin⟩ := h
  let d : Vec n := c - o
  have hd : d ≠ 0 := sub_ne_zero.mpr hco
  let δ : ℝ := qform Q⁻¹ d
  have hδ : 0 < δ := qform_pos hQ.inv hd
  have hpar (y : Vec n) :
      qform Q⁻¹ (y + d) + qform Q⁻¹ (y - d) =
        2 * qform Q⁻¹ y + 2 * δ := by
    dsimp [δ, qform]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub]
    ring
  have hbound : ∀ x ∈ fuzzy o r M R, qform Q⁻¹ (x - o) ≤ 1 - δ := by
    intro x hx
    have h₁ : qform Q⁻¹ (x - c) ≤ 1 := henc hx
    have h₂ : qform Q⁻¹ ((2 : ℝ) • o - x - c) ≤ 1 := henc (fuzzy_symm hx)
    have he₁ : x - c = (x - o) - d := by
      ext i
      simp [d]
    have he₂ : (2 : ℝ) • o - x - c = -((x - o) + d) := by
      ext i
      simp [d]
      ring
    rw [he₁] at h₁
    rw [he₂, qform_neg] at h₂
    have hp := hpar (x - o)
    linarith
  have ho : o ∈ centerBox o r := by
    intro i
    simpa using hr i
  obtain ⟨P, hP⟩ := hne
  obtain ⟨z, hz, hdz⟩ := supp_point hP.1 o d
  have hzf : z ∈ fuzzy o r M R := ⟨o, ho, P, hP, hz⟩
  have hdzpos : 0 < dotProduct d (z - o) := by
    rw [hdz]
    exact Real.sqrt_pos.2 (qform_pos hP.1 hd)
  have hzo : z - o ≠ 0 := by
    intro he
    rw [he, dotProduct_zero] at hdzpos
    exact (lt_irrefl 0) hdzpos
  have ht : 0 < 1 - δ := lt_of_lt_of_le (qform_pos hQ.inv hzo) (hbound z hzf)
  have htne : 1 - δ ≠ 0 := ne_of_gt ht
  have hL : ((1 - δ) • Q).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (hQ.1.smul (by simp [IsSelfAdjoint]))
    intro x hx
    have hp := mul_pos ht (hQ.dotProduct_mulVec_pos hx)
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hp
  have hinv : ((1 - δ) • Q)⁻¹ = (1 - δ)⁻¹ • Q⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ne_of_gt hQ.det_pos))]
    simp [smul_smul, htne]
  have hLenc : encloses o r M R o ((1 - δ) • Q) := by
    intro x hx
    change qform ((1 - δ) • Q)⁻¹ (x - o) ≤ 1
    rw [hinv]
    have hs : qform ((1 - δ)⁻¹ • Q⁻¹) (x - o) =
        (1 - δ)⁻¹ * qform Q⁻¹ (x - o) := by
      simp [qform, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hs]
    calc
      (1 - δ)⁻¹ * qform Q⁻¹ (x - o) ≤ (1 - δ)⁻¹ * (1 - δ) :=
        mul_le_mul_of_nonneg_left (hbound x hx) (inv_nonneg.mpr ht.le)
      _ = 1 := inv_mul_cancel₀ htne
  have hn : n ≠ 0 := by
    intro hn
    subst n
    apply hd
    funext i
    exact Fin.elim0 i
  have hp : (1 - δ) ^ n < 1 := pow_lt_one₀ ht.le (by linarith) hn
  have hdet := hmin o ((1 - δ) • Q) hL hLenc
  rw [Matrix.det_smul, Fintype.card_fin] at hdet
  have hstrict : (1 - δ) ^ n * Q.det < Q.det := by
    calc
      (1 - δ) ^ n * Q.det < 1 * Q.det := mul_lt_mul_of_pos_right hp hQ.det_pos
      _ = Q.det := one_mul _
  exact (not_lt_of_ge hdet) hstrict

/-- Inverse shapes of centered enclosing ellipsoids, closed up (positive semidefinite). -/
def Kset {n : ℕ} (o r : Vec n) (M R : Mat n) : Set (Mat n) :=
  {B | (∀ i j, B i j = B j i) ∧ (∀ v, 0 ≤ qform B v) ∧
    ∀ x ∈ fuzzy o r M R, qform B (x - o) ≤ 1}

lemma Kset_closed {n : ℕ} (o r : Vec n) (M R : Mat n) : IsClosed (Kset o r M R) := by
  have hc (v : Vec n) : Continuous (fun B : Mat n => qform B v) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  simp only [Kset, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_id.matrix_elem i j) (continuous_id.matrix_elem j i)
  · exact isClosed_iInter fun v => isClosed_le continuous_const (hc v)
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (hc (x - o)) continuous_const

lemma Kset_bdd {n : ℕ} (o r : Vec n) (M R : Mat n) (hr : ∀ i, 0 ≤ r i)
    (hne : (shapeBox M R).Nonempty) : ∃ C : ℝ, ∀ B ∈ Kset o r M R, ∀ i j, |B i j| ≤ C := by
  classical
  obtain ⟨P, hP⟩ := hne
  let d : Fin n → ℝ := fun i => |P⁻¹ i i| + 1
  have hd (i : Fin n) : 0 < d i := by
    dsimp [d]
    positivity
  have hdiag (i : Fin n) : P⁻¹ i i ≤ (d i) ^ 2 := by
    have ha := le_abs_self (P⁻¹ i i)
    have hb := abs_nonneg (P⁻¹ i i)
    have hc := sq_nonneg |P⁻¹ i i|
    dsimp [d]
    nlinarith
  have hone (A : Mat n) (i : Fin n) :
      qform A (Pi.single i 1) = A i i := by
    simp [qform, Matrix.mulVec, single_dotProduct, dotProduct_single]
  refine ⟨∑ i, (d i) ^ 2, ?_⟩
  intro B hB
  obtain ⟨hsym, hpos, hbound⟩ := hB
  have hb (i : Fin n) : B i i ≤ (d i) ^ 2 := by
    have hcancel : ((d i)⁻¹) ^ 2 * (d i) ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt (hd i)), one_pow]
    have hin : qform P⁻¹ ((d i)⁻¹ • Pi.single i 1) ≤ 1 := by
      rw [qform_smul, hone]
      calc
        ((d i)⁻¹) ^ 2 * P⁻¹ i i ≤ ((d i)⁻¹) ^ 2 * (d i) ^ 2 :=
          mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg _)
        _ = 1 := hcancel
    have hx : o + (d i)⁻¹ • Pi.single i 1 ∈ fuzzy o r M R := by
      refine ⟨o, ?_, P, hP, ?_⟩
      · simpa [centerBox] using hr
      · simpa [ell] using hin
    have ht := hbound (o + (d i)⁻¹ • Pi.single i 1) hx
    simp only [add_sub_cancel_left, qform_smul, hone] at ht
    calc
      B i i = (d i) ^ 2 * (((d i)⁻¹) ^ 2 * B i i) := by
        rw [← mul_assoc, mul_comm ((d i) ^ 2), hcancel, one_mul]
      _ ≤ (d i) ^ 2 * 1 := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ = (d i) ^ 2 := mul_one _
  have hsum (i : Fin n) : B i i ≤ ∑ k, (d k) ^ 2 := by
    exact (hb i).trans (Finset.single_le_sum (fun k _ => sq_nonneg (d k)) (Finset.mem_univ i))
  intro i j
  have hp := hpos (Pi.single i 1 + Pi.single j 1)
  have hm := hpos (Pi.single i 1 - Pi.single j 1)
  simp [qform, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub, Matrix.mulVec,
    single_dotProduct, dotProduct_single] at hp hm
  rw [hsym j i] at hp hm
  exact abs_le.mpr ⟨by linarith [hsum i, hsum j], by linarith [hsum i, hsum j]⟩

lemma exists_optimal {n : ℕ} (o r : Vec n) (M R : Mat n) (hr : ∀ i, 0 ≤ r i)
    (hne : (shapeBox M R).Nonempty) {Q0 : Mat n} (hQ0 : Q0.PosDef)
    (henc : encloses o r M R o Q0) : ∃ Q, optimal o r M R o Q := by
  have hmem : ∀ (L : Mat n), L.PosDef → encloses o r M R o L →
      L⁻¹ ∈ Kset o r M R := by
    intro L hL he
    refine ⟨?_, fun v => qform_nonneg hL.inv v, ?_⟩
    · intro i j
      simpa using hL.inv.isHermitian.apply j i
    · intro x hx
      exact he hx
  have hzero := hmem Q0 hQ0 henc
  obtain ⟨C, hC⟩ := Kset_bdd o r M R hr hne
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin n =>
      Set.pi Set.univ (fun _ : Fin n => Set.Icc (-C) C))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hcompact : IsCompact (Kset o r M R) := by
    apply hbox.of_isClosed_subset (Kset_closed o r M R)
    intro B hB
    intro i hi j hj
    exact abs_le.mp (hC B hB i j)
  obtain ⟨B, hB, hmax⟩ := hcompact.exists_isMaxOn ⟨Q0⁻¹, hzero⟩
    (continuous_id.matrix_det.continuousOn)
  have hdet : 0 < B.det := by
    have hh := hmax hzero
    have hp : 0 < (Q0⁻¹).det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_pos.mpr hQ0.det_pos
    exact lt_of_lt_of_le hp hh
  have hps : B.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext
      intro i j
      simpa using hB.1 j i
    · intro v
      simpa [qform] using hB.2.1 v
  have hpd : B.PosDef := by
    apply hps.isHermitian.posDef_iff_eigenvalues_pos.mpr
    intro i
    have hn : hps.isHermitian.eigenvalues i ≠ 0 := by
      intro hz
      have hd : B.det = 0 := by
        rw [hps.isHermitian.det_eq_prod_eigenvalues]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simpa using hz
      exact (ne_of_gt hdet) hd
    exact lt_of_le_of_ne (hps.eigenvalues_nonneg i) (Ne.symm hn)
  refine ⟨B⁻¹, hpd.inv, ?_, ?_⟩
  · intro x hx
    change qform (B⁻¹)⁻¹ (x - o) ≤ 1
    rw [Matrix.nonsing_inv_nonsing_inv B (isUnit_iff_ne_zero.mpr (ne_of_gt hdet))]
    exact hB.2.2 x hx
  · intro b L hL he
    have hh := hmax (hmem L hL (encloses_center hL he))
    change (L⁻¹).det ≤ B.det at hh
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hh ⊢
    exact (inv_le_comm₀ hL.det_pos hdet).mp hh

lemma env_posDef {n : ℕ} {M R : Mat n} (hR : ∀ i j, 0 ≤ R i j)
    (hsym : ∀ i j, R i j = R j i) (hM : M.IsHermitian) (hne : (shapeBox M R).Nonempty) :
    (row_envelope M R).PosDef := by
  obtain ⟨P0, hP0, hP0b⟩ := hne
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · unfold row_envelope
    exact hM.add (isHermitian_diagonal _)
  · intro x hx
    have h1 := qform_pos hP0 hx
    have h2 := shape_le_env hR hsym hP0b x
    have h3 : star x ⬝ᵥ (row_envelope M R *ᵥ x) = qform (row_envelope M R) x := by
      simp [qform]
    rw [h3]
    linarith

lemma cheap_posDef {n : ℕ} {M R : Mat n} (r : Vec n) (hR : ∀ i j, 0 ≤ R i j)
    (hsym : ∀ i j, R i j = R j i) (hM : M.IsHermitian) (hne : (shapeBox M R).Nonempty)
    {β : ℝ} (hβ : 0 < β) : (cheapShape M R r β).PosDef := by
  have hE := env_posDef hR hsym hM hne
  have hc : 0 ≤ (1 + β⁻¹) * (n : ℝ) := by positivity
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · show (cheapShape M R r β)ᴴ = cheapShape M R r β
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hEt : (row_envelope M R)ᵀ = row_envelope M R := by
      have h0 := hE.1
      unfold Matrix.IsHermitian at h0
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h0
    unfold cheapShape
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hEt,
      Matrix.diagonal_transpose]
  · intro x hx
    have h1 := qform_pos hE hx
    have hform : qform (cheapShape M R r β) x = (1 + β) * qform (row_envelope M R) x +
        ((1 + β⁻¹) * (n : ℝ)) * ∑ i, x i * (r i ^ 2 * x i) := by
      unfold cheapShape qform
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      simp only [dotProduct, Matrix.mulVec_diagonal]
    have h2 : 0 ≤ ∑ i, x i * (r i ^ 2 * x i) :=
      Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (x i * r i)]
    have h3 : star x ⬝ᵥ (cheapShape M R r β *ᵥ x) = qform (cheapShape M R r β) x := by
      simp [qform]
    rw [h3, hform]
    have h4 : 0 < (1 + β) * qform (row_envelope M R) x := mul_pos (by linarith) h1
    nlinarith [mul_nonneg hc h2]

lemma cheap_directional {n : ℕ} {M R : Mat n} (r : Vec n) (hr : ∀ i, 0 ≤ r i)
    (hR : ∀ i j, 0 ≤ R i j) (hsym : ∀ i j, R i j = R j i) {β : ℝ} (hβ : 0 < β) :
    directional r M R (cheapShape M R r β) := by
  intro u P hP
  have hp : 0 ≤ qform P u := qform_nonneg hP.1 u
  have he : qform P u ≤ qform (row_envelope M R) u :=
    shape_le_env hR hsym hP.2 u
  have hs : (Real.sqrt (qform P u)) ^ 2 = qform P u := Real.sq_sqrt hp
  have hb : (boxRadius r u) ^ 2 ≤ (n : ℝ) * ∑ i, r i ^ 2 * u i ^ 2 := by
    simpa [boxRadius, mul_pow, sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n => (1 : ℝ)) (fun i : Fin n => r i * |u i|))
  have hq : qform (cheapShape M R r β) u =
      (1 + β) * qform (row_envelope M R) u +
        ((1 + β⁻¹) * (n : ℝ)) * ∑ i, r i ^ 2 * u i ^ 2 := by
    simp only [cheapShape, qform, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 2
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i hi
    rw [Matrix.mulVec_diagonal]
    ring
  have hw : (boxRadius r u + Real.sqrt (qform P u)) ^ 2 ≤
      (1 + β) * qform P u + (1 + β⁻¹) * (boxRadius r u) ^ 2 := by
    have hid : β⁻¹ * (β * Real.sqrt (qform P u) - boxRadius r u) ^ 2 =
        β * (Real.sqrt (qform P u)) ^ 2 -
          2 * Real.sqrt (qform P u) * boxRadius r u + β⁻¹ * (boxRadius r u) ^ 2 := by
      field_simp
      <;> ring
    have hn := mul_nonneg (inv_nonneg.mpr hβ.le)
      (sq_nonneg (β * Real.sqrt (qform P u) - boxRadius r u))
    rw [hid] at hn
    nlinarith
  apply Real.le_sqrt_of_sq_le
  rw [hq]
  calc
    (boxRadius r u + Real.sqrt (qform P u)) ^ 2 ≤
        (1 + β) * qform P u + (1 + β⁻¹) * (boxRadius r u) ^ 2 := hw
    _ ≤ (1 + β) * qform (row_envelope M R) u +
        (1 + β⁻¹) * ((n : ℝ) * ∑ i, r i ^ 2 * u i ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
        (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

lemma part3 {n : ℕ} {o r : Vec n} {M R : Mat n} (hr : ∀ i, 0 ≤ r i) (hR : ∀ i j, 0 ≤ R i j)
    (hs : ∀ s : Fin n → Bool, (signedShape M R s).PosDef) {c : Vec n} {Q : Mat n}
    (hQ : Q.PosDef) : encloses o r M R c Q ↔
      ∀ s : Fin n → Bool, ell (signedCenter o r s) (signedShape M R s) ⊆ ell c Q := by
  constructor
  · intro h s x hx
    exact h ⟨signedCenter o r s, signedCenter_mem hr s, signedShape M R s,
      ⟨hs s, signedShape_box hR s⟩, hx⟩
  · intro h x hx
    obtain ⟨c', hc', P, hP, hxP⟩ := hx
    apply mem_of_supp hQ
    intro u
    obtain ⟨z, hz, hzu⟩ := supp_point (hs (fun i => decide (0 ≤ u i)))
      (signedCenter o r (fun i => decide (0 ≤ u i))) u
    have hzQ := supp_of_mem hQ (h (fun i => decide (0 ≤ u i)) hz) u
    have h1 := supp_of_mem hP.1 hxP u
    have h2 := center_dot_le hc' u
    have h3 := signedCenter_dot (o := o) hr u
    have h4 := shape_le_signed (M := M) (R := R) hP.2 u
    have h5 : Real.sqrt (qform P u) ≤
        Real.sqrt (qform (signedShape M R (fun i => decide (0 ≤ u i))) u) :=
      Real.sqrt_le_sqrt h4
    have e1 : dotProduct u (x - c) =
        dotProduct u (x - c') + dotProduct u (c' - o) + dotProduct u (o - c) := by
      rw [← dotProduct_add, ← dotProduct_add, sub_add_sub_cancel, sub_add_sub_cancel]
    have e2 : dotProduct u (z - c) =
        dotProduct u (z - signedCenter o r (fun i => decide (0 ≤ u i))) +
          dotProduct u (signedCenter o r (fun i => decide (0 ≤ u i)) - o) +
            dotProduct u (o - c) := by
      rw [← dotProduct_add, ← dotProduct_add, sub_add_sub_cancel, sub_add_sub_cancel]
    linarith

lemma part2 {n : ℕ} {o r : Vec n} {M R : Mat n} (hr : ∀ i, 0 ≤ r i)
    (hne : (shapeBox M R).Nonempty) (c : Vec n) (Q : Mat n) :
    optimal o r M R c Q ↔ c = o ∧ Q.PosDef ∧ directional r M R Q ∧
      ∀ A : Mat n, A.PosDef → directional r M R A → Q.det ≤ A.det := by
  constructor
  · intro h
    have hc := optimal_center hr hne h
    subst hc
    obtain ⟨hQ, henc, hmin⟩ := h
    refine ⟨rfl, hQ, (encloses_iff_directional hr hQ).1 henc, ?_⟩
    intro A hA hdir
    exact hmin c A hA ((encloses_iff_directional hr hA).2 hdir)
  · rintro ⟨rfl, hQ, hdir, hmin⟩
    refine ⟨hQ, (encloses_iff_directional hr hQ).2 hdir, ?_⟩
    intro b L hL hencL
    exact hmin L hL ((encloses_iff_directional hr hL).1 (encloses_center hL hencL))

end OMA.H182758

open OMA.S_mo_182758 OMA.H182758 in
theorem OMA.solution : type_of% @OMA.S_mo_182758.main := by
  intro n o r M R hr hR hM hsym hne
  have hc1 : (cheapShape M R r 1).PosDef := cheap_posDef r hR hsym hM hne one_pos
  have he1 : encloses o r M R o (cheapShape M R r 1) :=
    (encloses_iff_directional hr hc1).2 (cheap_directional r hr hR hsym one_pos)
  refine ⟨exists_optimal o r M R hr hne hc1 he1, fun c Q => part2 hr hne c Q, ?_, ?_⟩
  · intro hs c Q hQ
    exact part3 hr hR hs hQ
  · intro β hβ
    have hcb := cheap_posDef r hR hsym hM hne hβ
    exact ⟨hcb, (encloses_iff_directional hr hcb).2 (cheap_directional r hr hR hsym hβ)⟩
