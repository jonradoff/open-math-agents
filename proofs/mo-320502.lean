import OMAStatements.S_mo_320502

-- Problem: Pisot conjugates (MO 320502)
-- Upstream: formal-conjectures statements/mo-320502.lean:0 (declaration OMA.S_mo_320502.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)

/-!
# The statement is false: a convergent sequence of Pisot numbers in (1, 2) of unbounded degree whose
conjugates do not approach the unit circle

Family `P n = X^n (X^4 - 2X^3 + X - 1) - (X^3 - X^2 + 1)`, `n ≥ 18`, `6 ∣ n`.
* A real root `β_n ∈ (1.866, 1.87)` and a real root `c_n ∈ (-0.76, -0.75)` (intermediate value theorem).
* Landau's inequality (`Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff`): the product of
  `max 1 ‖a‖` over the complex roots is at most `√10`, so every other root has modulus `< 1.7` and
  `β_n` is simple.
* No root has modulus in `[1, 1.7]`: in the Cayley charts `z = ±r (1 + iu) / (1 - iu)`,
  `(1 + u²)⁴ (r¹² ‖A z‖² - ‖B z‖²) = 16 u² (3u² - 1)² + (r - 1) Q1(r, u)` (and a chart-2 analogue), and
  `Q1 > 0` on `[1, 1.7] × [-1, 1]` by an interval-arithmetic certificate checked by the kernel
  (`decide +kernel`, sections 1-4 below). The equality cases are sixth roots of unity, where `P n ≠ 0`.
* So `β_n` is a Pisot number, and `P n (0) = -1` forces `minpoly ℤ β_n = P n`; `c_n` is a conjugate of
  modulus `< 0.76`. Bolzano-Weierstrass gives a convergent subsequence.
-/

namespace OMA.P_mo_320502

open Polynomial Filter Topology

/-! ## Interval certificates (a copy of lean-lib IntervalCert, sections 1-4) -/

/-! ## 1. Polynomial expressions -/

/-- Polynomial expressions in the variables `x 0, x 1, …` with rational constants. -/
inductive PExpr where
  | const : ℚ → PExpr
  | var : ℕ → PExpr
  | add : PExpr → PExpr → PExpr
  | mul : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | pow : PExpr → ℕ → PExpr

namespace PExpr

/-- The value of an expression at the point `x`. -/
noncomputable def eval (x : ℕ → ℝ) : PExpr → ℝ
  | const c => (c : ℝ)
  | var i => x i
  | add a b => eval x a + eval x b
  | mul a b => eval x a * eval x b
  | neg a => -eval x a
  | pow a k => eval x a ^ k

/-- Every variable index is below `n`. -/
def varsLt (n : ℕ) : PExpr → Bool
  | const _ => true
  | var i => decide (i < n)
  | add a b => varsLt n a && varsLt n b
  | mul a b => varsLt n a && varsLt n b
  | neg a => varsLt n a
  | pow a _ => varsLt n a

/-- The derivative of `t ↦ e.eval (fun _ => t)` (every variable set to `t`), for univariate use. -/
def deriv1 : PExpr → PExpr
  | const _ => const 0
  | var _ => const 1
  | add a b => add (deriv1 a) (deriv1 b)
  | mul a b => add (mul (deriv1 a) b) (mul a (deriv1 b))
  | neg a => neg (deriv1 a)
  | pow a k => mul (mul (const k) (pow a (k - 1))) (deriv1 a)

end PExpr

/-! ## 2. Interval arithmetic over `ℚ` -/

/-- Sum of intervals. -/
def iadd (p q : ℚ × ℚ) : ℚ × ℚ := (p.1 + q.1, p.2 + q.2)

/-- Negation of an interval. -/
def ineg (p : ℚ × ℚ) : ℚ × ℚ := (-p.2, -p.1)

/-- Hull of four corner products. -/
def hull4 (p1 p2 p3 p4 : ℚ) : ℚ × ℚ := (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

/-- Product of intervals: the extreme values of `x * y` sit at the corners. -/
def imul (a b : ℚ × ℚ) : ℚ × ℚ := hull4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2)

/-- Power of an interval, exact for every exponent. -/
def ipow (a : ℚ × ℚ) (k : ℕ) : ℚ × ℚ :=
  if k % 2 = 1 then (a.1 ^ k, a.2 ^ k)
  else if 0 ≤ a.1 then (a.1 ^ k, a.2 ^ k)
  else if a.2 ≤ 0 then (a.2 ^ k, a.1 ^ k)
  else (0, max (a.1 ^ k) (a.2 ^ k))

/-- Interval enclosure of an expression on the box `b` (one interval per variable). -/
def ieval (b : List (ℚ × ℚ)) : PExpr → ℚ × ℚ
  | .const c => (c, c)
  | .var i => b.getD i (0, 0)
  | .add e f => iadd (ieval b e) (ieval b f)
  | .mul e f => imul (ieval b e) (ieval b f)
  | .neg e => ineg (ieval b e)
  | .pow e k => ipow (ieval b e) k

/-! ## 3. Boxes and the subdivision checker -/

/-- Replace entry `i` of a box. -/
def setAt : List (ℚ × ℚ) → ℕ → ℚ × ℚ → List (ℚ × ℚ)
  | [], _, _ => []
  | _ :: t, 0, v => v :: t
  | h :: t, n + 1, v => h :: setAt t n v

/-- Lower half of the box `b` in coordinate `i`. -/
def lowerHalf (b : List (ℚ × ℚ)) (i : ℕ) : List (ℚ × ℚ) :=
  setAt b i ((b.getD i (0, 0)).1, ((b.getD i (0, 0)).1 + (b.getD i (0, 0)).2) / 2)

/-- Upper half of the box `b` in coordinate `i`. -/
def upperHalf (b : List (ℚ × ℚ)) (i : ℕ) : List (ℚ × ℚ) :=
  setAt b i (((b.getD i (0, 0)).1 + (b.getD i (0, 0)).2) / 2, (b.getD i (0, 0)).2)

/-- A leaf box is fine if `e > 0` on it, or some side condition `g ≥ 0` fails on all of it. -/
def leafOK (e : PExpr) (gs : List PExpr) (b : List (ℚ × ℚ)) : Bool :=
  decide (0 < (ieval b e).1) || gs.any (fun g => decide ((ieval b g).2 < 0))

/-- The stack machine. Tokens in preorder: `0` = check the box on top of the stack as a leaf,
`i + 1` = bisect it in coordinate `i` (lower half first). Structural recursion on the tokens. -/
def run (e : PExpr) (gs : List PExpr) : List ℕ → List (List (ℚ × ℚ)) → Bool
  | [], stk => stk.isEmpty
  | _ :: _, [] => false
  | 0 :: ts, b :: stk => leafOK e gs b && run e gs ts stk
  | (i + 1) :: ts, b :: stk => run e gs ts (lowerHalf b i :: upperHalf b i :: stk)

/-- The checker: `e > 0` on the box `b`, wherever every `g ∈ gs` is `≥ 0`. -/
def check (e : PExpr) (gs : List PExpr) (b : List (ℚ × ℚ)) (ts : List ℕ) : Bool :=
  e.varsLt b.length && gs.all (fun g => g.varsLt b.length) && run e gs ts [b]

/-! ## 4. Soundness of the box checker -/

/-- The point `x` lies in the box `b`. -/
def InBox (b : List (ℚ × ℚ)) (x : ℕ → ℝ) : Prop :=
  ∀ i, i < b.length → ((b.getD i (0, 0)).1 : ℝ) ≤ x i ∧ x i ≤ (b.getD i (0, 0)).2

/-- What the checker certifies for one box. -/
def Good (e : PExpr) (gs : List PExpr) (b : List (ℚ × ℚ)) : Prop :=
  ∀ x, InBox b x → (∀ g ∈ gs, 0 ≤ g.eval x) → 0 < e.eval x

theorem iadd_sound {p q : ℚ × ℚ} {x y : ℝ} (hx : (p.1 : ℝ) ≤ x ∧ x ≤ p.2)
    (hy : (q.1 : ℝ) ≤ y ∧ y ≤ q.2) : ((iadd p q).1 : ℝ) ≤ x + y ∧ x + y ≤ (iadd p q).2 := by
  simp only [iadd, Rat.cast_add]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem ineg_sound {p : ℚ × ℚ} {x : ℝ} (hx : (p.1 : ℝ) ≤ x ∧ x ≤ p.2) :
    ((ineg p).1 : ℝ) ≤ -x ∧ -x ≤ (ineg p).2 := by
  simp only [ineg, Rat.cast_neg]
  constructor <;> linarith [hx.1, hx.2]

theorem mul_mem_right {a1 a2 x y : ℝ} (h1 : a1 ≤ x) (h2 : x ≤ a2) :
    min (a1 * y) (a2 * y) ≤ x * y ∧ x * y ≤ max (a1 * y) (a2 * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hy),
      (mul_le_mul_of_nonneg_right h2 hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 hy),
      (mul_le_mul_of_nonpos_right h1 hy).trans (le_max_left _ _)⟩

theorem mul_mem_left {a1 a2 x c : ℝ} (h1 : a1 ≤ x) (h2 : x ≤ a2) :
    min (c * a1) (c * a2) ≤ c * x ∧ c * x ≤ max (c * a1) (c * a2) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc),
      (mul_le_mul_of_nonneg_left h2 hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hc),
      (mul_le_mul_of_nonpos_left h1 hc).trans (le_max_left _ _)⟩

theorem imul_sound {a b : ℚ × ℚ} {x y : ℝ} (hx : (a.1 : ℝ) ≤ x ∧ x ≤ a.2)
    (hy : (b.1 : ℝ) ≤ y ∧ y ≤ b.2) : ((imul a b).1 : ℝ) ≤ x * y ∧ x * y ≤ (imul a b).2 := by
  simp only [imul, hull4, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  have R := mul_mem_right (y := y) hx.1 hx.2
  have L1 := mul_mem_left (c := (a.1 : ℝ)) hy.1 hy.2
  have L2 := mul_mem_left (c := (a.2 : ℝ)) hy.1 hy.2
  exact ⟨(min_le_min L1.1 L2.1).trans R.1, R.2.trans (max_le_max L1.2 L2.2)⟩

theorem ipow_sound {a : ℚ × ℚ} {x : ℝ} (hx : (a.1 : ℝ) ≤ x ∧ x ≤ a.2) (k : ℕ) :
    ((ipow a k).1 : ℝ) ≤ x ^ k ∧ x ^ k ≤ (ipow a k).2 := by
  obtain ⟨h1, h2⟩ := hx
  unfold ipow
  split_ifs with hodd h0 hneg
  · have ho : Odd k := Nat.odd_iff.mpr hodd
    simp only [Rat.cast_pow]
    exact ⟨ho.pow_le_pow.2 h1, ho.pow_le_pow.2 h2⟩
  · have h0' : (0 : ℝ) ≤ a.1 := by exact_mod_cast h0
    simp only [Rat.cast_pow]
    exact ⟨pow_le_pow_left₀ h0' h1 k, pow_le_pow_left₀ (h0'.trans h1) h2 k⟩
  · have he : Even k := Nat.even_iff.mpr (by omega)
    have hn' : (a.2 : ℝ) ≤ 0 := by exact_mod_cast hneg
    simp only [Rat.cast_pow]
    rw [← he.neg_pow x, ← he.neg_pow (a.2 : ℝ), ← he.neg_pow (a.1 : ℝ)]
    exact ⟨pow_le_pow_left₀ (by linarith) (by linarith) k,
      pow_le_pow_left₀ (by linarith) (by linarith) k⟩
  · have he : Even k := Nat.even_iff.mpr (by omega)
    have hl : (a.1 : ℝ) < 0 := by exact_mod_cast (not_le.mp h0)
    simp only [Rat.cast_pow, Rat.cast_max, Rat.cast_zero]
    refine ⟨he.pow_nonneg x, ?_⟩
    rcases le_total 0 x with hx0 | hx0
    · exact (pow_le_pow_left₀ hx0 h2 k).trans (le_max_right _ _)
    · rw [← he.neg_pow x, ← he.neg_pow (a.1 : ℝ)]
      exact (pow_le_pow_left₀ (by linarith) (by linarith) k).trans (le_max_left _ _)

/-- The enclosure is sound at every point of the box. -/
theorem ieval_sound {b : List (ℚ × ℚ)} {x : ℕ → ℝ} (hx : InBox b x) :
    ∀ e : PExpr, e.varsLt b.length = true →
      ((ieval b e).1 : ℝ) ≤ e.eval x ∧ e.eval x ≤ (ieval b e).2
  | .const c, _ => by simp [ieval, PExpr.eval]
  | .var i, h => by
    simp only [PExpr.varsLt, decide_eq_true_eq] at h
    simpa [ieval, PExpr.eval] using hx i h
  | .add e f, h => by
    simp only [PExpr.varsLt, Bool.and_eq_true] at h
    simpa only [ieval, PExpr.eval] using iadd_sound (ieval_sound hx e h.1) (ieval_sound hx f h.2)
  | .mul e f, h => by
    simp only [PExpr.varsLt, Bool.and_eq_true] at h
    simpa only [ieval, PExpr.eval] using imul_sound (ieval_sound hx e h.1) (ieval_sound hx f h.2)
  | .neg e, h => by
    simp only [PExpr.varsLt] at h
    simpa only [ieval, PExpr.eval] using ineg_sound (ieval_sound hx e h)
  | .pow e k, h => by
    simp only [PExpr.varsLt] at h
    simpa only [ieval, PExpr.eval] using ipow_sound (ieval_sound hx e h) k

theorem length_setAt : ∀ (l : List (ℚ × ℚ)) (i : ℕ) (v : ℚ × ℚ), (setAt l i v).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: t, n + 1, v => by simp [setAt, length_setAt t n v]

theorem getD_setAt_self : ∀ (l : List (ℚ × ℚ)) (i : ℕ) (v : ℚ × ℚ), i < l.length →
    (setAt l i v).getD i (0, 0) = v
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: t, n + 1, v, h => by
    simp only [setAt, List.getD_cons_succ]
    exact getD_setAt_self t n v (by simpa using h)

theorem getD_setAt_ne : ∀ (l : List (ℚ × ℚ)) (i j : ℕ) (v : ℚ × ℚ), j ≠ i →
    (setAt l i v).getD j (0, 0) = l.getD j (0, 0)
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: t, n + 1, m + 1, v, h => by
    simp only [setAt, List.getD_cons_succ]
    exact getD_setAt_ne t n m v (fun e => h (by rw [e]))

theorem setAt_of_le : ∀ (l : List (ℚ × ℚ)) (i : ℕ) (v : ℚ × ℚ), l.length ≤ i → setAt l i v = l
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (by simp)
  | _ :: t, n + 1, v, hl => by
    simp only [setAt]
    rw [setAt_of_le t n v (by simpa using hl)]

theorem inBox_setAt {b : List (ℚ × ℚ)} {x : ℕ → ℝ} {i : ℕ} {v : ℚ × ℚ} (hx : InBox b x)
    (hi : i < b.length) (h1 : (v.1 : ℝ) ≤ x i) (h2 : x i ≤ v.2) : InBox (setAt b i v) x := by
  intro j hj
  rw [length_setAt] at hj
  by_cases hji : j = i
  · subst hji
    rw [getD_setAt_self b j v hi]
    exact ⟨h1, h2⟩
  · rw [getD_setAt_ne b i j v hji]
    exact hx j hj

/-- The two halves cover the box. -/
theorem inBox_halves {b : List (ℚ × ℚ)} {x : ℕ → ℝ} (i : ℕ) (hx : InBox b x) :
    InBox (lowerHalf b i) x ∨ InBox (upperHalf b i) x := by
  by_cases hi : i < b.length
  · have hpi := hx i hi
    rcases le_total (x i) ((((b.getD i (0, 0)).1 + (b.getD i (0, 0)).2) / 2 : ℚ) : ℝ) with hm | hm
    · exact Or.inl (inBox_setAt hx hi hpi.1 hm)
    · exact Or.inr (inBox_setAt hx hi hm hpi.2)
  · left
    unfold lowerHalf
    rw [setAt_of_le b i _ (not_lt.mp hi)]
    exact hx

theorem leafOK_sound {e : PExpr} {gs : List PExpr} {b : List (ℚ × ℚ)}
    (he : e.varsLt b.length = true) (hg : ∀ g ∈ gs, g.varsLt b.length = true)
    (h : leafOK e gs b = true) : Good e gs b := by
  intro x hx hgx
  simp only [leafOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with h | ⟨g, hgm, hg2⟩
  · have h1 := (ieval_sound hx e he).1
    have h' : (0 : ℝ) < (ieval b e).1 := by exact_mod_cast h
    linarith
  · have h1 := (ieval_sound hx g (hg g hgm)).2
    have h' : ((ieval b g).2 : ℝ) < 0 := by exact_mod_cast hg2
    have h3 := hgx g hgm
    linarith

theorem run_sound (e : PExpr) (gs : List PExpr) (n : ℕ) (he : e.varsLt n = true)
    (hg : ∀ g ∈ gs, g.varsLt n = true) :
    ∀ (ts : List ℕ) (stk : List (List (ℚ × ℚ))), (∀ b ∈ stk, b.length = n) →
      run e gs ts stk = true → ∀ b ∈ stk, Good e gs b
  | [], stk, _, h => by
    simp only [run, List.isEmpty_iff] at h
    subst h
    intro b hb
    simp at hb
  | _ :: _, [], _, _ => by
    intro b hb
    simp at hb
  | 0 :: ts, b :: stk, hl, h => by
    simp only [run, Bool.and_eq_true] at h
    have hb : b.length = n := hl b (by simp)
    have hrest := run_sound e gs n he hg ts stk (fun b' hb' => hl b' (by simp [hb'])) h.2
    intro b' hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact leafOK_sound (by rw [hb]; exact he) (fun g hgm => by rw [hb]; exact hg g hgm) h.1
    · exact hrest b' hb'
  | (i + 1) :: ts, b :: stk, hl, h => by
    simp only [run] at h
    have hb : b.length = n := hl b (by simp)
    have hall := run_sound e gs n he hg ts (lowerHalf b i :: upperHalf b i :: stk) (by
      intro b' hb'
      simp only [List.mem_cons] at hb'
      rcases hb' with rfl | rfl | hb'
      · simp [lowerHalf, length_setAt, hb]
      · simp [upperHalf, length_setAt, hb]
      · exact hl b' (by simp [hb'])) h
    intro b' hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · intro x hx hgx
      rcases inBox_halves i hx with hx' | hx'
      · exact hall _ (by simp) x hx' hgx
      · exact hall _ (by simp) x hx' hgx
    · exact hall b' (by simp [hb'])

/-- **Soundness**: if the checker accepts, `e > 0` on the box wherever all side conditions hold. -/
theorem check_sound {e : PExpr} {gs : List PExpr} {b : List (ℚ × ℚ)} {ts : List ℕ}
    (h : check e gs b ts = true) : Good e gs b := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨he, hg⟩, hr⟩ := h
  exact run_sound e gs b.length he hg ts [b] (by simp) hr b (by simp)

theorem inBox_one {lo hi : ℚ} {t : ℝ} (h1 : (lo : ℝ) ≤ t) (h2 : t ≤ hi) :
    InBox [(lo, hi)] (fun _ => t) := by
  intro i hi'
  have : i = 0 := by simpa using hi'
  subst this
  exact ⟨h1, h2⟩

theorem inBox_two {lo1 hi1 lo2 hi2 : ℚ} {x y : ℝ} (h1 : (lo1 : ℝ) ≤ x) (h2 : x ≤ hi1)
    (h3 : (lo2 : ℝ) ≤ y) (h4 : y ≤ hi2) :
    InBox [(lo1, hi1), (lo2, hi2)] (fun i => [x, y].getD i 0) := by
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact ⟨h1, h2⟩
  · exact ⟨h3, h4⟩

theorem inBox_three {lo1 hi1 lo2 hi2 lo3 hi3 : ℚ} {x y z : ℝ} (h1 : (lo1 : ℝ) ≤ x) (h2 : x ≤ hi1)
    (h3 : (lo2 : ℝ) ≤ y) (h4 : y ≤ hi2) (h5 : (lo3 : ℝ) ≤ z) (h6 : z ≤ hi3) :
    InBox [(lo1, hi1), (lo2, hi2), (lo3, hi3)] (fun i => [x, y, z].getD i 0) := by
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact ⟨h1, h2⟩
  · exact ⟨h3, h4⟩
  · exact ⟨h5, h6⟩

/-! ## The counterexample -/


/-- Copy of the statement's definition (`OMA.S_mo_320502.IsPisot`). -/
def IsPisot (β : ℝ) : Prop :=
  1 < β ∧ IsIntegral ℤ β ∧
    ∀ z ∈ (minpoly ℤ β).aroots ℂ, z ≠ (β : ℂ) → ‖z‖ < 1

/-- Copy of the statement's claim (`type_of% @OMA.S_mo_320502.main`). -/
def Claim : Prop := ∀ β : ℕ → ℝ, (∀ n, IsPisot (β n)) → (∀ n, β n ∈ Set.Ioo 1 2) →
    (∃ L : ℝ, Tendsto β atTop (𝓝 L)) →
    Tendsto (fun n => (minpoly ℤ (β n)).natDegree) atTop atTop →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ z ∈ (minpoly ℤ (β n)).aroots ℂ, z ≠ (β n : ℂ) → 1 - ε < ‖z‖

/-! ## The family -/

/-- `P n = X^n (X^4 - 2X^3 + X - 1) - (X^3 - X^2 + 1)` over `ℤ`. -/
noncomputable def P (n : ℕ) : ℤ[X] := X ^ n * (X ^ 4 - 2 * X ^ 3 + X - 1) - (X ^ 3 - X ^ 2 + 1)

/-- The same polynomial over `ℂ`. -/
noncomputable def Pc (n : ℕ) : ℂ[X] := X ^ n * (X ^ 4 - 2 * X ^ 3 + X - 1) - (X ^ 3 - X ^ 2 + 1)

lemma map_P (n : ℕ) : (P n).map (Int.castRingHom ℂ) = Pc n := by
  simp [P, Pc]

lemma aeval_P_real (n : ℕ) (x : ℝ) :
    aeval x (P n) = x ^ n * (x ^ 4 - 2 * x ^ 3 + x - 1) - (x ^ 3 - x ^ 2 + 1) := by
  simp only [P, map_sub, map_mul, map_add, map_pow, aeval_X, map_one, map_ofNat]

lemma eval_Pc (n : ℕ) (z : ℂ) :
    (Pc n).eval z = z ^ n * (z ^ 4 - 2 * z ^ 3 + z - 1) - (z ^ 3 - z ^ 2 + 1) := by
  simp [Pc]

-- [W1 helper] the quartic factor `X^4 - 2X^3 + X - 1` is monic of degree 4.
lemma w1_quartic_monic : (X ^ 4 - 2 * X ^ 3 + X - 1 : ℤ[X]).Monic := by
  monicity!

-- [W1 helper]
lemma w1_quartic_natDegree : (X ^ 4 - 2 * X ^ 3 + X - 1 : ℤ[X]).natDegree = 4 := by
  compute_degree!

-- [W1 helper]
lemma w1_cubic_natDegree_le : (X ^ 3 - X ^ 2 + 1 : ℤ[X]).natDegree ≤ 3 := by
  compute_degree

-- [W1 helper]
lemma w1_lead_natDegree (n : ℕ) :
    (X ^ n * (X ^ 4 - 2 * X ^ 3 + X - 1) : ℤ[X]).natDegree = n + 4 := by
  rw [(monic_X_pow n).natDegree_mul w1_quartic_monic, natDegree_X_pow, w1_quartic_natDegree]

lemma P_monic (n : ℕ) (hn : 4 ≤ n) : (P n).Monic := by
  unfold P
  apply Monic.sub_of_left ((monic_X_pow n).mul w1_quartic_monic)
  rw [degree_eq_natDegree ((monic_X_pow n).mul w1_quartic_monic).ne_zero, w1_lead_natDegree]
  calc degree (X ^ 3 - X ^ 2 + 1 : ℤ[X]) ≤ 3 := by compute_degree
    _ < ((n + 4 : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : 3 < n + 4)

lemma P_natDegree (n : ℕ) (hn : 4 ≤ n) : (P n).natDegree = n + 4 := by
  unfold P
  rw [natDegree_sub_eq_left_of_natDegree_lt, w1_lead_natDegree]
  rw [w1_lead_natDegree]
  exact lt_of_le_of_lt w1_cubic_natDegree_le (by omega)

lemma P_coeff_zero (n : ℕ) (hn : 1 ≤ n) : (P n).coeff 0 = -1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [P, zero_pow (by omega : n ≠ 0)]

-- [W1 helper]
lemma w1_Pc_monic (n : ℕ) (hn : 4 ≤ n) : (Pc n).Monic := by
  rw [← map_P]; exact (P_monic n hn).map _

lemma Pc_ne_zero (n : ℕ) (hn : 4 ≤ n) : Pc n ≠ 0 := by
  exact (w1_Pc_monic n hn).ne_zero

-- [W1 helper] coefficients of `Pc n`.
lemma w1_coeff_Pc (n k : ℕ) : (Pc n).coeff k =
    (if n ≤ k then (X ^ 4 - 2 * X ^ 3 + X - 1 : ℂ[X]).coeff (k - n) else 0) -
      (X ^ 3 - X ^ 2 + 1 : ℂ[X]).coeff k := by
  rw [Pc, coeff_sub, coeff_X_pow_mul']

-- [W1 helper] the sum of the squared coefficient norms of `Pc n` is `10`.
lemma w1_sum_sq (n : ℕ) (hn : 4 ≤ n) : ∑ i ∈ (Pc n).support, ‖(Pc n).coeff i‖ ^ 2 = 10 := by
  have hdeg : (Pc n).natDegree < n + 5 := by
    rw [← map_P, (P_monic n hn).natDegree_map, P_natDegree n hn]; omega
  have h1 := sum_over_range' (Pc n) (f := fun _ a => ‖a‖ ^ 2) (by simp) (n + 5) hdeg
  rw [Polynomial.sum_def] at h1
  rw [h1]
  have hmid : ∑ k ∈ Finset.Ico 4 n, ‖(Pc n).coeff k‖ ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [w1_coeff_Pc, if_neg (by omega)]
    have h3 : x ≠ 3 := by omega
    have h2 : x ≠ 2 := by omega
    have h0 : x ≠ 0 := by omega
    simp [coeff_X_pow, coeff_one, h3, h2, h0]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ hn, hmid]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp [Finset.sum_range_succ, w1_coeff_Pc, coeff_X_pow, coeff_X, coeff_one]
  norm_num

-- (degrees `3 … 0`), disjoint for `n ≥ 4`, so the sum of squares is `7 + 3 = 10`.
lemma landau (n : ℕ) (hn : 4 ≤ n) : ((Pc n).roots.map (fun a => max 1 ‖a‖)).prod ≤ √10 := by
  have h1 := mahlerMeasure_eq_leadingCoeff_mul_prod_roots (Pc n)
  have h2 := mahlerMeasure_le_sqrt_sum_sq_norm_coeff (Pc n)
  rw [(w1_Pc_monic n hn).leadingCoeff, norm_one, one_mul] at h1
  rw [w1_sum_sq n hn] at h2
  rw [← h1]
  exact h2

/-! ## Root location from the box certificate -/

/-- The Cayley chart: `zc ρ u = ρ (1 + i u) / (1 - i u)`, of modulus `|ρ|`. -/
noncomputable def zc (ρ u : ℝ) : ℂ := ⟨ρ * (1 - u ^ 2) / (1 + u ^ 2), ρ * (2 * u) / (1 + u ^ 2)⟩

/-- `(1 + u²)⁴ ‖A z‖²` at `z = zc ρ u`. -/
noncomputable def QA (ρ u : ℝ) : ℝ :=
  ρ^8*u^8 + 4*ρ^8*u^6 + 6*ρ^8*u^4 + 4*ρ^8*u^2 + ρ^8 + 4*ρ^7*u^8 + 8*ρ^7*u^6 - 8*ρ^7*u^2 - 4*ρ^7 + 4*ρ^6*u^8 + 16*ρ^6*u^6 + 24*ρ^6*u^4 + 16*ρ^6*u^2 + 4*ρ^6 - 2*ρ^5*u^8 + 28*ρ^5*u^6 - 28*ρ^5*u^2 + 2*ρ^5 - 6*ρ^4*u^8 + 72*ρ^4*u^6 - 100*ρ^4*u^4 + 72*ρ^4*u^2 - 6*ρ^4 - 4*ρ^3*u^8 + 56*ρ^3*u^6 - 56*ρ^3*u^2 + 4*ρ^3 + ρ^2*u^8 + 4*ρ^2*u^6 + 6*ρ^2*u^4 + 4*ρ^2*u^2 + ρ^2 + 2*ρ*u^8 + 4*ρ*u^6 - 4*ρ*u^2 - 2*ρ + u^8 + 4*u^6 + 6*u^4 + 4*u^2 + 1

/-- `(1 + u²)³ ‖B z‖²` at `z = zc ρ u`. -/
noncomputable def QB (ρ u : ℝ) : ℝ :=
  ρ^6*u^6 + 3*ρ^6*u^4 + 3*ρ^6*u^2 + ρ^6 + 2*ρ^5*u^6 + 2*ρ^5*u^4 - 2*ρ^5*u^2 - 2*ρ^5 + ρ^4*u^6 + 3*ρ^4*u^4 + 3*ρ^4*u^2 + ρ^4 - 2*ρ^3*u^6 + 30*ρ^3*u^4 - 30*ρ^3*u^2 + 2*ρ^3 - 2*ρ^2*u^6 + 10*ρ^2*u^4 + 10*ρ^2*u^2 - 2*ρ^2 + u^6 + 3*u^4 + 3*u^2 + 1

/-- Chart 1 quotient. -/
noncomputable def Q1a (r u : ℝ) : ℝ :=
  r^19*u^8 + 4*r^19*u^6 + 6*r^19*u^4 + 4*r^19*u^2 + r^19 + 5*r^18*u^8 + 12*r^18*u^6 + 6*r^18*u^4 - 4*r^18*u^2 - 3*r^18 + 9*r^17*u^8 + 28*r^17*u^6 + 30*r^17*u^4 + 12*r^17*u^2 + r^17 + 7*r^16*u^8 + 56*r^16*u^6 + 30*r^16*u^4 - 16*r^16*u^2 + 3*r^16 + r^15*u^8 + 128*r^15*u^6 - 70*r^15*u^4 + 56*r^15*u^2 - 3*r^15 - 3*r^14*u^8 + 184*r^14*u^6 - 70*r^14*u^4 + r^14 - 2*r^13*u^8 + 188*r^13*u^6 - 64*r^13*u^4 + 4*r^13*u^2 + 2*r^13 + 192*r^12*u^6 - 64*r^12*u^4 + r^11*u^8 + 196*r^11*u^6 - 58*r^11*u^4 + 4*r^11*u^2 + r^11 + r^10*u^8 + 196*r^10*u^6 - 58*r^10*u^4 + 4*r^10*u^2 + r^10 + r^9*u^8 + 196*r^9*u^6 - 58*r^9*u^4 + 4*r^9*u^2 + r^9 + r^8*u^8 + 196*r^8*u^6 - 58*r^8*u^4 + 4*r^8*u^2 + r^8 + r^7*u^8 + 196*r^7*u^6 - 58*r^7*u^4 + 4*r^7*u^2 + r^7 + r^6*u^8 + 196*r^6*u^6 - 58*r^6*u^4 + 4*r^6*u^2 + r^6 + 192*r^5*u^6 - 64*r^5*u^4 - 2*r^4*u^8 + 188*r^4*u^6 - 64*r^4*u^4 + 4*r^4*u^2 + 2*r^4 - 3*r^3*u^8 + 184*r^3*u^6 - 70*r^3*u^4 + r^3 - r^2*u^8 + 156*r^2*u^6 - 70*r^2*u^4 + 28*r^2*u^2 - r^2 + r*u^8 + 148*r*u^6 - 90*r*u^4 + 20*r*u^2 + r + u^8 + 148*u^6 - 90*u^4 + 20*u^2 + 1

/-- Chart 2 quotient. -/
noncomputable def Q1b (r u : ℝ) : ℝ :=
  r^19*u^8 + 4*r^19*u^6 + 6*r^19*u^4 + 4*r^19*u^2 + r^19 - 3*r^18*u^8 - 4*r^18*u^6 + 6*r^18*u^4 + 12*r^18*u^2 + 5*r^18 + r^17*u^8 + 12*r^17*u^6 + 30*r^17*u^4 + 28*r^17*u^2 + 9*r^17 + 3*r^16*u^8 - 16*r^16*u^6 + 30*r^16*u^4 + 56*r^16*u^2 + 7*r^16 - 3*r^15*u^8 + 56*r^15*u^6 - 70*r^15*u^4 + 128*r^15*u^2 + r^15 + r^14*u^8 - 70*r^14*u^4 + 184*r^14*u^2 - 3*r^14 + 2*r^13*u^8 + 4*r^13*u^6 - 64*r^13*u^4 + 188*r^13*u^2 - 2*r^13 - 64*r^12*u^4 + 192*r^12*u^2 + r^11*u^8 + 4*r^11*u^6 - 58*r^11*u^4 + 196*r^11*u^2 + r^11 + r^10*u^8 + 4*r^10*u^6 - 58*r^10*u^4 + 196*r^10*u^2 + r^10 + r^9*u^8 + 4*r^9*u^6 - 58*r^9*u^4 + 196*r^9*u^2 + r^9 + r^8*u^8 + 4*r^8*u^6 - 58*r^8*u^4 + 196*r^8*u^2 + r^8 + r^7*u^8 + 4*r^7*u^6 - 58*r^7*u^4 + 196*r^7*u^2 + r^7 + r^6*u^8 + 4*r^6*u^6 - 58*r^6*u^4 + 196*r^6*u^2 + r^6 - 64*r^5*u^4 + 192*r^5*u^2 + 2*r^4*u^8 + 4*r^4*u^6 - 64*r^4*u^4 + 188*r^4*u^2 - 2*r^4 + r^3*u^8 - 70*r^3*u^4 + 184*r^3*u^2 - 3*r^3 - r^2*u^8 + 28*r^2*u^6 - 70*r^2*u^4 + 156*r^2*u^2 - r^2 + r*u^8 + 20*r*u^6 - 90*r*u^4 + 148*r*u^2 + r + u^8 + 20*u^6 - 90*u^4 + 148*u^2 + 1

/-- `(1 + u²)⁴ (ρ¹² ‖A z‖² - ‖B z‖²)` at `z = zc ρ u`. -/
noncomputable def Qf (ρ u : ℝ) : ℝ := ρ ^ 12 * QA ρ u - (1 + u ^ 2) * QB ρ u

lemma Qf_chart1 (r u : ℝ) : Qf r u = 16 * u ^ 2 * (3 * u ^ 2 - 1) ^ 2 + (r - 1) * Q1a r u := by
  unfold Qf QA QB Q1a; ring

lemma Qf_chart2 (r u : ℝ) : Qf (-r) u = 16 * u ^ 2 * (u ^ 2 - 3) ^ 2 + (r - 1) * Q1b r u := by
  unfold Qf QA QB Q1b; ring

/-- `Q1a` in Horner form in `t = r - 1` and `v = u ^ 2`. -/
def E1 : PExpr :=
  .add (.add (.const 12) (.mul (.pow (.var 1) 2) (.add (.const 152) (.mul (.pow (.var 1) 2) (.add (.const (-992)) (.mul (.pow (.var 1) 2) (.add (.const 2984) (.mul (.pow (.var 1) 2) (.const 20))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 86) (.mul (.pow (.var 1) 2) (.add (.const 1140) (.mul (.pow (.var 1) 2) (.add (.const (-6392)) (.mul (.pow (.var 1) 2) (.add (.const 23628) (.mul (.pow (.var 1) 2) (.const 354))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 354) (.mul (.pow (.var 1) 2) (.add (.const 6828) (.mul (.pow (.var 1) 2) (.add (.const (-26216)) (.mul (.pow (.var 1) 2) (.add (.const 113524) (.mul (.pow (.var 1) 2) (.const 2854))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 941) (.mul (.pow (.var 1) 2) (.add (.const 28372) (.mul (.pow (.var 1) 2) (.add (.const (-70610)) (.mul (.pow (.var 1) 2) (.add (.const 382228) (.mul (.pow (.var 1) 2) (.const 14349))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 1660) (.mul (.pow (.var 1) 2) (.add (.const 85152) (.mul (.pow (.var 1) 2) (.add (.const (-121416)) (.mul (.pow (.var 1) 2) (.add (.const 964352) (.mul (.pow (.var 1) 2) (.const 51052))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 1706) (.mul (.pow (.var 1) 2) (.add (.const 193616) (.mul (.pow (.var 1) 2) (.add (.const (-99148)) (.mul (.pow (.var 1) 2) (.add (.const 1895072) (.mul (.pow (.var 1) 2) (.const 136082))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 52) (.mul (.pow (.var 1) 2) (.add (.const 344968) (.mul (.pow (.var 1) 2) (.add (.const 110240) (.mul (.pow (.var 1) 2) (.add (.const 2974712) (.mul (.pow (.var 1) 2) (.const 280748))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const (-3262)) (.mul (.pow (.var 1) 2) (.add (.const 493796) (.mul (.pow (.var 1) 2) (.add (.const 540000) (.mul (.pow (.var 1) 2) (.add (.const 3795484) (.mul (.pow (.var 1) 2) (.const 457822))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const (-6280)) (.mul (.pow (.var 1) 2) (.add (.const 579484) (.mul (.pow (.var 1) 2) (.add (.const 1043972) (.mul (.pow (.var 1) 2) (.add (.const 3985172) (.mul (.pow (.var 1) 2) (.const 598324))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const (-6369)) (.mul (.pow (.var 1) 2) (.add (.const 567116) (.mul (.pow (.var 1) 2) (.add (.const 1364330) (.mul (.pow (.var 1) 2) (.add (.const 3472876) (.mul (.pow (.var 1) 2) (.const 631983))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const (-2848)) (.mul (.pow (.var 1) 2) (.add (.const 469088) (.mul (.pow (.var 1) 2) (.add (.const 1336992) (.mul (.pow (.var 1) 2) (.add (.const 2524960) (.mul (.pow (.var 1) 2) (.const 541696))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 2016) (.mul (.pow (.var 1) 2) (.add (.const 330412) (.mul (.pow (.var 1) 2) (.add (.const 1019908) (.mul (.pow (.var 1) 2) (.add (.const 1534212) (.mul (.pow (.var 1) 2) (.const 376780))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 5096) (.mul (.pow (.var 1) 2) (.add (.const 197964) (.mul (.pow (.var 1) 2) (.add (.const 614836) (.mul (.pow (.var 1) 2) (.add (.const 777124) (.mul (.pow (.var 1) 2) (.const 211796))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 5189) (.mul (.pow (.var 1) 2) (.add (.const 99740) (.mul (.pow (.var 1) 2) (.add (.const 294006) (.mul (.pow (.var 1) 2) (.add (.const 325548) (.mul (.pow (.var 1) 2) (.const 95373))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 3444) (.mul (.pow (.var 1) 2) (.add (.const 41352) (.mul (.pow (.var 1) 2) (.add (.const 111008) (.mul (.pow (.var 1) 2) (.add (.const 111096) (.mul (.pow (.var 1) 2) (.const 33900))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 1609) (.mul (.pow (.var 1) 2) (.add (.const 13672) (.mul (.pow (.var 1) 2) (.add (.const 32642) (.mul (.pow (.var 1) 2) (.add (.const 30128) (.mul (.pow (.var 1) 2) (.const 9293))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 530) (.mul (.pow (.var 1) 2) (.add (.const 3452) (.mul (.pow (.var 1) 2) (.add (.const 7272) (.mul (.pow (.var 1) 2) (.add (.const 6244) (.mul (.pow (.var 1) 2) (.const 1894))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 118) (.mul (.pow (.var 1) 2) (.add (.const 624) (.mul (.pow (.var 1) 2) (.add (.const 1164) (.mul (.pow (.var 1) 2) (.add (.const 928) (.mul (.pow (.var 1) 2) (.const 270))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 16) (.mul (.pow (.var 1) 2) (.add (.const 72) (.mul (.pow (.var 1) 2) (.add (.const 120) (.mul (.pow (.var 1) 2) (.add (.const 88) (.mul (.pow (.var 1) 2) (.const 24))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.const 1) (.mul (.pow (.var 1) 2) (.add (.const 4) (.mul (.pow (.var 1) 2) (.add (.const 6) (.mul (.pow (.var 1) 2) (.add (.const 4) (.mul (.pow (.var 1) 2) (.const 1))))))))))))))))))))))))))))))))))))))))))))))

/-- Bisection tokens for `E1` on `[1, 17/10] × [-1, 1]`. -/
def T1 : List ℕ := [2, 2, 1, 2, 0, 0, 0, 1, 2, 1, 2, 0, 0, 0, 0, 0, 2, 1, 2, 0, 1, 2, 0, 0, 0, 0, 1, 2, 0, 0, 0]

theorem cert1_ok : check E1 [] [(1, 17 / 10), (-1, 1)] T1 = true := by decide +kernel

theorem E1_eval (r u : ℝ) : (E1).eval (fun i => [r, u].getD i 0) = Q1a r u := by
  simp only [E1, PExpr.eval, List.getD_cons_zero, List.getD_cons_succ]
  push_cast
  unfold Q1a
  ring

/-- `Q1b` in Horner form in `t = r - 1` and `v = u ^ 2`. -/
def E2 : PExpr :=
  .add (.add (.const 20) (.mul (.pow (.var 1) 2) (.add (.const 2984) (.mul (.pow (.var 1) 2) (.add (.const (-992)) (.mul (.pow (.var 1) 2) (.add (.const 152) (.mul (.pow (.var 1) 2) (.const 12))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 354) (.mul (.pow (.var 1) 2) (.add (.const 23628) (.mul (.pow (.var 1) 2) (.add (.const (-6392)) (.mul (.pow (.var 1) 2) (.add (.const 1140) (.mul (.pow (.var 1) 2) (.const 86))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 2854) (.mul (.pow (.var 1) 2) (.add (.const 113524) (.mul (.pow (.var 1) 2) (.add (.const (-26216)) (.mul (.pow (.var 1) 2) (.add (.const 6828) (.mul (.pow (.var 1) 2) (.const 354))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 14349) (.mul (.pow (.var 1) 2) (.add (.const 382228) (.mul (.pow (.var 1) 2) (.add (.const (-70610)) (.mul (.pow (.var 1) 2) (.add (.const 28372) (.mul (.pow (.var 1) 2) (.const 941))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 51052) (.mul (.pow (.var 1) 2) (.add (.const 964352) (.mul (.pow (.var 1) 2) (.add (.const (-121416)) (.mul (.pow (.var 1) 2) (.add (.const 85152) (.mul (.pow (.var 1) 2) (.const 1660))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 136082) (.mul (.pow (.var 1) 2) (.add (.const 1895072) (.mul (.pow (.var 1) 2) (.add (.const (-99148)) (.mul (.pow (.var 1) 2) (.add (.const 193616) (.mul (.pow (.var 1) 2) (.const 1706))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 280748) (.mul (.pow (.var 1) 2) (.add (.const 2974712) (.mul (.pow (.var 1) 2) (.add (.const 110240) (.mul (.pow (.var 1) 2) (.add (.const 344968) (.mul (.pow (.var 1) 2) (.const 52))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 457822) (.mul (.pow (.var 1) 2) (.add (.const 3795484) (.mul (.pow (.var 1) 2) (.add (.const 540000) (.mul (.pow (.var 1) 2) (.add (.const 493796) (.mul (.pow (.var 1) 2) (.const (-3262)))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 598324) (.mul (.pow (.var 1) 2) (.add (.const 3985172) (.mul (.pow (.var 1) 2) (.add (.const 1043972) (.mul (.pow (.var 1) 2) (.add (.const 579484) (.mul (.pow (.var 1) 2) (.const (-6280)))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 631983) (.mul (.pow (.var 1) 2) (.add (.const 3472876) (.mul (.pow (.var 1) 2) (.add (.const 1364330) (.mul (.pow (.var 1) 2) (.add (.const 567116) (.mul (.pow (.var 1) 2) (.const (-6369)))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 541696) (.mul (.pow (.var 1) 2) (.add (.const 2524960) (.mul (.pow (.var 1) 2) (.add (.const 1336992) (.mul (.pow (.var 1) 2) (.add (.const 469088) (.mul (.pow (.var 1) 2) (.const (-2848)))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 376780) (.mul (.pow (.var 1) 2) (.add (.const 1534212) (.mul (.pow (.var 1) 2) (.add (.const 1019908) (.mul (.pow (.var 1) 2) (.add (.const 330412) (.mul (.pow (.var 1) 2) (.const 2016))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 211796) (.mul (.pow (.var 1) 2) (.add (.const 777124) (.mul (.pow (.var 1) 2) (.add (.const 614836) (.mul (.pow (.var 1) 2) (.add (.const 197964) (.mul (.pow (.var 1) 2) (.const 5096))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 95373) (.mul (.pow (.var 1) 2) (.add (.const 325548) (.mul (.pow (.var 1) 2) (.add (.const 294006) (.mul (.pow (.var 1) 2) (.add (.const 99740) (.mul (.pow (.var 1) 2) (.const 5189))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 33900) (.mul (.pow (.var 1) 2) (.add (.const 111096) (.mul (.pow (.var 1) 2) (.add (.const 111008) (.mul (.pow (.var 1) 2) (.add (.const 41352) (.mul (.pow (.var 1) 2) (.const 3444))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 9293) (.mul (.pow (.var 1) 2) (.add (.const 30128) (.mul (.pow (.var 1) 2) (.add (.const 32642) (.mul (.pow (.var 1) 2) (.add (.const 13672) (.mul (.pow (.var 1) 2) (.const 1609))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 1894) (.mul (.pow (.var 1) 2) (.add (.const 6244) (.mul (.pow (.var 1) 2) (.add (.const 7272) (.mul (.pow (.var 1) 2) (.add (.const 3452) (.mul (.pow (.var 1) 2) (.const 530))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 270) (.mul (.pow (.var 1) 2) (.add (.const 928) (.mul (.pow (.var 1) 2) (.add (.const 1164) (.mul (.pow (.var 1) 2) (.add (.const 624) (.mul (.pow (.var 1) 2) (.const 118))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.add (.const 24) (.mul (.pow (.var 1) 2) (.add (.const 88) (.mul (.pow (.var 1) 2) (.add (.const 120) (.mul (.pow (.var 1) 2) (.add (.const 72) (.mul (.pow (.var 1) 2) (.const 16))))))))) (.mul (.add (.var 0) (.const (-1))) (.add (.const 1) (.mul (.pow (.var 1) 2) (.add (.const 4) (.mul (.pow (.var 1) 2) (.add (.const 6) (.mul (.pow (.var 1) 2) (.add (.const 4) (.mul (.pow (.var 1) 2) (.const 1))))))))))))))))))))))))))))))))))))))))))))))

/-- Bisection tokens for `E2` on `[1, 17/10] × [-1, 1]`. -/
def T2 : List ℕ := [0]

theorem cert2_ok : check E2 [] [(1, 17 / 10), (-1, 1)] T2 = true := by decide +kernel

theorem E2_eval (r u : ℝ) : (E2).eval (fun i => [r, u].getD i 0) = Q1b r u := by
  simp only [E2, PExpr.eval, List.getD_cons_zero, List.getD_cons_succ]
  push_cast
  unfold Q1b
  ring

lemma cert_pos (r u : ℝ) (h1 : 1 ≤ r) (h2 : r ≤ 17 / 10) (h3 : -1 ≤ u) (h4 : u ≤ 1) :
    0 < Q1a r u ∧ 0 < Q1b r u := by
  have hb : InBox [(1, 17 / 10), (-1, 1)] (fun i => [r, u].getD i 0) :=
    inBox_two (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith)
  constructor
  · have h := check_sound cert1_ok _ hb (by simp)
    rwa [E1_eval] at h
  · have h := check_sound cert2_ok _ hb (by simp)
    rwa [E2_eval] at h


lemma zc_mul_conj (ρ u : ℝ) :
    zc ρ u * (1 - Complex.I * (u : ℂ)) = (ρ : ℂ) * (1 + Complex.I * (u : ℂ)) := by
  have hd : (1 + u ^ 2) ≠ 0 := by positivity
  apply Complex.ext
  · simp [zc]
    field_simp
    ring
  · simp [zc]
    field_simp
    ring

lemma norm_one_sub_I_mul_sq (u : ℝ) : ‖1 - Complex.I * (u : ℂ)‖ ^ 2 = 1 + u ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma alphaA_id (R U : ℂ) :
    (R * (1 + Complex.I * U)) ^ 4 - 2 * (R * (1 + Complex.I * U)) ^ 3 * (1 - Complex.I * U) +
        R * (1 + Complex.I * U) * (1 - Complex.I * U) ^ 3 - (1 - Complex.I * U) ^ 4 =
      (R^4*U^4 - 6*R^4*U^2 + R^4 + 2*R^3*U^4 - 2*R^3 - R*U^4 + R - U^4 + 6*U^2 - 1) +
      (-4*R^4*U^3 + 4*R^4*U - 4*R^3*U^3 - 4*R^3*U - 2*R*U^3 - 2*R*U - 4*U^3 + 4*U) * Complex.I := by
  linear_combination (Complex.I^2*R^4*U^4 + 2*Complex.I^2*R^3*U^4 - Complex.I^2*R*U^4 - Complex.I^2*U^4 +
    4*Complex.I*R^4*U^3 + 4*Complex.I*R^3*U^3 + 2*Complex.I*R*U^3 + 4*Complex.I*U^3 - R^4*U^4 +
    6*R^4*U^2 - 2*R^3*U^4 + R*U^4 + U^4 - 6*U^2) * Complex.I_sq

lemma alphaB_id (R U : ℂ) :
    (R * (1 + Complex.I * U)) ^ 3 - (R * (1 + Complex.I * U)) ^ 2 * (1 - Complex.I * U) +
        (1 - Complex.I * U) ^ 3 =
      (-3*R^3*U^2 + R^3 - R^2*U^2 - R^2 - 3*U^2 + 1) +
      (-R^3*U^3 + 3*R^3*U - R^2*U^3 - R^2*U + U^3 - 3*U) * Complex.I := by
  linear_combination (Complex.I*R^3*U^3 + Complex.I*R^2*U^3 - Complex.I*U^3 + 3*R^3*U^2 + R^2*U^2 +
    3*U^2) * Complex.I_sq

lemma chartA (ρ u : ℝ) :
    (1 + u ^ 2) ^ 4 * ‖zc ρ u ^ 4 - 2 * zc ρ u ^ 3 + zc ρ u - 1‖ ^ 2 = QA ρ u := by
  have h1 := zc_mul_conj ρ u
  have h2 : (zc ρ u ^ 4 - 2 * zc ρ u ^ 3 + zc ρ u - 1) * (1 - Complex.I * (u : ℂ)) ^ 4 =
      ((ρ^4*u^4 - 6*ρ^4*u^2 + ρ^4 + 2*ρ^3*u^4 - 2*ρ^3 - ρ*u^4 + ρ - u^4 + 6*u^2 - 1 : ℝ) : ℂ) +
      ((-4*ρ^4*u^3 + 4*ρ^4*u - 4*ρ^3*u^3 - 4*ρ^3*u - 2*ρ*u^3 - 2*ρ*u - 4*u^3 + 4*u : ℝ) : ℂ) *
        Complex.I := by
    have e : (zc ρ u ^ 4 - 2 * zc ρ u ^ 3 + zc ρ u - 1) * (1 - Complex.I * (u : ℂ)) ^ 4 =
        (zc ρ u * (1 - Complex.I * (u : ℂ))) ^ 4 -
          2 * (zc ρ u * (1 - Complex.I * (u : ℂ))) ^ 3 * (1 - Complex.I * (u : ℂ)) +
          (zc ρ u * (1 - Complex.I * (u : ℂ))) * (1 - Complex.I * (u : ℂ)) ^ 3 -
          (1 - Complex.I * (u : ℂ)) ^ 4 := by ring
    rw [e, h1, alphaA_id]
    push_cast
    ring
  have h3 : ‖zc ρ u ^ 4 - 2 * zc ρ u ^ 3 + zc ρ u - 1‖ ^ 2 * (‖1 - Complex.I * (u : ℂ)‖ ^ 2) ^ 4 =
      (ρ^4*u^4 - 6*ρ^4*u^2 + ρ^4 + 2*ρ^3*u^4 - 2*ρ^3 - ρ*u^4 + ρ - u^4 + 6*u^2 - 1) ^ 2 +
      (-4*ρ^4*u^3 + 4*ρ^4*u - 4*ρ^3*u^3 - 4*ρ^3*u - 2*ρ*u^3 - 2*ρ*u - 4*u^3 + 4*u) ^ 2 := by
    rw [← Complex.normSq_add_mul_I, ← Complex.sq_norm, ← h2, norm_mul, norm_pow]
    ring
  rw [norm_one_sub_I_mul_sq] at h3
  unfold QA
  linear_combination h3

lemma chartB (ρ u : ℝ) :
    (1 + u ^ 2) ^ 3 * ‖zc ρ u ^ 3 - zc ρ u ^ 2 + 1‖ ^ 2 = QB ρ u := by
  have h1 := zc_mul_conj ρ u
  have h2 : (zc ρ u ^ 3 - zc ρ u ^ 2 + 1) * (1 - Complex.I * (u : ℂ)) ^ 3 =
      ((-3*ρ^3*u^2 + ρ^3 - ρ^2*u^2 - ρ^2 - 3*u^2 + 1 : ℝ) : ℂ) +
      ((-ρ^3*u^3 + 3*ρ^3*u - ρ^2*u^3 - ρ^2*u + u^3 - 3*u : ℝ) : ℂ) * Complex.I := by
    have e : (zc ρ u ^ 3 - zc ρ u ^ 2 + 1) * (1 - Complex.I * (u : ℂ)) ^ 3 =
        (zc ρ u * (1 - Complex.I * (u : ℂ))) ^ 3 -
          (zc ρ u * (1 - Complex.I * (u : ℂ))) ^ 2 * (1 - Complex.I * (u : ℂ)) +
          (1 - Complex.I * (u : ℂ)) ^ 3 := by ring
    rw [e, h1, alphaB_id]
    push_cast
    ring
  have h3 : ‖zc ρ u ^ 3 - zc ρ u ^ 2 + 1‖ ^ 2 * (‖1 - Complex.I * (u : ℂ)‖ ^ 2) ^ 3 =
      (-3*ρ^3*u^2 + ρ^3 - ρ^2*u^2 - ρ^2 - 3*u^2 + 1) ^ 2 +
      (-ρ^3*u^3 + 3*ρ^3*u - ρ^2*u^3 - ρ^2*u + u^3 - 3*u) ^ 2 := by
    rw [← Complex.normSq_add_mul_I, ← Complex.sq_norm, ← h2, norm_mul, norm_pow]
    ring
  rw [norm_one_sub_I_mul_sq] at h3
  unfold QB
  linear_combination h3

lemma zc_neg (ρ u : ℝ) : zc (-ρ) u = - zc ρ u := by
  apply Complex.ext <;> simp [zc] <;> ring

lemma chart_cover_pos (z : ℂ) (hz : z ≠ 0) (hre : 0 ≤ z.re) :
    ∃ u : ℝ, -1 ≤ u ∧ u ≤ 1 ∧ z = zc ‖z‖ u := by
  have hm0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hpos : 0 < ‖z‖ + z.re := by linarith
  refine ⟨z.im / (‖z‖ + z.re), ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hpos]
    nlinarith [mul_nonneg hre hm0.le, sq_nonneg z.re]
  · rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg hre hm0.le, sq_nonneg z.re]
  · have hne : ‖z‖ + z.re ≠ 0 := hpos.ne'
    apply Complex.ext
    · simp only [zc]
      field_simp
      linear_combination (-(‖z‖ + z.re)) * hsq
    · simp only [zc]
      field_simp
      linear_combination (-z.im) * hsq

lemma chart_cover (z : ℂ) (hz : z ≠ 0) :
    ∃ ρ u : ℝ, |ρ| = ‖z‖ ∧ -1 ≤ u ∧ u ≤ 1 ∧ z = zc ρ u := by
  rcases le_or_gt 0 z.re with hre | hre
  · obtain ⟨u, hu1, hu2, hzu⟩ := chart_cover_pos z hz hre
    exact ⟨‖z‖, u, abs_of_nonneg (norm_nonneg z), hu1, hu2, hzu⟩
  · have hz' : -z ≠ 0 := neg_ne_zero.mpr hz
    have hre' : 0 ≤ (-z).re := by simp; linarith
    obtain ⟨u, hu1, hu2, hzu⟩ := chart_cover_pos (-z) hz' hre'
    refine ⟨-‖z‖, u, by simp, hu1, hu2, ?_⟩
    rw [zc_neg, ← norm_neg z, ← hzu, neg_neg]

lemma Qf_nonpos (n : ℕ) (hn : 6 ≤ n) (z : ℂ) (h1 : 1 ≤ ‖z‖) (ρ u : ℝ) (hρ : |ρ| = ‖z‖)
    (hz : z = zc ρ u) (h : z ^ n * (z ^ 4 - 2 * z ^ 3 + z - 1) = z ^ 3 - z ^ 2 + 1) :
    Qf ρ u ≤ 0 := by
  have hA := chartA ρ u
  have hB := chartB ρ u
  rw [← hz] at hA hB
  have hnorm : ‖z‖ ^ n * ‖z ^ 4 - 2 * z ^ 3 + z - 1‖ = ‖z ^ 3 - z ^ 2 + 1‖ := by
    rw [← norm_pow, ← norm_mul, h]
  have hpow : ‖z‖ ^ 12 ≤ ‖z‖ ^ (2 * n) := pow_le_pow_right₀ h1 (by omega)
  have hρ12 : ρ ^ 12 = ‖z‖ ^ 12 := by
    rw [← hρ, Even.pow_abs ⟨6, rfl⟩]
  have hineq : ‖z‖ ^ 12 * ‖z ^ 4 - 2 * z ^ 3 + z - 1‖ ^ 2 ≤ ‖z ^ 3 - z ^ 2 + 1‖ ^ 2 := by
    rw [← hnorm, mul_pow, ← pow_mul, mul_comm n 2]
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have hd : 0 ≤ (1 + u ^ 2) ^ 4 := by positivity
  have := mul_le_mul_of_nonneg_left hineq hd
  unfold Qf
  rw [← hA, ← hB, hρ12]
  linarith

-- `Qf ≥ 0` with equality only at `z ∈ {1, -1, e^{±iπ/3}}`, where `z ^ 6 = 1`, so `P n z = A z - B z ≠ 0`.
lemma no_root_annulus (n : ℕ) (hn : 6 ≤ n) (h6 : 6 ∣ n) (z : ℂ) (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 17 / 10) :
    z ^ n * (z ^ 4 - 2 * z ^ 3 + z - 1) - (z ^ 3 - z ^ 2 + 1) ≠ 0 := by
  intro h
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at h1
  have h' : z ^ n * (z ^ 4 - 2 * z ^ 3 + z - 1) = z ^ 3 - z ^ 2 + 1 := sub_eq_zero.mp h
  have hev : Even n := (even_iff_two_dvd).mpr (dvd_trans ⟨3, rfl⟩ h6)
  have hc6 : z ^ 2 - z + 1 = 0 → False := by
    intro hq
    have hz3 : z ^ 3 = -1 := by linear_combination (z + 1) * hq
    have hzn : z ^ n = 1 := by
      obtain ⟨k, rfl⟩ := h6
      rw [pow_mul, show z ^ 6 = (z ^ 3) ^ 2 by ring, hz3]
      norm_num
    rw [hzn, one_mul] at h'
    apply hz0
    linear_combination h' - (z ^ 2 - 2 * z - 2) * hq
  have hc1 : z = 1 → False := by
    rintro rfl
    norm_num at h'
  have hcm1 : z = -1 → False := by
    rintro rfl
    rw [hev.neg_one_pow] at h'
    norm_num at h'
  obtain ⟨ρ, u, hρ, hu1, hu2, hz⟩ := chart_cover z hz0
  have hQ := Qf_nonpos n hn z h1 ρ u hρ hz h'
  rcases le_or_gt 0 ρ with hρ0 | hρ0
  · have hρ' : ρ = ‖z‖ := by rw [← hρ, abs_of_nonneg hρ0]
    have hr1 : 1 ≤ ρ := hρ' ▸ h1
    have hr2 : ρ ≤ 17 / 10 := hρ' ▸ h2
    have hc := (cert_pos ρ u hr1 hr2 hu1 hu2).1
    rw [Qf_chart1] at hQ
    have t1 : 0 ≤ 16 * u ^ 2 * (3 * u ^ 2 - 1) ^ 2 := by positivity
    have t2 : 0 ≤ (ρ - 1) * Q1a ρ u := mul_nonneg (by linarith) hc.le
    have e1 : 16 * u ^ 2 * (3 * u ^ 2 - 1) ^ 2 = 0 := by linarith
    have e2 : (ρ - 1) * Q1a ρ u = 0 := by linarith
    have hρ1 : ρ = 1 := by
      rcases mul_eq_zero.mp e2 with h | h
      · linarith
      · linarith
    rcases mul_eq_zero.mp e1 with h | h
    · have hu0 : u ^ 2 = 0 := by linarith
      have hu : u = 0 := (pow_eq_zero_iff two_ne_zero).mp hu0
      apply hc1
      rw [hz, hρ1, hu]
      apply Complex.ext <;> simp [zc]
    · have hu : 3 * u ^ 2 - 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h
      apply hc6
      have ht : (1 - Complex.I * (u : ℂ)) ≠ 0 := by
        intro h0
        have := norm_one_sub_I_mul_sq u
        rw [h0] at this
        simp at this
        nlinarith [sq_nonneg u]
      have hzt : z * (1 - Complex.I * (u : ℂ)) = 1 + Complex.I * (u : ℂ) := by
        rw [hz, hρ1, zc_mul_conj]
        simp
      have hu' : (3 : ℂ) * (u : ℂ) ^ 2 - 1 = 0 := by exact_mod_cast hu
      have key : (z ^ 2 - z + 1) * (1 - Complex.I * (u : ℂ)) ^ 2 = 0 := by
        linear_combination (z * (1 - Complex.I * (u : ℂ)) + (1 + Complex.I * (u : ℂ)) -
          (1 - Complex.I * (u : ℂ))) * hzt + 3 * (u : ℂ) ^ 2 * Complex.I_sq - hu'
      rcases mul_eq_zero.mp key with hk | hk
      · exact hk
      · exact absurd ((pow_eq_zero_iff two_ne_zero).mp hk) ht
  · have hρ' : ρ = -‖z‖ := by rw [← hρ, abs_of_neg hρ0]; ring
    have hc := (cert_pos ‖z‖ u h1 h2 hu1 hu2).2
    rw [hρ', Qf_chart2] at hQ
    have t1 : 0 ≤ 16 * u ^ 2 * (u ^ 2 - 3) ^ 2 := by positivity
    have t2 : 0 ≤ (‖z‖ - 1) * Q1b ‖z‖ u := mul_nonneg (by linarith) hc.le
    have e1 : 16 * u ^ 2 * (u ^ 2 - 3) ^ 2 = 0 := by linarith
    have e2 : (‖z‖ - 1) * Q1b ‖z‖ u = 0 := by linarith
    have hm1 : ‖z‖ = 1 := by
      rcases mul_eq_zero.mp e2 with h | h
      · linarith
      · linarith
    have hu : u = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · have hu0 : u ^ 2 = 0 := by linarith
        exact (pow_eq_zero_iff two_ne_zero).mp hu0
      · have h3 : u ^ 2 - 3 = 0 := (pow_eq_zero_iff two_ne_zero).mp h
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - u) (by linarith : (0:ℝ) ≤ 1 + u)]
    apply hcm1
    rw [hz, hρ', hm1, hu]
    apply Complex.ext <;> simp [zc]

/-! ## One root outside the unit disc -/

-- [W1 helper] a product of reals that are all `≥ 1` is `≥ 1`.
lemma w1_one_le_prod (s : Multiset ℝ) (h : ∀ x ∈ s, 1 ≤ x) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have ha : 1 ≤ a := h a (Multiset.mem_cons_self a s)
    have hs : 1 ≤ s.prod := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    nlinarith

-- [W1 helper] each factor of such a product is at most the product.
lemma w1_le_prod (s : Multiset ℝ) (h : ∀ x ∈ s, 1 ≤ x) (x : ℝ) (hx : x ∈ s) : x ≤ s.prod := by
  rw [← Multiset.cons_erase hx, Multiset.prod_cons]
  have h1 : 1 ≤ (s.erase x).prod :=
    w1_one_le_prod _ (fun y hy => h y (Multiset.mem_of_mem_erase hy))
  have h2 : 1 ≤ x := h x hx
  nlinarith

-- [W1 helper]
lemma w1_max_beta (β : ℝ) (hβ : 1 < β) : max 1 ‖(β : ℂ)‖ = β := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact max_eq_right hβ.le

-- [W1 helper] from `landau`: `β * max 1 ‖z‖ ≤ √10` for every other root (with multiplicity).
lemma w1_beta_mul_le (n : ℕ) (hn : 6 ≤ n) (β : ℝ) (hβ : 1866 / 1000 < β)
    (hroot : β ^ n * (β ^ 4 - 2 * β ^ 3 + β - 1) - (β ^ 3 - β ^ 2 + 1) = 0) :
    ∀ z ∈ (Pc n).roots.erase (β : ℂ), β * max 1 ‖z‖ ≤ √10 := by
  intro z hz
  have hne : Pc n ≠ 0 := Pc_ne_zero n (by omega)
  have hmem : (β : ℂ) ∈ (Pc n).roots := by
    rw [mem_roots hne, IsRoot.def, eval_Pc]
    exact_mod_cast hroot
  have hL := landau n (by omega)
  rw [← Multiset.cons_erase hmem, Multiset.map_cons, Multiset.prod_cons,
    w1_max_beta β (by linarith)] at hL
  have hz' : max 1 ‖z‖ ≤ (((Pc n).roots.erase (β : ℂ)).map (fun a => max 1 ‖a‖)).prod := by
    apply w1_le_prod
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
      exact le_max_left _ _
    · exact Multiset.mem_map_of_mem _ hz
  have hβpos : 0 < β := by linarith
  calc β * max 1 ‖z‖ ≤ β * (((Pc n).roots.erase (β : ℂ)).map (fun a => max 1 ‖a‖)).prod := by
        gcongr
    _ ≤ √10 := hL

lemma roots_inside (n : ℕ) (hn : 6 ≤ n) (h6 : 6 ∣ n) (β : ℝ) (hβ : 1866 / 1000 < β)
    (hroot : β ^ n * (β ^ 4 - 2 * β ^ 3 + β - 1) - (β ^ 3 - β ^ 2 + 1) = 0) :
    ∀ z ∈ (Pc n).roots, z ≠ (β : ℂ) → ‖z‖ < 1 := by
  intro z hz hzβ
  have hz' : z ∈ (Pc n).roots.erase (β : ℂ) := (Multiset.mem_erase_of_ne hzβ).mpr hz
  have key := w1_beta_mul_le n hn β hβ hroot z hz'
  have hs : √10 < 31722 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hm : max 1 ‖z‖ < 17 / 10 := by
    by_contra hcon
    push Not at hcon
    nlinarith [le_max_left 1 ‖z‖]
  have h2 : ‖z‖ ≤ 17 / 10 := le_trans (le_max_right _ _) hm.le
  by_contra hlt
  push Not at hlt
  have hne : Pc n ≠ 0 := Pc_ne_zero n (by omega)
  have hroot' := (mem_roots hne).mp hz
  rw [IsRoot.def, eval_Pc] at hroot'
  exact no_root_annulus n hn h6 z hlt h2 hroot'

lemma count_beta (n : ℕ) (hn : 6 ≤ n) (β : ℝ) (hβ : 1866 / 1000 < β)
    (hroot : β ^ n * (β ^ 4 - 2 * β ^ 3 + β - 1) - (β ^ 3 - β ^ 2 + 1) = 0) :
    (Pc n).roots.count (β : ℂ) ≤ 1 := by
  by_contra hc
  push Not at hc
  have hmem : (β : ℂ) ∈ (Pc n).roots.erase (β : ℂ) := by
    rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
  have key := w1_beta_mul_le n hn β hβ hroot _ hmem
  rw [w1_max_beta β (by linarith)] at key
  have hs : √10 < 348 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

/-! ## The two real roots -/

lemma exists_big_root (n : ℕ) (hn : 18 ≤ n) : ∃ β : ℝ, 1866 / 1000 < β ∧ β < 187 / 100 ∧
    β ^ n * (β ^ 4 - 2 * β ^ 3 + β - 1) - (β ^ 3 - β ^ 2 + 1) = 0 := by
  set f : ℝ → ℝ := fun x => x ^ n * (x ^ 4 - 2 * x ^ 3 + x - 1) - (x ^ 3 - x ^ 2 + 1) with hf
  have hcont : ContinuousOn f (Set.Icc (1866 / 1000) (187 / 100)) := by
    apply Continuous.continuousOn
    fun_prop
  have ha : f (1866 / 1000) < 0 := by
    simp only [hf]
    have h1 : (0:ℝ) < (1866 / 1000) ^ n := by positivity
    have h2 : ((1866:ℝ) / 1000) ^ 4 - 2 * (1866 / 1000) ^ 3 + 1866 / 1000 - 1 < 0 := by norm_num
    have h3 : (0:ℝ) < (1866 / 1000) ^ 3 - (1866 / 1000) ^ 2 + 1 := by norm_num
    nlinarith [mul_neg_of_pos_of_neg h1 h2]
  have hb : 0 < f (187 / 100) := by
    simp only [hf]
    have h1 : ((187:ℝ) / 100) ^ 18 ≤ (187 / 100) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h2 : (0:ℝ) < ((187:ℝ) / 100) ^ 4 - 2 * (187 / 100) ^ 3 + 187 / 100 - 1 := by norm_num
    have h3 : ((187:ℝ) / 100) ^ 3 - (187 / 100) ^ 2 + 1 <
        ((187:ℝ) / 100) ^ 18 * (((187:ℝ) / 100) ^ 4 - 2 * (187 / 100) ^ 3 + 187 / 100 - 1) := by
      norm_num
    nlinarith [mul_le_mul_of_nonneg_right h1 h2.le]
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (by norm_num) hcont ⟨ha.le, hb.le⟩
  refine ⟨c, ?_, ?_, hfc⟩
  · rcases eq_or_lt_of_le hc.1 with h | h
    · rw [← h] at hfc
      linarith
    · exact h
  · rcases eq_or_lt_of_le hc.2 with h | h
    · rw [h] at hfc
      linarith
    · exact h

lemma exists_small_root (n : ℕ) (hn : 18 ≤ n) (he : Even n) : ∃ c : ℝ, -76 / 100 < c ∧ c < -75 / 100 ∧
    c ^ n * (c ^ 4 - 2 * c ^ 3 + c - 1) - (c ^ 3 - c ^ 2 + 1) = 0 := by
  set f : ℝ → ℝ := fun x => x ^ n * (x ^ 4 - 2 * x ^ 3 + x - 1) - (x ^ 3 - x ^ 2 + 1) with hf
  have hcont : ContinuousOn f (Set.Icc (-76 / 100) (-75 / 100)) := by
    apply Continuous.continuousOn
    fun_prop
  have ha : 0 < f (-76 / 100) := by
    simp only [hf]
    have e1 : ((-76:ℝ) / 100) ^ n = (76 / 100) ^ n := by
      rw [show ((-76:ℝ) / 100) = -(76 / 100) by norm_num]
      exact he.neg_pow _
    rw [e1]
    have h0 : (0:ℝ) ≤ (76 / 100) ^ n := by positivity
    have h1 : ((76:ℝ) / 100) ^ n ≤ (76 / 100) ^ 18 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h2 : ((-76:ℝ) / 100) ^ 4 - 2 * (-76 / 100) ^ 3 + -76 / 100 - 1 < 0 := by norm_num
    have h3 : ((76:ℝ) / 100) ^ 18 * (((-76:ℝ) / 100) ^ 4 - 2 * (-76 / 100) ^ 3 + -76 / 100 - 1) -
        (((-76:ℝ) / 100) ^ 3 - (-76 / 100) ^ 2 + 1) > 0 := by norm_num
    nlinarith [mul_le_mul_of_nonpos_right h1 h2.le]
  have hb : f (-75 / 100) < 0 := by
    simp only [hf]
    have e1 : ((-75:ℝ) / 100) ^ n = (75 / 100) ^ n := by
      rw [show ((-75:ℝ) / 100) = -(75 / 100) by norm_num]
      exact he.neg_pow _
    rw [e1]
    have h0 : (0:ℝ) ≤ (75 / 100) ^ n := by positivity
    have h2 : ((-75:ℝ) / 100) ^ 4 - 2 * (-75 / 100) ^ 3 + -75 / 100 - 1 < 0 := by norm_num
    have h3 : (0:ℝ) < ((-75:ℝ) / 100) ^ 3 - (-75 / 100) ^ 2 + 1 := by norm_num
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 h2.le]
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (by norm_num) hcont ⟨hb.le, ha.le⟩
  refine ⟨c, ?_, ?_, hfc⟩
  · rcases eq_or_lt_of_le hc.1 with h | h
    · rw [← h] at hfc
      linarith
    · exact h
  · rcases eq_or_lt_of_le hc.2 with h | h
    · rw [h] at hfc
      linarith
    · exact h

/-! ## Minimal polynomial and the Pisot property -/

lemma w2_norm_prod_lt_one (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ < 1) (hs : s ≠ 0) :
    ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha : ‖a‖ < 1 := h a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · subst ht
      simpa using ha
    · have := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)) ht
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) ha this.le

-- roots in the open unit disc (`roots_inside`, `count_beta`, `Polynomial.roots_mul`) and `Q.coeff 0 = ±1`
-- (`P_coeff_zero`), so `|Q(0)| = ∏ |roots| < 1` unless `Q` has no roots
-- (`Splits.coeff_zero_eq_prod_roots_of_monic`); hence `Q = 1`.
lemma minpoly_eq (n : ℕ) (hn : 18 ≤ n) (h6 : 6 ∣ n) (β : ℝ) (hβ : 1866 / 1000 < β) (hβ2 : β < 187 / 100)
    (hroot : β ^ n * (β ^ 4 - 2 * β ^ 3 + β - 1) - (β ^ 3 - β ^ 2 + 1) = 0) :
    minpoly ℤ β = P n := by
  have hint : IsIntegral ℤ β :=
    ⟨P n, P_monic n (by omega), by rw [← aeval_def, aeval_P_real]; exact hroot⟩
  have hdvd : minpoly ℤ β ∣ P n :=
    minpoly.isIntegrallyClosed_dvd hint (by rw [aeval_P_real]; exact hroot)
  obtain ⟨Q, hQ⟩ := hdvd
  have hmon : (minpoly ℤ β).Monic := minpoly.monic hint
  have hQmon : Q.Monic := hmon.of_mul_monic_left (hQ ▸ P_monic n (by omega))
  set m : ℂ[X] := (minpoly ℤ β).map (Int.castRingHom ℂ) with hm
  set q : ℂ[X] := Q.map (Int.castRingHom ℂ) with hq
  have hPc : Pc n = m * q := by
    rw [← map_P, hQ, Polynomial.map_mul]
  have hPc0 : Pc n ≠ 0 := Pc_ne_zero n (by omega)
  have hroots : (Pc n).roots = m.roots + q.roots := by
    rw [hPc]
    exact roots_mul (hPc ▸ hPc0)
  have hmmon : m.Monic := hmon.map _
  have hqmon : q.Monic := hQmon.map _
  -- β is a root of m
  have hβm : (β : ℂ) ∈ m.roots := by
    rw [mem_roots hmmon.ne_zero, IsRoot, hm, eval_map]
    have h0 : aeval β (minpoly ℤ β) = 0 := minpoly.aeval ℤ β
    rw [aeval_def] at h0
    have h1 : Complex.ofRealHom (eval₂ (algebraMap ℤ ℝ) β (minpoly ℤ β)) = 0 := by
      rw [h0, map_zero]
    have hcomp : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = Int.castRingHom ℂ := RingHom.ext_int _ _
    rw [hom_eval₂, hcomp] at h1
    exact h1
  have hβq : (β : ℂ) ∉ q.roots := by
    have hc := count_beta n (by omega) β hβ hroot
    rw [hroots, Multiset.count_add] at hc
    have : 0 < m.roots.count (β : ℂ) := Multiset.count_pos.mpr hβm
    rw [← Multiset.count_eq_zero]
    omega
  have hqin : ∀ z ∈ q.roots, ‖z‖ < 1 := by
    intro z hz
    have hz' : z ∈ (Pc n).roots := by
      rw [hroots]
      exact Multiset.mem_add.mpr (Or.inr hz)
    refine roots_inside n (by omega) h6 β hβ hroot z hz' ?_
    rintro rfl
    exact hβq hz
  -- constant coefficient of Q is a unit
  have hq0 : ‖q.coeff 0‖ = 1 := by
    have h := P_coeff_zero n (by omega)
    rw [hQ, mul_coeff_zero] at h
    rw [hq, coeff_map]
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' h with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] <;> simp
  have hqroots : q.roots = 0 := by
    by_contra hne
    have h1 := (IsAlgClosed.splits q).coeff_zero_eq_prod_roots_of_monic hqmon
    have h2 : ‖q.coeff 0‖ = ‖q.roots.prod‖ := by
      rw [h1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have h3 := w2_norm_prod_lt_one q.roots hqin hne
    linarith
  have hqdeg : q.natDegree = 0 := IsAlgClosed.roots_eq_zero_iff_natDegree_eq_zero.mp hqroots
  have hQdeg : Q.natDegree = 0 := by
    rw [← hQmon.natDegree_map (Int.castRingHom ℂ)]
    exact hqdeg
  have hQ1 : Q = 1 := hQmon.natDegree_eq_zero.mp hQdeg
  rw [hQ, hQ1, mul_one]

lemma isPisot_of (n : ℕ) (hn : 18 ≤ n) (h6 : 6 ∣ n) (β : ℝ) (hβ : 1866 / 1000 < β) (hβ2 : β < 187 / 100)
    (hroot : β ^ n * (β ^ 4 - 2 * β ^ 3 + β - 1) - (β ^ 3 - β ^ 2 + 1) = 0) : IsPisot β := by
  refine ⟨by linarith, ⟨P n, P_monic n (by omega), by rw [← aeval_def, aeval_P_real]; exact hroot⟩, ?_⟩
  intro z hz hne
  rw [minpoly_eq n hn h6 β hβ hβ2 hroot] at hz
  change z ∈ ((P n).map (algebraMap ℤ ℂ)).roots at hz
  rw [algebraMap_int_eq, map_P] at hz
  exact roots_inside n (by omega) h6 β hβ hroot z hz hne

/-! ## The counterexample -/

-- gives `φ` strictly monotone with `β ∘ n ∘ φ` convergent; degrees `n (φ k) + 4 → ∞`; with `ε = 1/5`, the
-- conjugate `c` from `exists_small_root` lies in `aroots` (minpoly = P) and has `‖c‖ < 0.76 < 4/5`.
theorem not_claim : ¬ Claim := by
  intro hC
  have hm : ∀ k : ℕ, 18 ≤ 6 * (k + 3) := fun k => by omega
  have h6 : ∀ k : ℕ, 6 ∣ 6 * (k + 3) := fun k => dvd_mul_right 6 _
  choose b hb1 hb2 hbr using fun k : ℕ => exists_big_root (6 * (k + 3)) (hm k)
  have hbIcc : ∀ k, b k ∈ Set.Icc (1:ℝ) 2 := fun k => ⟨by linarith [hb1 k], by linarith [hb2 k]⟩
  obtain ⟨L, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (1:ℝ) 2) hbIcc
  have hP : ∀ k, IsPisot (b (φ k)) := fun k =>
    isPisot_of _ (hm _) (h6 _) _ (hb1 _) (hb2 _) (hbr _)
  have hI : ∀ k, b (φ k) ∈ Set.Ioo 1 2 := fun k =>
    ⟨by linarith [hb1 (φ k)], by linarith [hb2 (φ k)]⟩
  have hdegk : ∀ k, (minpoly ℤ (b (φ k))).natDegree = 6 * (φ k + 3) + 4 := fun k => by
    rw [minpoly_eq _ (hm _) (h6 _) _ (hb1 _) (hb2 _) (hbr _), P_natDegree _ (by omega)]
  have hdeg : Tendsto (fun k => (minpoly ℤ (b (φ k))).natDegree) atTop atTop := by
    simp only [hdegk]
    refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    have : k ≤ φ k := hφ.id_le k
    show k ≤ 6 * (φ k + 3) + 4
    omega
  have hev := hC (fun k => b (φ k)) hP hI ⟨L, hlim⟩ hdeg (1 / 5) (by norm_num)
  obtain ⟨k, hk⟩ := hev.exists
  obtain ⟨c, hc1, hc2, hcr⟩ := exists_small_root (6 * (φ k + 3)) (hm _) ⟨3 * (φ k + 3), by ring⟩
  have hmem : (c : ℂ) ∈ (minpoly ℤ (b (φ k))).aroots ℂ := by
    rw [minpoly_eq _ (hm _) (h6 _) _ (hb1 _) (hb2 _) (hbr _)]
    change (c : ℂ) ∈ ((P _).map (algebraMap ℤ ℂ)).roots
    rw [algebraMap_int_eq, map_P, mem_roots (Pc_ne_zero _ (by omega)), IsRoot, eval_Pc]
    have := congrArg (fun x : ℝ => (x : ℂ)) hcr
    push_cast at this
    exact this
  have hne : (c : ℂ) ≠ (b (φ k) : ℂ) := by
    intro h
    have := Complex.ofReal_injective h
    linarith [hb1 (φ k)]
  have := hk (c : ℂ) hmem hne
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at this
  linarith


end OMA.P_mo_320502

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320502.main) := fun h => OMA.P_mo_320502.not_claim h
