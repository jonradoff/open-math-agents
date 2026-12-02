import OMAStatements.S_mo_89077

namespace OMA.S_mo_89077.Pf

open OMA.S_mo_89077

/-- The embedding of the Gaussian rationals into the complex numbers. -/
noncomputable def toC : RatI →+* ℂ where
  toFun w := ⟨(w.re : ℝ), (w.im : ℝ)⟩
  map_one' := by
    apply Complex.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  map_zero' := by
    apply Complex.ext <;> simp
  map_add' z w := by
    apply Complex.ext <;> simp

lemma toC_re (w : RatI) : (toC w).re = (w.re : ℝ) := rfl

lemma toC_im (w : RatI) : (toC w).im = (w.im : ℝ) := rfl

lemma toC_mk (u v : ℚ) : toC ⟨u, v⟩ = (⟨(u : ℝ), (v : ℝ)⟩ : ℂ) := rfl

/-- The squared modulus of the integer polynomial at a point of the plane. -/
noncomputable def gg (p : Polynomial ℤ) (x : ℝ × ℝ) : ℝ :=
  Complex.normSq ((p.map (Int.castRingHom ℂ)).eval (⟨x.1, x.2⟩ : ℂ))

lemma cont_mk : Continuous (fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ)) := by
  have h : (fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ)) =
      fun x => (x.1 : ℂ) + (x.2 : ℂ) * Complex.I := by
    funext x
    exact Complex.mk_eq_add_mul_I x.1 x.2
  rw [h]
  fun_prop

lemma gg_cont (p : Polynomial ℤ) : Continuous (gg p) :=
  Complex.continuous_normSq.comp ((Polynomial.continuous _).comp cont_mk)

lemma gg_nonneg (p : Polynomial ℤ) (x : ℝ × ℝ) : 0 ≤ gg p x :=
  Complex.normSq_nonneg _

lemma gg_eq_zero (p : Polynomial ℤ) (x : ℝ × ℝ) : gg p x = 0 ↔ root p x := by
  unfold gg root
  exact Complex.normSq_eq_zero

lemma qEval_toC (p : Polynomial ℤ) (u v : ℚ) :
    toC (qEval p u v) = (p.map (Int.castRingHom ℂ)).eval (⟨(u : ℝ), (v : ℝ)⟩ : ℂ) := by
  unfold qEval
  rw [Polynomial.hom_eval₂, Polynomial.eval_map, toC_mk]
  congr 1
  exact RingHom.ext_int _ _

lemma qEval_gg (p : Polynomial ℤ) (u v : ℚ) :
    (((qEval p u v).re ^ 2 + (qEval p u v).im ^ 2 : ℚ) : ℝ) = gg p ((u : ℝ), (v : ℝ)) := by
  unfold gg
  rw [← qEval_toC, Complex.normSq_apply, toC_re, toC_im]
  push_cast
  ring

lemma dist_pair (x : ℝ × ℝ) (a b : ℝ) : dist x (a, b) = max |x.1 - a| |x.2 - b| := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]

lemma test_iff (p : Polynomial ℤ) (a b r : ℚ) :
    test p a b r ↔ ∃ x : ℝ × ℝ, root p x ∧ dist x ((a : ℝ), (b : ℝ)) < r := by
  constructor
  · rintro ⟨s, hs0, hsr, h⟩
    have hs0' : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0.le
    have hK : IsCompact (Metric.closedBall ((a : ℝ), (b : ℝ)) (s : ℝ)) :=
      isCompact_closedBall _ _
    have hne : (Metric.closedBall ((a : ℝ), (b : ℝ)) (s : ℝ)).Nonempty :=
      ⟨((a : ℝ), (b : ℝ)), Metric.mem_closedBall_self hs0'⟩
    obtain ⟨z, hzK, hzmin⟩ := hK.exists_isMinOn hne (gg_cont p).continuousOn
    have hz0 : gg p z = 0 := by
      by_contra hne0
      have hpos : 0 < gg p z := lt_of_le_of_ne (gg_nonneg p z) (Ne.symm hne0)
      obtain ⟨ε, hε0, hεz⟩ := exists_rat_btwn hpos
      have hε0' : (0 : ℚ) < ε := by exact_mod_cast hε0
      obtain ⟨u, v, huv, hsmall⟩ := h ε hε0'
      have hmem : ((u : ℝ), (v : ℝ)) ∈ Metric.closedBall ((a : ℝ), (b : ℝ)) (s : ℝ) := by
        rw [Metric.mem_closedBall, dist_pair]
        have : ((max |u - a| |v - b| : ℚ) : ℝ) < (s : ℝ) := by exact_mod_cast huv
        push_cast at this
        exact this.le
      have h1 : gg p z ≤ gg p ((u : ℝ), (v : ℝ)) := hzmin hmem
      have h2 : gg p ((u : ℝ), (v : ℝ)) < (ε : ℝ) := by
        rw [← qEval_gg]
        exact_mod_cast hsmall
      linarith
    refine ⟨z, (gg_eq_zero p z).1 hz0, ?_⟩
    have hzs : dist z ((a : ℝ), (b : ℝ)) ≤ (s : ℝ) := Metric.mem_closedBall.1 hzK
    have hsr' : (s : ℝ) < (r : ℝ) := by exact_mod_cast hsr
    linarith
  · rintro ⟨x, hx, hd⟩
    have hd0 : 0 ≤ dist x ((a : ℝ), (b : ℝ)) := dist_nonneg
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hd
    refine ⟨s, ?_, ?_, ?_⟩
    · have : (0 : ℝ) < (s : ℝ) := by linarith
      exact_mod_cast this
    · exact_mod_cast hs2
    · intro ε hε
      have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have hcont := (gg_cont p).continuousAt (x := x)
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨δ, hδ0, hδ⟩ := hcont (ε : ℝ) hε'
      set η : ℝ := min δ ((s : ℝ) - dist x ((a : ℝ), (b : ℝ))) with hη
      have hη0 : 0 < η := lt_min hδ0 (by linarith)
      obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show x.1 - η < x.1 + η by linarith)
      obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show x.2 - η < x.2 + η by linarith)
      have hux : dist ((u : ℝ), (v : ℝ)) x < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        apply max_lt
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
      refine ⟨u, v, ?_, ?_⟩
      · have htri := dist_triangle ((u : ℝ), (v : ℝ)) x ((a : ℝ), (b : ℝ))
        have hηle : η ≤ (s : ℝ) - dist x ((a : ℝ), (b : ℝ)) := min_le_right _ _
        have hlt : dist ((u : ℝ), (v : ℝ)) ((a : ℝ), (b : ℝ)) < (s : ℝ) := by linarith
        rw [dist_pair] at hlt
        have : ((max |u - a| |v - b| : ℚ) : ℝ) < (s : ℝ) := by
          push_cast
          exact hlt
        exact_mod_cast this
      · have hδle : η ≤ δ := min_le_left _ _
        have hg := hδ (lt_of_lt_of_le hux hδle)
        rw [Real.dist_eq, (gg_eq_zero p x).2 hx, sub_zero,
          abs_of_nonneg (gg_nonneg p _)] at hg
        have : (((qEval p u v).re ^ 2 + (qEval p u v).im ^ 2 : ℚ) : ℝ) < (ε : ℝ) := by
          rw [qEval_gg]
          exact hg
        exact_mod_cast this

end OMA.S_mo_89077.Pf

open OMA.S_mo_89077.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_89077.main := by
  intro S q
  constructor
  · intro h a b r hq
    obtain ⟨z, hz, hzd⟩ := (test_iff q a b r).1 hq
    have hzc := h hz
    rw [Metric.mem_closure_iff] at hzc
    obtain ⟨w, ⟨p, hpS, hpw⟩, hzw⟩ := hzc ((r : ℝ) - dist z ((a : ℝ), (b : ℝ))) (by linarith)
    refine ⟨p, hpS, (test_iff p a b r).2 ⟨w, hpw, ?_⟩⟩
    have htri := dist_triangle w z ((a : ℝ), (b : ℝ))
    have hc := dist_comm z w
    linarith
  · intro H z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.1 - r < z.1 + r by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.2 - r < z.2 + r by linarith)
    have hzab : dist z ((a : ℝ), (b : ℝ)) < (r : ℝ) := by
      rw [dist_pair]
      apply max_lt
      · rw [abs_lt]; constructor <;> linarith
      · rw [abs_lt]; constructor <;> linarith
    obtain ⟨p, hpS, hp⟩ := H a b r ((test_iff q a b r).2 ⟨z, hz, hzab⟩)
    obtain ⟨w, hw, hwd⟩ := (test_iff p a b r).1 hp
    refine ⟨w, ⟨p, hpS, hw⟩, ?_⟩
    have htri := dist_triangle z ((a : ℝ), (b : ℝ)) w
    have hc := dist_comm w ((a : ℝ), (b : ℝ))
    linarith
