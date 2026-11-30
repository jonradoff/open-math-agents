import Mathlib

/-!
# Is there a structural way to show that Ridge regression is equal to a weighted average of lower dimensional models?

Source: https://mathoverflow.net/questions/485964
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `X` be a real `n × k` design matrix, `y ∈ ℝⁿ` a response and `λ > 0`. The source recalls the
Leamer–Chamberlain (1976) identity: the ridge estimator `(X'X + λI)⁻¹ X'y` equals
`∑_{I ⊆ {1,…,k}} w_I β̂(I)` with `w_I = λ^(k - |I|) det (X(I)'X(I)) / det (X'X + λI)`, where `X(I)`
is the `n × |I|` matrix of the columns of `X` with index in `I` and `β̂(I)` is the least-squares
estimator that uses only the covariates in `I`. It then considers the determinantal process on the
observations `{1,…,n}` with kernel `K = X(X'X + λI)⁻¹X'`. The spectral way of sampling it (keep each
eigen-index `i` independently with probability `μᵢ/(μᵢ + λ)`, then sample the constant-size process
with kernel `U(I)U(I)'` on the kept eigenvectors) selects the index set `I` with probability
`λ^(k - |I|) ∏_{i ∈ I} μᵢ / det (X'X + λI)`, which is not `w_I`. The question: is there a way to
sample from `K` that selects each model `I` with exactly the probability `w_I`, and which would
then also give the identity?

`main` states, for all `n`, `k`, `X` and `λ > 0`:
1. the Leamer–Chamberlain identity itself, for every `y`;
2. a two-stage sampling scheme for `K` of the source's kind exists, and it gives the identity in
   the way the source's edit describes for least squares. Precisely, there are matrices `Q I`, one
   for each model `I ⊆ {1,…,k}`, such that
   (a) each `Q I` is the kernel of a constant-size projection process that uses only the
       covariates in `I` (`IsModelProjection`);
   (b) choosing `I` with probability `w_I` and then sampling the process with kernel `Q I` gives
       exactly the law of the determinantal process with kernel `K`: for every set `A` of
       observations, `det K_A = ∑_I w_I det (Q I)_A`, where `M_A` is the principal submatrix of
       `M` on `A`;
   (c) for every model `I` such that `X(I)` has full column rank, the second stage reproduces
       least squares as in the edit: drawing `|I|` observations `s` with probability
       `det (Q I)_s` and fitting model `I` exactly on them gives `β̂(I)` on average,
       `∑_{|s| = |I|} det (Q I)_s β̂(I, s) = β̂(I)`;
   (d) the whole scheme's average of these fits is the ridge estimator,
       `∑_I w_I ∑_{|s| = |I|} det (Q I)_s β̂(I, s) = (X'X + λI)⁻¹ X'y`.

Conventions.
* A determinantal process on a finite set is determined by its inclusion probabilities
  `P(A ⊆ Y) = det K_A`, and a mixture of processes has the mixed inclusion probabilities, so (b)
  says that the two-stage scheme samples `K` exactly. Its case `A = ∅` reads
  `∑_I w_I = 1`, and `w_I ≥ 0` because `λ > 0`, so the first stage is a probability distribution.
* `IsModelProjection X I Q`: `Q` is symmetric and idempotent (an orthogonal projection, so the
  process has a constant number of points, its trace), every column of `Q` lies in the column space
  of `X(I)`, and the trace is `|I|` whenever `X(I)` has full column rank. This mirrors the source's
  second stage, whose kernel `U(I)U(I)'` is the orthogonal projection onto the span of the `|I|`
  selected eigenvectors. Models with `w_I = 0` never occur in the first stage.
* `β̂(I, s)` (`subFit`) is least squares of `y_s` on `X(I)_s`, the block of `X` with rows in `s`
  and columns in `I`, written in `ℝᵏ` with zeros outside `I`. When `|s| = |I|` and the square
  block `X(I)_s` is invertible it is the exact fit `X(I)_s⁻¹ y_s` of the source's edit; otherwise
  the inverse is Mathlib's (zero). A projection kernel of trace `|I|` gives a process with exactly
  `|I|` points that picks the set `s` with probability `det (Q I)_s`, so (c) and (d) average over
  the scheme's own probabilities.
* `β̂(I) = (X(I)'X(I))⁻¹ X(I)'y` is written as a vector of `ℝᵏ` with zeros outside `I`, and
  `β̂(∅) = 0`. When `X(I)` does not have full column rank the inverse is Mathlib's (zero) and
  `w_I = 0`, so these terms do not contribute. There is no intercept, as in the source, and `I`
  ranges over all `2ᵏ` subsets.
* `n` and `k` are arbitrary natural numbers; `k > n` is allowed.
-/

namespace OMA.S_mo_485964

open Matrix

/-- `X(I)`: the columns of `X` with index in `I`. -/
def cols {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (I : Finset (Fin k)) : Matrix (Fin n) I ℝ :=
  X.submatrix id (fun j => (j : Fin k))

/-- The principal minor `det M_A` of `M` on the index set `A`. -/
noncomputable def principalMinor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) : ℝ :=
  (M.submatrix (fun i : A => (i : Fin n)) (fun i : A => (i : Fin n))).det

/-- The ridge estimator `(X'X + λI)⁻¹ X'y`. -/
noncomputable def ridge {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (lam : ℝ) (y : Fin n → ℝ) :
    Fin k → ℝ :=
  (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- `β̂(I)`: least squares on the covariates in `I`, as a vector of `ℝᵏ` with zeros outside `I`. -/
noncomputable def ols {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (I : Finset (Fin k)) : Fin k → ℝ :=
  fun j => if h : j ∈ I then (((cols X I)ᵀ * cols X I)⁻¹ *ᵥ ((cols X I)ᵀ *ᵥ y)) ⟨j, h⟩ else 0

/-- `X(I)_s`: the block of `X` with rows in `s` and columns in `I`. -/
def block {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (s : Finset (Fin n)) (I : Finset (Fin k)) :
    Matrix s I ℝ :=
  X.submatrix (fun i : s => (i : Fin n)) (fun j : I => (j : Fin k))

/-- `β̂(I, s)`: least squares of `y_s` on `X(I)_s`, as a vector of `ℝᵏ` with zeros outside `I`.
For `|s| = |I|` and `X(I)_s` invertible, this is the exact fit `X(I)_s⁻¹ y_s`. -/
noncomputable def subFit {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (I : Finset (Fin k)) (s : Finset (Fin n)) : Fin k → ℝ :=
  fun j => if h : j ∈ I then
    (((block X s I)ᵀ * block X s I)⁻¹ *ᵥ ((block X s I)ᵀ *ᵥ (fun i : s => y i))) ⟨j, h⟩ else 0

/-- The Leamer–Chamberlain weight `w_I = λ^(k - |I|) det (X(I)'X(I)) / det (X'X + λI)`. -/
noncomputable def lcWeight {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (lam : ℝ)
    (I : Finset (Fin k)) : ℝ :=
  lam ^ (k - I.card) * ((cols X I)ᵀ * cols X I).det /
    (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).det

/-- The kernel `K = X(X'X + λI)⁻¹X'` on the observations. -/
noncomputable def ridgeKernel {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  X * (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ * Xᵀ

/-- `Q` is the kernel of a constant-size projection process that uses only the covariates in `I`:
symmetric, idempotent, with columns in the column space of `X(I)`, and of trace `|I|` when `X(I)`
has full column rank. -/
def IsModelProjection {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (I : Finset (Fin k))
    (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Qᵀ = Q ∧ Q * Q = Q ∧ (∃ B : Matrix I (Fin n) ℝ, Q = cols X I * B) ∧
    (((cols X I)ᵀ * cols X I).det ≠ 0 → Q.trace = I.card)

/-- The Leamer–Chamberlain identity holds, and the determinantal process with kernel
`K = X(X'X + λI)⁻¹X'` can be sampled by first choosing model `I` with probability `w_I` and then
sampling a constant-size projection process that uses only the covariates in `I`; given the model,
the exact fits on the sampled observations average to `β̂(I)`, and over the whole scheme to the
ridge estimator. -/
theorem main : ∀ (n k : ℕ) (X : Matrix (Fin n) (Fin k) ℝ) (lam : ℝ), 0 < lam →
    (∀ y : Fin n → ℝ, ridge X lam y = ∑ I : Finset (Fin k), lcWeight X lam I • ols X y I) ∧
    ∃ Q : Finset (Fin k) → Matrix (Fin n) (Fin n) ℝ,
      (∀ I, IsModelProjection X I (Q I)) ∧
      (∀ A : Finset (Fin n),
        principalMinor (ridgeKernel X lam) A =
          ∑ I : Finset (Fin k), lcWeight X lam I * principalMinor (Q I) A) ∧
      (∀ (I : Finset (Fin k)) (y : Fin n → ℝ), ((cols X I)ᵀ * cols X I).det ≠ 0 →
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard I.card,
            principalMinor (Q I) s • subFit X y I s = ols X y I) ∧
      ∀ y : Fin n → ℝ,
        ∑ I : Finset (Fin k), lcWeight X lam I •
            ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard I.card,
              principalMinor (Q I) s • subFit X y I s = ridge X lam y := by
  sorry

end OMA.S_mo_485964
