import Mathlib

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Matrix Polynomial

abbrev PeriodicSSH.Assignment (M : ℕ) := Fin M → Bool
abbrev PeriodicSSH.Operator (M : ℕ) := Matrix (PeriodicSSH.Assignment M) (PeriodicSSH.Assignment M) ℂ

def PeriodicSSH.qubitZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

def PeriodicSSH.tensorOp {M : ℕ} (w : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i, w i (x i) (y i)

/-- Local factors of the Jordan–Wigner annihilator at mode j. -/
noncomputable def PeriodicSSH.fermionWord {M : ℕ} (j i : Fin M) : Matrix Bool Bool ℂ :=
  if i < j then PeriodicSSH.qubitZ.submatrix finTwoEquiv.symm finTwoEquiv.symm
  else if i = j then Matrix.single false true (1 : ℂ) else 1

noncomputable def PeriodicSSH.annihilator {M : ℕ} (j : Fin M) : PeriodicSSH.Operator M :=
  Matrix.submatrix
    (PeriodicSSH.tensorOp (fun i =>
      Matrix.submatrix (PeriodicSSH.fermionWord j i) finTwoEquiv finTwoEquiv))
    (fun (s : PeriodicSSH.Assignment M) (i : Fin M) => finTwoEquiv.symm (s i))
    (fun (s : PeriodicSSH.Assignment M) (i : Fin M) => finTwoEquiv.symm (s i))

noncomputable def PeriodicSSH.numberOperator (M : ℕ) : PeriodicSSH.Operator M :=
  ∑ j : Fin M, (PeriodicSSH.annihilator j)ᴴ * PeriodicSSH.annihilator j

/-- The single-particle hopping matrix of the ring, with intercell hopping one. -/
noncomputable def PeriodicSSH.hopping (N : ℕ) (v : ℝ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  fun i j =>
    (if i.val / 2 = j.val / 2 ∧ i ≠ j then v else 0) +
    (if (i.val % 2 = 1 ∧ j.val = (i.val + 1) % (2 * N)) ∨
        (j.val % 2 = 1 ∧ i.val = (j.val + 1) % (2 * N)) then 1 else 0)

noncomputable def PeriodicSSH.hamiltonian (N : ℕ) (v : ℝ) : PeriodicSSH.Operator (2 * N) :=
  ∑ i, ∑ j, ((PeriodicSSH.hopping N v i j : ℝ) : ℂ) •
    ((PeriodicSSH.annihilator i)ᴴ * PeriodicSSH.annihilator j)

/-- A nonzero N-particle vector minimizing the Rayleigh quotient in its particle sector. -/
def PeriodicSSH.IsHalfFilledGroundState (N : ℕ) (v : ℝ)
    (ψ : PeriodicSSH.Assignment (2 * N) → ℂ) : Prop :=
  ψ ≠ 0 ∧ PeriodicSSH.numberOperator (2 * N) *ᵥ ψ = (N : ℂ) • ψ ∧
  ∀ φ : PeriodicSSH.Assignment (2 * N) → ℂ,
    φ ≠ 0 → PeriodicSSH.numberOperator (2 * N) *ᵥ φ = (N : ℂ) • φ →
      (star ψ ⬝ᵥ (PeriodicSSH.hamiltonian N v *ᵥ ψ)).re * (star φ ⬝ᵥ φ).re ≤
        (star φ ⬝ᵥ (PeriodicSSH.hamiltonian N v *ᵥ φ)).re * (star ψ ⬝ᵥ ψ).re

/-- Trace out the modes after the first L complete unit cells. -/
noncomputable def PeriodicSSH.reduce {N L : ℕ} (h : 2 * L ≤ 2 * N)
    (X : PeriodicSSH.Operator (2 * N)) : PeriodicSSH.Operator (2 * L) :=
  fun a b => ∑ x, ∑ y,
    if (∀ i : Fin (2 * L), x (Fin.castLE h i) = a i) ∧
        (∀ i : Fin (2 * L), y (Fin.castLE h i) = b i) ∧
        (∀ k : Fin (2 * N), 2 * L ≤ k.val → x k = y k) then X x y else 0

/-- Spectral entropy with algebraic multiplicities and the principal complex logarithm. -/
noncomputable def PeriodicSSH.matrixEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : ℂ :=
  (X.charpoly.roots.map (fun z => -(z * Complex.log z))).sum

noncomputable def PeriodicSSH.averagedExcess {N L : ℕ} (h : 2 * L ≤ 2 * N)
    (ψ₁ ψ₂ : PeriodicSSH.Assignment (2 * N) → ℂ) : ℝ :=
  (PeriodicSSH.matrixEntropy
    (PeriodicSSH.reduce h ((star ψ₂ ⬝ᵥ ψ₁)⁻¹ • Matrix.vecMulVec ψ₁ (star ψ₂)))).re -
  ((PeriodicSSH.matrixEntropy
    (PeriodicSSH.reduce h ((star ψ₁ ⬝ᵥ ψ₁)⁻¹ • Matrix.vecMulVec ψ₁ (star ψ₁)))).re +
   (PeriodicSSH.matrixEntropy
    (PeriodicSSH.reduce h ((star ψ₂ ⬝ᵥ ψ₂)⁻¹ • Matrix.vecMulVec ψ₂ (star ψ₂)))).re) / 2

def wishpool_target_prop : Prop :=
  ∀ (N L : ℕ) (h : 2 * L ≤ 2 * N), 1 ≤ L → L < N → ∀ v₁ v₂ : ℝ,
    ((|v₁| < 1 ∧ |v₂| < 1) ∨ (1 < |v₁| ∧ 1 < |v₂|)) →
    ∀ ψ₁ ψ₂ : PeriodicSSH.Assignment (2 * N) → ℂ,
      PeriodicSSH.IsHalfFilledGroundState N v₁ ψ₁ →
      PeriodicSSH.IsHalfFilledGroundState N v₂ ψ₂ →
      star ψ₂ ⬝ᵥ ψ₁ ≠ 0 → PeriodicSSH.averagedExcess h ψ₁ ψ₂ ≤ 0
