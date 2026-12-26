module

public import MolecularGround.FormalSolutions

/-!
# Statements used in several parts of the proof
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- **Local compactness.** A sequence that is bounded in `H¹(ℝᵈ)` has a subsequence that converges
in `L²` on every ball. -/
def LocalCompactness : Prop :=
  ∀ (d : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℂ)
    (g : ℕ → Fin d → EuclideanSpace ℝ (Fin d) → ℂ) (C : NNReal),
    (∀ k, HasH1Gradient (f k) (g k)) →
    (∀ k, eLpNorm (f k) 2 volume ≤ C ∧ ∀ i, eLpNorm (g k i) 2 volume ≤ C) →
    ∃ (φ : ℕ → ℕ) (u : EuclideanSpace ℝ (Fin d) → ℂ), StrictMono φ ∧ MemLp u 2 volume ∧
      ∀ R : ℝ, Tendsto (fun k => eLpNorm (f (φ k) - u) 2 (volume.restrict (Metric.ball 0 R)))
        atTop (𝓝 0)

/-- **Half plane.** A bounded holomorphic function on the part `|z| > 1` of the right half-plane
that decays exponentially on the imaginary edges is zero. -/
def HalfPlaneLemma : Prop :=
  ∀ (f : ℂ → ℂ) (C c : ℝ), 0 < c → DifferentiableOn ℂ f {z | 0 < z.re ∧ 1 < ‖z‖} →
    ContinuousOn f {z | 0 ≤ z.re ∧ 1 ≤ ‖z‖} → (∀ z, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖f z‖ ≤ C) →
    (∀ z, z.re = 0 → 1 ≤ ‖z‖ → ‖f z‖ ≤ C * Real.exp (-c * ‖z‖)) →
    ∀ z, 0 ≤ z.re → 1 ≤ ‖z‖ → f z = 0

/-- **Levels of one electron.** Below every negative number there are only finitely many levels,
each of finite multiplicity. An eigenfunction at the level `b` admits every exponential rate below
`√(-2b)`. -/
def OneElectronLevels : Prop :=
  ∀ mol : Molecule,
    (∀ c < 0, {b | b ≤ c ∧ ∃ u, IsBoundState mol b u}.Finite) ∧
    (∀ b < 0, ∃ (N : ℕ) (u : Fin N → R3 → ℂ), ∀ w, IsBoundState mol b w →
      ∃ c : Fin N → ℂ, w = fun y => ∑ j, c j * u j y) ∧
    ∀ b < 0, ∀ u, IsBoundState mol b u → ∀ t < √(-2 * b),
      MemLp (fun y => Real.exp (t * ‖y‖) • u y) 2 volume

/-- **The reduced inverse of one electron.** Let `L < 0` and `0 ≤ t < √(-2L)`. If `f` has the weight
`e^{t|y|}` and is orthogonal to all eigenfunctions at `L`, then `(h - L) v = f` has a solution `v`
that is orthogonal to them as well. It is continuous, it is in `H²` with the same weight, and it is
bounded by `f` in this weight, in `L²` and at every point. If `L` is not a level, every `f` is
allowed. -/
def ReducedInverse : Prop :=
  ∀ (mol : Molecule) (L t : ℝ), L < 0 → 0 ≤ t → t < √(-2 * L) → ∃ C : NNReal, ∀ f : R3 → ℂ,
    MemLp (fun y => Real.exp (t * ‖y‖) • f y) 2 volume →
    (∀ u, IsBoundState mol L u → ∫ y, inner ℂ (u y) (f y) = 0) →
    ∃ v : R3 → ℂ, Continuous v ∧ IsWeightedH2 t v ∧
      (∀ η : R3 → ℝ, IsTest η → ∫ y, (mol.oneElectron η y - L * η y) • v y = ∫ y, η y • f y) ∧
      (∀ u, IsBoundState mol L u → ∫ y, inner ℂ (u y) (v y) = 0) ∧
      eLpNorm (fun y => Real.exp (t * ‖y‖) • v y) 2 volume ≤
        C * eLpNorm (fun y => Real.exp (t * ‖y‖) • f y) 2 volume ∧
      ∀ y, ENNReal.ofReal (Real.exp (t * ‖y‖) * ‖v y‖) ≤
        C * eLpNorm (fun y => Real.exp (t * ‖y‖) • f y) 2 volume

end MolecularGround
