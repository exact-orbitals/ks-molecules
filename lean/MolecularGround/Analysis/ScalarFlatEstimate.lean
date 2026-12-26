module

public import MolecularGround.Eigenvectors

/-!
# The estimate for flat functions

An estimate with a weight for `-½Δ + ½D²` on functions with compact support in `r ≥ R`, with values
in a Hilbert space. The exponent is `D r + B log (r / R) - σR ((R / r)^{1/4} + η)`, where `η` is a
function of the direction.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

/-- A function of the direction, smooth away from the origin and not negative. -/
structure IsFlatAngularWeight {ι : Type*} [Fintype ι] (η : EuclideanSpace ℝ ι → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ η ({0}ᶜ)
  nonneg : ∀ x ≠ 0, 0 ≤ η x
  homogeneous : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, η (t • x) = η x

/-- The exponent of the weight. -/
def flatExponent {ι : Type*} [Fintype ι] (D B sigma R : ℝ)
    (η : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  D*‖x‖ + B*Real.log (‖x‖/R) - sigma*R*((R/‖x‖) ^ (1/4:ℝ) + η x)

def flatMassWeight (B sigma R r : ℝ) : ℝ := √(B + sigma*R*(R/r) ^ (1/4:ℝ)/4)/r

/-- **The estimate for flat functions.** The number `c` does not depend on `B`. So for large `B` a
potential of the size `C / r` does no harm. First `B` is large, then `σ` is small, then `R` is
large. -/
def ScalarFlatEstimate : Prop :=
  ∀ (ι : Type*) [Fintype ι] [DecidableEq ι],
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
      ∀ (D : ℝ), 0 < D →
    ∀ η : EuclideanSpace ℝ ι → ℝ, IsFlatAngularWeight η →
    ∃ c > 0, ∃ B₀ > 0, ∀ B ≥ B₀, ∃ sigma₀ > 0, ∀ sigma ∈ Set.Ioc 0 sigma₀,
      ∃ R₀ > 0, ∀ R ≥ R₀,
        ∀ (v lv : EuclideanSpace ℝ ι → H) (dv : ι → EuclideanSpace ℝ ι → H),
          HasH2Laplacian v dv lv → HasCompactSupport v →
          (∀ x, v x ≠ 0 → R ≤ ‖x‖) →
          ENNReal.ofReal c * (eLpNorm (fun x =>
            (flatMassWeight B sigma R ‖x‖ * Real.exp (flatExponent D B sigma R η x)) • v x)
            2 volume)^2 ≤
          (eLpNorm (fun x => Real.exp (flatExponent D B sigma R η x) •
            ((-(1/2:ℝ)) • lv x + (D^2/2) • v x)) 2 volume)^2

end MolecularGround
