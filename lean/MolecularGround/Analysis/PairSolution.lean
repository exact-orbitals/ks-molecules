module
public import MolecularGround.Analysis.PairAdmissibleTags

/-!
# Solutions of the equations of `m + 1` tags in the ratio

Order by order the equations of `m` tags of rate `D` at `X` and one tag of rate `d` at `x` become
equations in the ratio `t = |x| / |X|` at a fixed value of the free logarithm `τ`.
-/

open MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround
variable {m : ℕ}

/-- The transport operator of order `i` on an admissible function `f`, which stands for the
coefficient `u ^ κ • f` with `u = 1 - D t / d` and `κ = pairPhaseResidue D d`. The derivative in the
ratio is taken at a fixed value of the free logarithm `τ`. -/
def pairTransport (D d : ℝ) (r i : ℕ) (f : (Config m × Config 1) × ℝ → ℝ → ℂ)
    (p : (Config m × Config 1) × ℝ) (τ : ℝ) : ℂ :=
  ((d - D * p.2) * p.2) • deriv (fun s => f (p.1, s) τ) p.2 -
    (d * i + D * p.2 * (r + pairPhaseResidue D d p.1) -
      p.2 * (pairCrossNormalizedJoint p - pairCrossNormalizedJoint (p.1, 0))) • f p τ

/-- The source of order `i + 1`: the tags of order at least two of the functions
`∑ j, F k j (a, t) τ • w k j` with `k < i`. -/
def pairSource (mol : Molecule) (D d : ℝ) (r : ℕ) {K : ℕ → ℕ} (w : ∀ i, Fin (K i) → R3 → ℂ)
    (F : ∀ i, Fin (K i) → (Config m × Config 1) × ℝ → ℝ → ℂ) (i : ℕ)
    (p : (Config m × Config 1) × ℝ) (τ : ℝ) (y : R3) : ℂ :=
  ∑ k ∈ Finset.range i, ∑ j,
      pairInnerTag mol D d (i + 1 - k) (fun _ : Fin 1 => y) (tagExponent mol 1 d) (-(k : ℤ))
        (F k j) p τ * w k j y +
    ∑ h ∈ Finset.range i, (p.2 ^ (h + 2) : ℝ) • ∑ j,
      pairOuterTag mol D d (h + 2) (fun _ : Fin 1 => y) (tagExponent mol 2 D) (-(r : ℤ))
        (F (i - 1 - h) j) p τ * w (i - 1 - h) j y

/-- The functions `∑ j, F i j (a, t) τ • w i j` solve the equations of `m` tags of rate `D` and one
tag of rate `d`, order by order, at all unit directions in `V` and all ratios below `d / D`. -/
structure IsPairSolution (mol : Molecule) (D d e : ℝ) (r : ℕ) (V : Set (Config m × Config 1))
    {K : ℕ → ℕ} (w : ∀ i, Fin (K i) → R3 → ℂ)
    (F : ∀ i, Fin (K i) → (Config m × Config 1) × ℝ → ℝ → ℂ) : Prop where
  level : ∀ η : R3 → ℝ, IsTest η → ∀ a ∈ V, ∀ t ∈ Set.Ioo 0 (d / D), ∀ τ,
    ∫ y, (mol.oneElectron η y - e * η y) • ∑ j, F 0 j (a, t) τ * w 0 j y = 0
  equation : ∀ i, ∀ η : R3 → ℝ, IsTest η → ∀ a ∈ V, ‖a.1‖ = 1 → ‖a.2‖ = 1 →
    ∀ t ∈ Set.Ioo 0 (d / D), ∀ τ,
    ∫ y, ((mol.oneElectron η y - e * η y) • ∑ j, F (i + 1) j (a, t) τ * w (i + 1) j y +
      η y • (∑ j, pairTransport D d r i (F i j) (a, t) τ * w i j y +
        ∑ k ∈ Finset.range i, ∑ j,
          pairInnerTag mol D d (i + 1 - k) (fun _ : Fin 1 => y) (tagExponent mol 1 d) (-(k : ℤ))
            (F k j) (a, t) τ * w k j y +
        ∑ h ∈ Finset.range i, (t ^ (h + 2) : ℝ) • ∑ j,
          pairOuterTag mol D d (h + 2) (fun _ : Fin 1 => y) (tagExponent mol 2 D) (-(r : ℤ))
            (F (i - 1 - h) j) (a, t) τ * w (i - 1 - h) j y)) = 0

end MolecularGround
