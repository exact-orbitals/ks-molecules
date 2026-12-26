module

public import MolecularGround.Analysis.QuarticNorm
public import MolecularGround.ConeExpansions
public import MolecularGround.Statements.Removal

/-!
# The last removals

At most two electrons stay. The localized solutions for them have a common exponential weight
(`CommonWeight`) and an estimate off the space of these solutions (`KernelEstimate`). So the wave
function has an expansion on the cone of directions in which the other electrons leave
(`ConeExpansion`). If one electron stays, the expansion is a formal solution (`GroupFromOne`). If
two stay, one of them leaves as well, and the two expansions together give a formal solution of this
single electron (`SingleFromTwo`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-! ## The electrons that stay -/

/-- **A common weight.** For at most two electrons and a negative energy, all localized solutions
have one common exponential weight. -/
def CommonWeight : Prop :=
  ∀ (mol : Molecule) (q : ℕ) (L : ℝ), q ≤ 2 → L < 0 → ∃ b > 0, ∀ w : Config q → ℂ,
    IsLocalizedSolution mol L w → MemLp (fun y => Real.exp (b * ‖y‖) • w y) 2 volume

/-- **Estimate off the kernel.** Let all localized solutions for the energy `L` have the weight
`e^{b₀N}` with `N = (1 + ∑ⱼ |yⱼ|⁴)^{1/4}`. Then they span a finite-dimensional space, and on its
orthogonal complement `H_q - L` has an inverse that costs an arbitrarily small part of a weight
below `b₀`. The energy `L` may be in the continuous spectrum. -/
def KernelEstimate : Prop :=
  ∀ (mol : Molecule) (q : ℕ) (L b₀ : ℝ), 0 < b₀ →
    (∀ w : Config q → ℂ, IsLocalizedSolution mol L w →
      MemLp (fun y => Real.exp (b₀ * quarticNorm y) • w y) 2 volume) →
    (∃ (N : ℕ) (u : Fin N → Config q → ℂ), (∀ j, IsLocalizedSolution mol L (u j)) ∧
      ∀ w, IsLocalizedSolution mol L w → ∃ c : Fin N → ℂ, w =ᵐ[volume] fun y => ∑ j, c j * u j y) ∧
    ∀ d' d'', 0 ≤ d' → d' < d'' → d'' < b₀ → ∃ C : NNReal, ∀ (v lv : Config q → ℂ) dv,
      HasH2Laplacian v dv lv →
      MemLp (fun y => Real.exp (d'' * quarticNorm y) • v y) 2 volume →
      (∀ w, IsLocalizedSolution mol L w → ∫ y, inner ℂ (w y) (v y) = 0) →
      eLpNorm (fun y => Real.exp (d' * quarticNorm y) • v y) 2 volume ≤
        C * eLpNorm (fun y => Real.exp (d'' * quarticNorm y) • mol.shifted L v lv y) 2 volume

/-! ## The expansion on a cone -/

/-- **Expansion on a cone.** The solutions `uᵢ` of a system on a cone have an expansion that solves
the system order by order. If an electron that stays is never at `p`, or if `uᵢ` is even or odd
under a permutation of the electrons that stay, then the same holds for the coefficients. If the
expansions of lower grade vanish, then the expansion of `uᵢ` begins at the order zero, and its first
coefficient is free of logarithms and is a localized solution for the electrons that stay. The
expansions vanish up to some grade in the directions of an open cone exactly if the solutions up to
this grade decay faster there. A linear relation between the solutions, with factors that are
homogeneous in the electrons that leave, is a relation between the expansions. -/
def ConeExpansion : Prop :=
  ∀ (mol : Molecule) (n m q : ℕ) (e : Division n m q) (D L : ℝ) (𝒞 : Set (Config m)) (ι : Type)
    (grade : ι → ℕ) (lower : ι → Finset ι) (S : ι → ι → ℕ → Config m → Config q → ℂ)
    (u : ι → Config n → ℂ), IsConeSystem mol e D L 𝒞 grade lower S u →
    ∃ F : ι → ℕ → LogCoefficient m q, (∀ i s, (F i s).IsRegular 𝒞) ∧
      SolvesFormally mol q D L 𝒞 grade lower S F ∧
      (∀ i j p, VanishesWhen (e (.inr j)) p (u i) → ∀ s t, VanishesWhen j p ((F i s).space t)) ∧
      (∀ i (π : Equiv.Perm (Fin q)) (ε : ℂ),
        (∀ᵐ x, u i (e.join (e.leaving x) (permute π (e.staying x))) = ε * u i x) →
        ∀ s t, ∀ᵐ y, (F i s).space t (permute π y) = ε * (F i s).space t y) ∧
      (∀ i, (∀ i', grade i' < grade i → ∀ s, (F i' s).IsZeroOn 𝒞) →
        (∀ s < grade i, (F i s).IsZeroOn 𝒞) ∧
        ∀ X ∈ 𝒞, IsLocalizedSolution mol L ((F i (grade i)).value 0 X) ∧
          ∀ l, (F i (grade i)).value l X = (F i (grade i)).value 0 X) ∧
      (∀ 𝒞' ⊆ 𝒞, IsDirectionCone 𝒞' → ∀ N : ℕ,
        ((∀ i, grade i ≤ N → ∀ s, (F i s).IsZeroOn 𝒞') ↔
          ∀ i, grade i ≤ N → HasFasterDecay e D 𝒞' (u i))) ∧
      RespectsRelations e (tagExponent mol q D) 𝒞 grade u F

/-! ## Formal solutions -/

/-- **One electron stays.** Then the expansion of a localized eigenvector with a zero at the origin
gives a formal solution of the electrons that leave, which are at least two. -/
def GroupFromOne : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (n m : ℕ) (E D : ℝ) (Ψ : Spins n → Config n → ℂ)
    (e : Division n m 1) (𝒞 : Set (Config m)),
    2 ≤ m → IsLocalizedEigenvector mol E Ψ → VanishesAt 0 Ψ → IsEscape Ψ e D 𝒞 →
    ∃ b < 0, HasGroupSolution mol b

/-- **Two electrons stay.** Then the expansion of a localized eigenvector with a zero at the origin
gives a formal solution of a single electron, the next one that leaves. -/
def SingleFromTwo : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (n m : ℕ) (E D : ℝ) (Ψ : Spins n → Config n → ℂ)
    (e : Division n m 2) (𝒞 : Set (Config m)),
    IsLocalizedEigenvector mol E Ψ → VanishesAt 0 Ψ → IsEscape Ψ e D 𝒞 →
    ∃ b < 0, HasSingleSolution mol b

end MolecularGround
