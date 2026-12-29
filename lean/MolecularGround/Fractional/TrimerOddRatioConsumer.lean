module

public import MolecularGround.Fractional.TrimerRootSupersolution
public import MolecularGround.Fractional.TrimerTaggedReduction

/-! Consumption of the same-potential odd equation in the crossing gauge. -/

open Filter MeasureTheory Set
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- A smooth positive odd carrier in the gauge of the actual physical
inverse gives the needed reciprocal density supersolution. Smoothness
of the density amplitude and the odd equation are used on the same
open patch. -/
theorem odd_ratio_supersolution_of_inverse
    {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
    {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ} {mol : Molecule}
    (h : SolvesLocalPotentialEquations ρ v X T d F ε)
    (hρ : PositiveRegularDensity N ρ)
    (hρs : ContDiffOn ℝ ∞ ρ (range mol.position)ᶜ)
    {l : R3 → ℝ} (hl : IsWeakLaplacian ρ l)
    (hlb : IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ x))
    {Ω : Set R3} (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ (range mol.position)ᶜ)
    {v' H : R3 → ℝ} (hv' : v' =ᵐ[volume] v)
    (hH : ContDiffOn ℝ ∞ H Ω) (hHP : ∀ x ∈ Ω, 0 < H x)
    (hHE : ∀ x ∈ Ω, Δ H x = 2 * v' x * H x) :
    (ContDiffOn ℝ ∞ (fun x => H x / √(ρ x)) Ω) ∧
      (∀ x ∈ Ω, 0 < H x / √(ρ x)) ∧
      ∀ᵐ x, x ∈ Ω → gaugeDrift (fun y => √(ρ y)) (fun y => H y / √(ρ y)) x ≤ 0 := by
  have hA : ContDiffOn ℝ ∞ (fun x => √(ρ x)) Ω :=
    (hρs.mono hΩsub).sqrt fun x _ => (hρ.positive x).ne'
  have hAp (x : R3) : 0 < √(ρ x) := Real.sqrt_pos.2 (hρ.positive x)
  refine ⟨hH.div hA (fun x _ => (hAp x).ne'), fun x hx => div_pos (hHP x hx) (hAp x), ?_⟩
  filter_upwards [root_laplacian_ge_of_inverse h hρ hρs hl hlb, hv'] with x hSup hVe hx
  exact oddRatio_gauge_nonpos hΩ hx hA hH (fun x _ => hAp x) (hHP x hx).le
    (by rw [show v' x = v x from hVe]; exact hSup (hΩsub hx)) (hHE x hx)

end MolecularGround.Fractional.ReciprocalCrossing
