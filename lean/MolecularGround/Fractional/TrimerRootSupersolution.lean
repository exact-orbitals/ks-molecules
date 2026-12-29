module

public import MolecularGround.Fractional.FractionalPotentialRegularity
import all MolecularGround.Fractional.TrimerTaggedReduction

/-! The square root of the neutral density is a supersolution for the
occupied real inverse potential at zero energy. -/

open Set MeasureTheory
open scoped ContDiff Laplacian InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

theorem root_laplacian_ge_of_inverse
    {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
    {F : Finset ℕ} {ε : ℕ → ℝ} {g : ℕ → Fin 3 → R3 → ℝ} {mol : Molecule}
    (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    (hρ : PositiveRegularDensity N ρ)
    (hSmooth : ContDiffOn ℝ ∞ ρ (range mol.position)ᶜ)
    {l : R3 → ℝ} (hl : IsWeakLaplacian ρ l)
    (hlb : IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ x)) :
    ∀ᵐ x ∂(volume : Measure R3), x ∈ (range mol.position)ᶜ →
      2 * v x * √(ρ x) ≤ Δ (fun y => √(ρ y)) x := by
  classical
  let Ω : Set R3 := (range mol.position)ᶜ
  let s : R3 → ℝ := fun x => √(ρ x)
  have hΩ : IsOpen Ω := (finite_range mol.position).isClosed.isOpen_compl
  have hsmooth : ContDiffOn ℝ ∞ s Ω :=
    hSmooth.sqrt fun x _ => (hρ.positive x).ne'
  obtain ⟨ds, hds⟩ := hρ.root_gradient
  obtain ⟨e, u, du, _, hv, _, _⟩ :=
    h.exists_unitSolution hρ.continuous hρ.positive hρ.mass_pos hds hl hlb
  let D := occupiedEnergyOperator F ε e
  have hs1 : IsLocalH1 univ s ds :=
    .of_hasH1Gradient hds (.of_continuousOn hρ.continuous.sqrt.continuousOn)
  have hgrad := (hs1.mono_set (subset_univ Ω)).weak.ae_eq_partialDeriv hΩ
    (fun a => ((hs1.gradient a).mono_exponent one_le_two).mono_set (subset_univ Ω)) hsmooth
  have hL := hl.ae_eq_sum_partialDeriv hΩ hSmooth
  have hsq : ρ = fun x => s x • s x := funext fun x => by
    change ρ x = √(ρ x) * √(ρ x)
    exact (Real.mul_self_sqrt (hρ.positive x).le).symm
  filter_upwards [hv, ae_all_iff.2 hgrad, hL] with x hx hdx hlx hxΩ
  have hpos : 0 < s x := Real.sqrt_pos.2 (hρ.positive x)
  have hE : ⟪D (u x), u x⟫_ℝ ≤ 0 := by
    rw [inner_occupiedEnergyOperator]
    exact Finset.sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg
      ((h.energy i (by rw [(h.filled i).1 hi]; norm_num)).1) (mul_self_nonneg _)
  have hlap : l x = 2 * s x * Δ s x + 2 * ∑ a, ds a x ^ 2 := by
    rw [hlx hxΩ, ← laplacian_sum_at (hSmooth.contDiffAt (hΩ.mem_nhds hxΩ)),
      congrArg (fun f : R3 → ℝ => Δ f x) hsq, laplacian_smul_on hΩ hxΩ hsmooth hsmooth]
    simp only [smul_eq_mul, ← hdx _ hxΩ, pow_two]
    ring
  have hmass : ρ x = s x * s x := congrFun hsq x
  have hk : 0 ≤ ρ x * ∑ a, ‖du a x‖ ^ 2 :=
    mul_nonneg (hρ.positive x).le (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have hupper : v x * ρ x ≤ s x * Δ s x / 2 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (hρ.positive x).le hE]
  apply (mul_le_mul_iff_right₀ hpos).1
  rw [hmass] at hupper
  nlinarith
