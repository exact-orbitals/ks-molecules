module

public import MolecularGround.Analysis.ContinuumPlateauCoefficient
public import MolecularGround.Analysis.QuantitativeAnalyticRegularity

/-! Local analytic continuation of a solution on a plateau of the contour. The potential on the
rotated ray is holomorphic in a complex ball, so the solution is analytic there, with a bound by
its `L²` norm. -/

open MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal

@[expose] public noncomputable section
namespace MolecularGround

theorem continuumPlateau_local_holomorphic :
    ∃ c C : ℝ, 0<c ∧ c≤1/16 ∧ 0<C ∧
      ∀ (mol : Molecule) (y₀ : R3) (s α : ℝ) (E : ℂ),
      0<s → 0<‖y₀‖ → s≤‖y₀‖/16 →
      (∀ a,4*‖mol.position a‖+1+s≤‖y₀‖) →
      2*(3*(∑ a, mol.charge a)/‖y₀‖+‖E‖)≤1/s^2 →
      ∀ (u l : R3→ℂ),
      MemLp u 2 (volume.restrict (ball y₀ s)) →
      MemLp l 2 (volume.restrict (ball y₀ s)) →
      Set.EqOn l (fun x => 2*Complex.exp ((2*α:ℂ)*Complex.I)*
        (mol.continuumRadialPotential (‖x‖⁻¹ • x) ((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))-E)*u x)
        (ball y₀ s) →
      HasWeakLaplacianIn (ball y₀ s) u l →
      ∃ F : ContinuumComplexR3→ℂ,
        AnalyticOnNhd ℂ F (ball (continuumRealEmbed y₀) (c*s)) ∧
        (∀ᵐ x, x∈ball y₀ (c*s) → u x=F (continuumRealEmbed x)) ∧
        ∀ y∈ball (continuumRealEmbed y₀) (c*s), ‖F y‖≤
          C*s^(-(3:ℝ)/2)*l2NormOn (ball y₀ s) u := by
  obtain ⟨c,C,hc,hc16,hC,hreg⟩ := exists_quantitative_holomorphic_solution (ι:=Fin 3)
  refine ⟨c,C,hc,hc16,hC,fun mol y₀ s α E hs hy₀ hsR hR hsmall u l hu hl heq hw => ?_⟩
  let W := mol.continuumPlateauCoefficient y₀ α E
  have hemb (x : R3) : realEmbed x=continuumRealEmbed x := rfl
  have hR₀ (a) : 4*‖mol.position a‖+1≤‖y₀‖ := by linarith [hR a]
  have hWa : AnalyticOnNhd ℂ W (ball (realEmbed y₀) s) := by
    intro z hz
    have hh : ‖z-continuumRealEmbed y₀‖≤‖y₀‖/16 := by
      rw [← hemb]
      exact (lt_of_lt_of_le (by simpa [mem_ball,dist_eq_norm] using hz) hsR).le
    exact mol.continuumPlateauCoefficient_analytic y₀ α E z hR₀ hh
  have hWn (z : ContinuumComplexR3) (hz : z∈ball (realEmbed y₀) s) : ‖W z‖≤1/s^2 := by
    have hh : ‖z-continuumRealEmbed y₀‖≤‖y₀‖/16 := by
      rw [← hemb]
      exact (lt_of_lt_of_le (by simpa [mem_ball,dist_eq_norm] using hz) hsR).le
    exact (mol.continuumPlateauCoefficient_bound y₀ α E z hR₀ hh).trans hsmall
  have hEq : Set.EqOn l (fun x => W (realEmbed x)*u x) (ball y₀ s) := by
    intro x hx
    have hx' : ∀ a,4*‖mol.position a‖+1≤‖x‖ := by
      intro a
      have hd := norm_sub_le y₀ x
      have hdist : ‖y₀-x‖<s := by simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hx
      have ht := norm_add_le (y₀-x) x
      rw [sub_add_cancel] at ht
      linarith [hR a]
    rw [heq hx]
    change _ = mol.continuumPlateauCoefficient y₀ α E (continuumRealEmbed x)*u x
    rw [mol.continuumPlateauCoefficient_real y₀ x α E hy₀ hx']
  obtain ⟨F,hF,hreal,hbound⟩ := hreg y₀ s hs u l W hu hl hWa hWn hEq hw
  refine ⟨F,?_,?_,?_⟩
  · simpa only [hemb] using hF
  · simpa only [hemb] using hreal
  · intro y hy
    have hh := hbound y (by simpa only [hemb] using hy)
    simpa using hh

end MolecularGround
