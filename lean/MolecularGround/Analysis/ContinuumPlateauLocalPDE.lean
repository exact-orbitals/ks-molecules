module
public import MolecularGround.Analysis.ContinuumComplexPDE
public import MolecularGround.Analysis.ContinuumPlateauWeakOperator
open MeasureTheory Set Filter Metric
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumPlateau_local_pde :
    ∃ c C : ℝ, 0<c ∧ c≤1/16 ∧ 0<C ∧
      ∀ (mol : Molecule) (y : R3) (s α : ℝ) (E : ℂ),
      0<s → 0<‖y‖ → s≤‖y‖/16 →
      (∀ a,4*‖mol.position a‖+1+s≤‖y‖) →
      2*(3*(∑ a, mol.charge a)/‖y‖+‖E‖)≤1/s^2 →
      ∀ (u l : R3→ℂ),
      MemLp u 2 (volume.restrict (ball y s)) →
      MemLp l 2 (volume.restrict (ball y s)) →
      EqOn l (fun x=>mol.continuumPlateauRealCoefficient α E x*u x) (ball y s) →
      HasWeakLaplacianIn (ball y s) u l →
      ∃ F : ContinuumComplexR3→ℂ,
        AnalyticOnNhd ℂ F (ball (realEmbed y) (c*s)) ∧
        EqOn (continuumComplexLaplacian F) (fun z=>mol.continuumPlateauCoefficient y α E z*F z)
          (ball (realEmbed y) (c*s)) ∧
        (∀ᵐ x, x∈ball y (c*s) → u x=F (realEmbed x)) ∧
        ∀ z∈ball (realEmbed y) (c*s), ‖F z‖≤C*s^(-(3:ℝ)/2)*l2NormOn (ball y s) u := by
  obtain ⟨c,C,hc,hc16,hC,hlocal⟩ := continuumPlateau_local_holomorphic
  refine ⟨c,C,hc,hc16,hC,fun mol y s α E hs hy hsY hN hsmall u l hu hl heq hw=>?_⟩
  obtain ⟨F,hF,hFa,hFb⟩ := hlocal mol y s α E hs hy hsY hN hsmall u l hu hl heq hw
  have hsub : ball y (c*s)⊆ball y s := ball_subset_ball (by nlinarith)
  have hP : HasWeakLaplacianIn (ball y (c*s)) u l := fun η hη hηs=>hw η hη (hηs.trans hsub)
  have hW : AnalyticOnNhd ℂ (mol.continuumPlateauCoefficient y α E) (ball (realEmbed y) (c*s)) := by
    intro z hz
    apply mol.continuumPlateauCoefficient_analytic
    · intro a; linarith [hN a]
    · have hdist : ‖z-realEmbed y‖<c*s := by simpa [mem_ball,dist_eq_norm] using hz
      change ‖z-realEmbed y‖≤‖y‖/16
      nlinarith
  have hEq : EqOn l (fun x=>mol.continuumPlateauCoefficient y α E (realEmbed x)*u x) (ball y (c*s)) := by
    intro x hx
    have hR : ∀ a,4*‖mol.position a‖+1≤‖x‖ := by
      intro a
      have hd : ‖y-x‖<s := by simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hsub hx
      have h := norm_add_le (y-x) x
      rw [sub_add_cancel] at h
      linarith [hN a]
    rw [heq (hsub hx)]
    change _ = mol.continuumPlateauCoefficient y α E (continuumRealEmbed x)*u x
    rw [mol.continuumPlateauCoefficient_real y x α E hy hR]
    rfl
  have hFa' : ∀ᵐ x, x∈ball y (c*s)→u x=F (realEmbed x) := hFa
  refine ⟨F,hF,continuumHolomorphicPDE_of_weak_ball u l _ F y (c*s) (mul_pos hc hs)
    (hu.mono_measure (Measure.restrict_mono hsub le_rfl)) (hl.mono_measure (Measure.restrict_mono hsub le_rfl))
    hW hF hEq hP hFa',hFa',hFb⟩

end MolecularGround
