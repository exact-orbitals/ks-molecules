module
public import MolecularGround.Analysis.ContinuumSobolevPhase
public import MolecularGround.Analysis.ContinuumPhysicalH1
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem continuumSmoothMultiplier_exists (a b : R3→ℝ)
    (ha : IsBoundedSmooth a) (hb : IsBoundedSmooth b) :
    ∃ P : ContinuumPhysicalH1 →L[ℂ] ContinuumPhysicalH1,
      ∀ v, continuumPhysicalH1Jet none (P v)=ᵐ[volume] fun x=>
        ((a x:ℂ)+Complex.I*(b x:ℂ))*continuumPhysicalH1Jet none v x := by
  obtain ⟨A,hA⟩ := ha.bounded
  obtain ⟨B,hB⟩ := hb.bounded
  obtain ⟨Ca,hCa⟩ := ha.bounded_deriv
  obtain ⟨Cb,hCb⟩ := hb.bounded_deriv
  let C := max 1 (max (A+B) (Ca+Cb))
  have hC : 0≤C := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  have hbound (x : R3) : ‖(a x:ℂ)+Complex.I*(b x:ℂ)‖≤C := by
    have hh := norm_add_le (a x:ℂ) (Complex.I*(b x:ℂ))
    rw [Complex.norm_real,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hh
    exact hh.trans ((add_le_add (hA x) (hB x)).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hderiv (i : Fin 3) (x : R3) : ‖((partialDeriv i a x:ℝ):ℂ)+Complex.I*((partialDeriv i b x:ℝ):ℂ)‖≤C := by
    have hh := norm_add_le ((partialDeriv i a x:ℝ):ℂ) (Complex.I*((partialDeriv i b x:ℝ):ℂ))
    rw [Complex.norm_real,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hh
    exact hh.trans ((add_le_add (hCa i x) (hCb i x)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  unfold ContinuumPhysicalH1 continuumPhysicalH1Jet
  obtain ⟨P,_,hP,_⟩ := continuum_exists_sobolevMultiplier a b ha hb C hC hbound hderiv
  refine ⟨P,fun v=>?_⟩
  exact hP v

end MolecularGround
