module
public import MolecularGround.Analysis.OneElectronSourceWeight
public import MolecularGround.Analysis.PairPolynomialWeight
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- A polynomially bounded multiplier costs any prescribed positive part
of a one-electron weight, uniformly in the function being multiplied. -/
theorem HasWeight.polynomial_mul {u a : R3→ℂ} {t ε K : ℝ} {p : ℕ}
    (hu : HasWeight (t+ε) u) (hε : 0<ε) (hK : 0≤K)
    (ha : AEStronglyMeasurable a volume)
    (hpoly : ∀ y, ‖a y‖≤K*(1+‖y‖)^p) :
    HasWeight t (fun y=>a y*u y) := by
  obtain ⟨B,hB,hP⟩ := ExteriorWeight.polynomial_two_lengths_le_exp p hε
  have hw : Continuous (fun y : R3=>Real.exp (t*‖y‖)) :=
    Real.continuous_exp.comp (continuous_norm.const_mul t)
  have hwt : Continuous (fun y : R3=>Real.exp (-(t+ε)*‖y‖)) :=
    Real.continuous_exp.comp (continuous_norm.const_mul (-(t+ε)))
  have hum : AEStronglyMeasurable u volume := by
    have hh := hwt.aestronglyMeasurable.smul hu.aestronglyMeasurable
    apply hh.congr
    filter_upwards with y
    change Real.exp (-(t+ε)*‖y‖) • (Real.exp ((t+ε)*‖y‖) • u y)=u y
    rw [smul_smul,←Real.exp_add,show -(t+ε)*‖y‖+(t+ε)*‖y‖=0 by ring,Real.exp_zero,one_smul]
  unfold HasWeight at hu ⊢
  refine (hu.const_smul (K*B)).mono
    (hw.aestronglyMeasurable.smul (ha.mul hum)) (ae_of_all _ fun y=>?_)
  have h1 : ‖a y‖≤(K*B)*Real.exp (ε*‖y‖) := by
    calc
      _ ≤ K*(1+‖y‖)^p := hpoly y
      _ ≤ K*(B*Real.exp (ε*‖y‖)) := mul_le_mul_of_nonneg_left
        (by simpa using hP ‖y‖ 0 (norm_nonneg _) le_rfl) hK
      _ = _ := by ring
  have he : Real.exp (t*‖y‖)*Real.exp (ε*‖y‖) = Real.exp ((t+ε)*‖y‖) := by
    rw [←Real.exp_add]; congr 1; ring
  simp only [Pi.smul_apply,norm_smul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hK hB.le),
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (t*‖y‖)*((K*B)*Real.exp (ε*‖y‖)*‖u y‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (Real.exp_pos _).le
    _ = (K*B)*(Real.exp (t*‖y‖)*Real.exp (ε*‖y‖))*‖u y‖ := by ring
    _ = _ := by rw [he,abs_of_nonneg hK,abs_of_pos hB]; ring

end MolecularGround
