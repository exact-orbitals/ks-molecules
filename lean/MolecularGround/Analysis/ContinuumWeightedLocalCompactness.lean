module

public import MolecularGround.Analysis.ContinuumWeightedInteriorIntegral
public import MolecularGround.Analysis.LocalElliptic
public import MolecularGround.Statements.Shared

open MeasureTheory Filter Set Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

/-- A fixed positive smooth multiplier which turns the inverse-radius
weighted local energy bound into an ordinary global H¹ bound. -/
def continuumLocalCompactWeight (x : R3) : ℝ := (1+‖x‖^2)⁻¹

theorem continuumLocalCompactWeight_pos (x : R3) : 0<continuumLocalCompactWeight x := by
  unfold continuumLocalCompactWeight
  positivity

theorem continuumLocalCompactWeight_contDiff : ContDiff ℝ ∞ continuumLocalCompactWeight := by
  unfold continuumLocalCompactWeight
  exact (contDiff_const.add (contDiff_id.norm_sq ℝ)).inv (fun x => by positivity)

theorem continuumLocalCompactWeight_deriv (x : R3) (i : Fin 3) :
    partialDeriv i continuumLocalCompactWeight x = -2*x i/(1+‖x‖^2)^2 := by
  have h0 : (1+‖x‖^2)≠0 := by positivity
  have h1 := ((hasFDerivAt_id x).norm_sq).const_add 1
  have hh := (hasDerivAt_inv h0).comp_hasFDerivAt x h1
  change HasFDerivAt continuumLocalCompactWeight _ x at hh
  unfold partialDeriv
  rw [hh.fderiv]
  simp [smul_apply,EuclideanSpace.inner_single_right]
  ring

theorem continuumLocalCompactWeight_bounds (x : R3) (i : Fin 3) :
    continuumLocalCompactWeight x≤1 ∧
      ‖x‖*continuumLocalCompactWeight x^2≤1 ∧
      |partialDeriv i continuumLocalCompactWeight x|≤2*continuumLocalCompactWeight x ∧
      ‖x‖*(partialDeriv i continuumLocalCompactWeight x)^2≤4 := by
  let r := ‖x‖
  let A := 1+r^2
  have hr : 0≤r := norm_nonneg x
  have hA : 1≤A := by unfold A; linarith [sq_nonneg r]
  have hAp : 0<A := by linarith
  have hrA : r≤A := by unfold A; nlinarith [sq_nonneg (r-1/2)]
  have ha : continuumLocalCompactWeight x=A⁻¹ := rfl
  have ha1 : A⁻¹≤1 := inv_le_one_of_one_le₀ hA
  have har : r*A⁻¹^2≤1 := by
    have hn : r≤A^2 := by nlinarith [mul_nonneg (show 0≤A by linarith) (show 0≤A-1 by linarith)]
    rw [inv_pow,← div_eq_mul_inv]
    exact (div_le_one (sq_pos_of_pos hAp)).2 hn
  have hd : |partialDeriv i continuumLocalCompactWeight x|≤2*A⁻¹ := by
    rw [continuumLocalCompactWeight_deriv,abs_div,abs_mul]
    rw [show |(-2:ℝ)|=2 by norm_num,show |(1+‖x‖^2)^2|=(1+‖x‖^2)^2 from abs_of_nonneg (sq_nonneg _)]
    have hx := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at hx
    change 2*|x i|/A^2≤2*A⁻¹
    apply (div_le_iff₀ (sq_pos_of_pos hAp)).2
    have he : 2*A⁻¹*A^2=2*A := by field_simp
    rw [he]
    linarith
  have hds := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs,mul_pow] at hds
  have hds' := mul_le_mul_of_nonneg_left hds hr
  rw [ha]
  refine ⟨ha1,har,hd,?_⟩
  nlinarith only [har,hds']

theorem continuumLocalCompactWeight_isBoundedSmooth : IsBoundedSmooth continuumLocalCompactWeight := by
  refine ⟨continuumLocalCompactWeight_contDiff,⟨1,?_⟩,⟨2,?_⟩⟩
  · intro x
    rw [abs_of_nonneg (continuumLocalCompactWeight_pos x).le]
    exact (continuumLocalCompactWeight_bounds x 0).1
  · intro i x
    have h := continuumLocalCompactWeight_bounds x i
    exact h.2.2.1.trans (by linarith [h.1])

/-- Uniform global H¹ bound for the fixed positive localization, from the
zero-energy weighted mass norm and the usual Cartesian kinetic norm. -/
theorem continuumLocalCompact_weighted_gradient_bounds
    (f : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (h : HasH1Gradient f g) (B : ℝ)
    (hB : 0≤B)
    (hMass : (∫ x,‖f x‖^2/‖x‖)≤B)
    (hMassI : Integrable (fun x => ‖f x‖^2/‖x‖))
    (hGrad : ∀ i, (∫ x,‖g i x‖^2)≤B) :
    let a := continuumLocalCompactWeight
    (∫ x,‖a x • f x‖^2)≤B ∧
      ∀ i, (∫ x,‖mulGradient a f g i x‖^2)≤10*B := by
  intro a
  have ha := continuumLocalCompactWeight_isBoundedSmooth
  have hprod := h.mul ha
  have hv : (∫ x,‖a x • f x‖^2)≤∫ x,‖f x‖^2/‖x‖ := by
    apply integral_mono_ae (hprod.memLp.integrable_norm_pow two_ne_zero) hMassI
    filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
    have hx0 : x≠0 := by simpa using hx
    have hr : 0<‖x‖ := norm_pos_iff.2 hx0
    have hh := (continuumLocalCompactWeight_bounds x 0).2.1
    rw [norm_smul,Real.norm_of_nonneg (continuumLocalCompactWeight_pos x).le,mul_pow]
    apply (le_div_iff₀ hr).2
    change a x^2*‖f x‖^2*‖x‖≤_
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖f x‖)]
  refine ⟨hv.trans hMass,?_⟩
  intro i
  have hGradI := (h.memLp_gradient i).integrable_norm_pow two_ne_zero
  have hG : (∫ x,‖mulGradient a f g i x‖^2)≤
      ∫ x,2*‖g i x‖^2+8*(‖f x‖^2/‖x‖) := by
    apply integral_mono_ae ((hprod.memLp_gradient i).integrable_norm_pow two_ne_zero)
      ((hGradI.const_mul 2).add (hMassI.const_mul 8))
    filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
    have hx0 : x≠0 := by simpa using hx
    have hr : 0<‖x‖ := norm_pos_iff.2 hx0
    have hh := continuumLocalCompactWeight_bounds x i
    have hsum := norm_add_le (a x • g i x) (partialDeriv i a x • f x)
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    unfold mulGradient
    have hA : ‖a x • g i x‖^2≤‖g i x‖^2 := by
      rw [norm_smul,Real.norm_of_nonneg (continuumLocalCompactWeight_pos x).le,mul_pow]
      have hp : (a x)^2≤1 := (pow_le_pow_left₀ (continuumLocalCompactWeight_pos x).le hh.1 2).trans_eq (by norm_num)
      change a x^2*‖g i x‖^2≤‖g i x‖^2
      exact mul_le_of_le_one_left (sq_nonneg _) hp
    have hF : ‖partialDeriv i a x • f x‖^2≤4*(‖f x‖^2/‖x‖) := by
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      have hp := mul_le_mul_of_nonneg_right hh.2.2.2 (sq_nonneg ‖f x‖)
      have he : 4*(‖f x‖^2/‖x‖)=4*‖f x‖^2/‖x‖ := by ring
      rw [he]
      exact (le_div_iff₀ hr).2 (by nlinarith only [hp])
    change ‖a x • g i x+partialDeriv i a x • f x‖^2≤2*‖g i x‖^2+8*(‖f x‖^2/‖x‖)
    nlinarith only [hpow,hA,hF,sq_nonneg (‖a x • g i x‖-‖partialDeriv i a x • f x‖)]
  have hGI : (∫ x,2*‖g i x‖^2+8*(‖f x‖^2/‖x‖))=
      2*(∫ x,‖g i x‖^2)+8*(∫ x,‖f x‖^2/‖x‖) := by
    rw [integral_add (hGradI.const_mul 2) (hMassI.const_mul 8),integral_const_mul,integral_const_mul]
  exact hG.trans (by rw [hGI];linarith [hGrad i,hMass])

end MolecularGround

namespace MolecularGround

end MolecularGround
