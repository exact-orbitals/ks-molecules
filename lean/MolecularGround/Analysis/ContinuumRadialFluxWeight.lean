module

public import MolecularGround.Analysis.ContinuumRadialFluxClose
public import MolecularGround.Analysis.QuantitativeInteriorCutoff

open Set

@[expose] public noncomputable section
namespace MolecularGround

def continuumRadialFluxWeight (a r : ℝ) : ℝ := a/(r*Real.sqrt r)

theorem continuumRadialFluxWeight_deriv (a r : ℝ) (hr : 0<r) :
    deriv (continuumRadialFluxWeight a) r= -(3/2)*continuumRadialFluxWeight a r/r := by
  have hs := (hasDerivAt_id r).mul (Real.hasDerivAt_sqrt hr.ne')
  have hh := (hasDerivAt_const r a).div hs (mul_ne_zero hr.ne' (Real.sqrt_pos.2 hr).ne')
  change HasDerivAt (continuumRadialFluxWeight a) _ r at hh
  rw [hh.deriv]
  unfold continuumRadialFluxWeight
  simp only [Pi.mul_apply,id_eq,zero_mul,one_mul,zero_sub]
  field_simp [hr.ne',(Real.sqrt_pos.2 hr).ne']
  rw [Real.sq_sqrt hr.le]
  ring

theorem continuumRadialFluxWeight_differentiableAt (a r : ℝ) (hr : 0<r) :
    DifferentiableAt ℝ (continuumRadialFluxWeight a) r := by
  unfold continuumRadialFluxWeight
  exact ((hasDerivAt_const r a).div ((hasDerivAt_id r).mul (Real.hasDerivAt_sqrt hr.ne'))
    (mul_ne_zero hr.ne' (Real.sqrt_pos.2 hr).ne')).differentiableAt

theorem continuumRadialFluxWeight_majorant (a R C : ℝ) (ha : 0<a) :
    ∃ R₂ : ℝ,R≤R₂ ∧ ∀ r≥R₂,C/r^2≤continuumRadialFluxWeight a r := by
  let t : ℝ := max C 0 / a
  let R₂ : ℝ := |R| + 1 + t^2
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨R₂,?_,fun r hr => ?_⟩
  · unfold R₂
    linarith [le_abs_self R,sq_nonneg t]
  have hR₂ : |R| + 1 + t^2 ≤ r := hr
  have hr1 : 1 ≤ r := by linarith [abs_nonneg R,sq_nonneg t]
  have hrp : 0<r := by linarith
  have hs : 0<Real.sqrt r := Real.sqrt_pos.2 hrp
  have hC : max C 0/a≤Real.sqrt r := by
    change t ≤ Real.sqrt r
    exact (Real.le_sqrt ht hrp.le).2 (by linarith [abs_nonneg R])
  have hCa : C≤a*Real.sqrt r := (le_max_left _ _).trans (by
    have h := (div_le_iff₀ ha).1 hC
    simpa [mul_comm] using h)
  unfold continuumRadialFluxWeight
  apply (div_le_div_iff₀ (sq_pos_of_pos hrp) (mul_pos hrp hs)).2
  have h := mul_le_mul_of_nonneg_right hCa (show 0≤r*Real.sqrt r by positivity)
  have he : a*Real.sqrt r*(r*Real.sqrt r)=a*r^2 := by
    calc
      _ = a*r*(Real.sqrt r)^2 := by ring
      _ = a*r^2 := by rw [Real.sq_sqrt hrp.le];ring
  rw [he] at h
  exact h

/-- Explicit weight choices make the second flux derivative nonnegative
for every m, using only the Cauchy overlap inequality. -/
theorem continuumRadialPowerFlux_nonneg (w : ContinuumRadialFluxData) (c r m : ℝ)
    (hc : 0<c) (hr : 1≤r) (hm : 0 ≤ m)
    (hA : 0≤w.A r) (hB : 0≤w.Bm m r)
    (hD : |w.D r+m*w.A r/r|≤Real.sqrt (w.A r)*Real.sqrt (w.Bm m r))
    (hVirial : -w.P r-r*w.Q r/2≥c*w.A r/r) :
    let a := min c 1/4
    let g := continuumRadialFluxWeight a
    0≤(2*m+1)*w.Bm m r-r*g r*(w.D r+m*w.A r/r)-w.P r-r*w.Q r/2-(g r+r*deriv g r/2)*w.A r := by
  intro a g
  have hrp : 0<r := by linarith
  have hs : 0<Real.sqrt r := Real.sqrt_pos.2 hrp
  have hs1 : 1≤Real.sqrt r := (Real.le_sqrt (by norm_num) hrp.le).2 (by simpa using hr)
  have ha : 0<a := div_pos (lt_min hc (by norm_num)) (by norm_num)
  have ha1 : a≤1/4 := by unfold a;linarith [min_le_right c 1]
  have hac : a≤c/4 := by unfold a;linarith [min_le_left c 1]
  have hg : 0≤g r := by unfold g continuumRadialFluxWeight;positivity
  have hGa : g r≤a/r := by
    unfold g continuumRadialFluxWeight
    exact div_le_div_of_nonneg_left ha.le hrp (by nlinarith [mul_le_mul_of_nonneg_left hs1 hrp.le])
  have hGder : g r+r*deriv g r/2=g r/4 := by
    unfold g at *
    rw [continuumRadialFluxWeight_deriv _ _ hrp]
    field_simp
    ring
  have hrg : r*g r=a/Real.sqrt r := by unfold g continuumRadialFluxWeight;field_simp
  have hcross₁ : r*g r*(w.D r+m*w.A r/r)≤a/Real.sqrt r*(Real.sqrt (w.A r)*Real.sqrt (w.Bm m r)) := by
    rw [hrg]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hD) (by positivity)
  have hcross₂ : a/Real.sqrt r*(Real.sqrt (w.A r)*Real.sqrt (w.Bm m r))≤w.Bm m r/2+a^2*w.A r/(2*r) := by
    have h := sq_nonneg (Real.sqrt (w.Bm m r)-a/Real.sqrt r*Real.sqrt (w.A r))
    rw [sub_sq,mul_pow,div_pow,Real.sq_sqrt hB,Real.sq_sqrt hA,Real.sq_sqrt hrp.le] at h
    have he : w.Bm m r - 2 * Real.sqrt (w.Bm m r) * (a / Real.sqrt r * Real.sqrt (w.A r)) + a^2/r*w.A r =
        2*(w.Bm m r/2+a^2*w.A r/(2*r)-a/Real.sqrt r*(Real.sqrt (w.A r)*Real.sqrt (w.Bm m r))) := by ring
    rw [he] at h
    linarith only [h]
  have hA2 : a^2≤c/16 := by nlinarith [mul_le_mul_of_nonneg_left ha1 ha.le]
  have hcross := hcross₁.trans hcross₂
  have hGa2 : (g r/4)*w.A r≤c*w.A r/(16*r) := by
    have h := mul_le_mul_of_nonneg_right hGa (show 0≤w.A r/4 by positivity)
    have h' := mul_le_mul_of_nonneg_right hac (show 0≤w.A r/(4*r) by positivity)
    calc
      g r / 4 * w.A r = g r * (w.A r / 4) := by ring
      _ ≤ a / r * (w.A r / 4) := h
      _ = a * (w.A r / (4*r)) := by ring
      _ ≤ c / 4 * (w.A r / (4*r)) := h'
      _ = c * w.A r / (16*r) := by ring
  have hA2' := mul_le_mul_of_nonneg_right hA2 (show 0≤w.A r/(2*r) by positivity)
  have hA2'' : a^2*w.A r/(2*r) ≤ c*w.A r/(32*r) := by
    calc
      _ = a^2*(w.A r/(2*r)) := by ring
      _ ≤ c/16*(w.A r/(2*r)) := hA2'
      _ = _ := by ring
  have hCA : 0≤c*w.A r/r := by positivity
  rw [hGder]
  have hA2''' := hcross.trans (add_le_add_right hA2'' _)
  rw [show c*w.A r/(32*r) = (c*w.A r/r)/32 by ring] at hA2'''
  rw [show c*w.A r/(16*r) = (c*w.A r/r)/16 by ring] at hGa2
  rw [show (2*m+1)*w.Bm m r = 2*(m*w.Bm m r)+w.Bm m r by ring]
  linarith only [hA2''',hVirial,hGa2,mul_nonneg hm hB,hCA,hB]

end MolecularGround
