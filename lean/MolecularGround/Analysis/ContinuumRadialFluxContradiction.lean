module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Filter Set
open scoped Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- A nondecreasing radial flux rF with integrable F cannot be positive
at any exterior radius. Fournais–Skibsted, Sec. 2, specialized scalar step. -/
theorem continuumRadialFlux_nonpos (F : ℝ → ℝ) (R : ℝ) (hR : 0<R)
    (hI : IntegrableOn F (Ioi R)) (hMono : MonotoneOn (fun r => r*F r) (Ioi R)) :
    ∀ r∈Ioi R,F r≤0 := by
  intro r hr
  by_contra! hp
  let c := r*F r
  have hrp := hR.trans hr
  have hc : 0<c := mul_pos hrp hp
  have hI' : IntegrableOn F (Ioi r) := hI.mono_set (Ioi_subset_Ioi hr.le)
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi r) := by
    apply (hI'.const_mul c⁻¹).mono' measurable_inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htR : t∈Ioi R := hr.trans ht
    have htp := hrp.trans ht
    have hh : c≤t*F t := hMono hr htR ht.le
    have hf : 0≤F t := nonneg_of_mul_nonneg_right (hc.le.trans hh) htp
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 htp.le)]
    have h0 : 1/t≤F t/c := (div_le_div_iff₀ htp hc).2 (by simpa [mul_comm] using hh)
    simpa [one_div,div_eq_mul_inv,mul_comm] using h0
  exact not_integrableOn_Ioi_inv hi

/-- Nonnegative integrable mass cannot make A/r strictly increase on a
whole exterior tail after it is positive at one radius. -/
theorem continuumRadialMass_deriv_nonpos (A : ℝ → ℝ) (R : ℝ) (hR : 0<R)
    (hA : ∀ r∈Ioi R,0≤A r) (hI : IntegrableOn A (Ioi R))
    (hD : DifferentiableOn ℝ (fun r => A r/r) (Ioi R)) :
    ∃ r∈Ioi R,deriv (fun t => A t/t) r≤0 := by
  by_contra! h
  have hm : StrictMonoOn (fun r => A r/r) (Ioi R) := strictMonoOn_of_deriv_pos (convex_Ioi R)
    hD.continuousOn (fun y hy => h y (by simpa [interior_Ioi] using hy))
  let r := R+1
  let t := R+2
  have hr : r∈Ioi R := by change R<r;dsimp [r];linarith
  have ht : t∈Ioi R := by change R<t;dsimp [t];linarith
  have hrt : r<t := by dsimp [r,t];linarith
  have hp : 0<A t/t := (div_nonneg (hA r hr) (hR.trans hr).le).trans_lt (hm hr ht hrt)
  let c := A t/t
  have hI' : IntegrableOn A (Ioi t) := hI.mono_set (Ioi_subset_Ioi ht.le)
  have hConst : IntegrableOn (fun _ : ℝ => c*t) (Ioi t) := by
    apply hI'.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : u∈Ioi R := ht.trans hu
    have hmu := (hm ht hu' hu).le
    have htpos := hR.trans ht
    have hupos := hR.trans hu'
    have h1 : c*u≤A u := (le_div_iff₀ hupos).1 hmu
    have h2 := mul_le_mul_of_nonneg_left hu.le hp.le
    rw [Real.norm_of_nonneg (mul_nonneg hp.le htpos.le)]
    exact h2.trans h1
  have hct : c*t≠0 := mul_ne_zero hp.ne' (hR.trans ht).ne'
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioi t) := by
    have hh := hConst.const_mul (c*t)⁻¹
    have he : (c*t)⁻¹*(c*t)=1 := inv_mul_cancel₀ hct
    change IntegrableOn (fun _ : ℝ => (c*t)⁻¹*(c*t)) (Ioi t) at hh
    rwa [he] at hh
  have hrpow : IntegrableOn (fun x : ℝ => x^(0:ℝ)) (Ioi t) := by simpa using hi
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (by norm_num : (-1:ℝ)≤0) hrpow

end MolecularGround
