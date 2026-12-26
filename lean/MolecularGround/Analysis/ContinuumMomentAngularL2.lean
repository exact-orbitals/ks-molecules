module
public import MolecularGround.Analysis.ContinuumMomentAE
open MeasureTheory Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMomentAngular_slice_memLp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (R : ℝ) (w : α×ℝ→ℂ)
    (hw : MemLp w 2 (μ.prod (volume.restrict (Ioi R)))) :
    ∀ᵐ a ∂μ,MemLp (fun r=>w (a,r)) 2 (volume.restrict (Ioi R)) := by
  have hA := hw.aestronglyMeasurable.prodMk_left
  have hI := (hw.integrable_norm_pow two_ne_zero).prod_right_ae
  filter_upwards [hA,hI] with a ha hi
  exact (memLp_two_iff_integrable_sq_norm ha).2 hi

theorem continuumMomentInversePower_memLp (θ : ℝ → ℝ) (hθ : Continuous θ)
    (R : ℝ) (hR : 0<R) (m : ℕ) (hm : 0 < m) :
    MemLp (fun r => ((continuumMomentRay θ r)^m)⁻¹) 2 (volume.restrict (Ioi R)) := by
  have hM : AEStronglyMeasurable (fun r => ((continuumMomentRay θ r)^m)⁻¹) (volume.restrict (Ioi R)) :=
    ((continuumMomentRay_continuous θ hθ).measurable.pow_const m).inv.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hM).2
  have h := integrableOn_Ioi_rpow_of_lt (a:=-(2*(m:ℝ))) (by exact_mod_cast (show -(2*(m:ℤ)) < -1 by omega)) hR
  apply h.congr_fun _ measurableSet_Ioi
  intro r hr
  have hrp := hR.trans hr
  have hN : ‖continuumMomentRay θ r‖=r := by
    unfold continuumMomentRay
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hrp.le,Complex.norm_exp_ofReal_mul_I,mul_one]
  simp only [norm_inv,norm_pow,hN]
  rw [Real.rpow_neg hrp.le,show 2*(m:ℝ)=(↑(m*2):ℝ) by push_cast;ring,Real.rpow_natCast,pow_mul,inv_pow]

theorem continuumMomentAngular_kernel_integrable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (θ : ℝ → ℝ) (hθ : Continuous θ)
    (R : ℝ) (hR : 0<R) (w : α×ℝ→ℂ) (hw : MemLp w 2 (μ.prod (volume.restrict (Ioi R))))
    (m : ℕ) (hm : 0 < m) :
    Integrable (fun p : α×ℝ=>w p/(continuumMomentRay θ p.2)^m) (μ.prod (volume.restrict (Ioi R))) := by
  have hI := (continuumMomentInversePower_memLp θ hθ R hR m hm).comp_snd μ
  have hp : MemLp (fun p : α×ℝ=>w p*((continuumMomentRay θ p.2)^m)⁻¹) 1 (μ.prod (volume.restrict (Ioi R))) := hw.mul hI
  simpa only [div_eq_mul_inv] using (memLp_one_iff_integrable.mp hp)

end MolecularGround
