module

public import MolecularGround.Analysis.ContinuumMolecularResolvent

/-! L² multiplication by a bounded measurable complex coefficient.
This gives the basic bounded operator used to assemble contour forms
from physical Cartesian Sobolev component embeddings. -/

open MeasureTheory Filter
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

section Multiplier

variable (a : R3 → ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : Measurable a)
  (hbound : ∀ x, ‖a x‖ ≤ C)

include ha hbound

theorem continuum_multiplier_memLp (f : ContinuumL2) :
    MemLp (fun x => a x*f x) 2 volume := by
  apply (Lp.memLp f).of_le_mul (c:=C) (ha.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
  exact Eventually.of_forall (fun x => by
    change ‖a x * f x‖ ≤ C * ‖f x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))

def continuum_multiplier_linear : ContinuumL2 →ₗ[ℂ] ContinuumL2 where
  toFun f := (continuum_multiplier_memLp a C ha hbound f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(continuum_multiplier_memLp a C ha hbound (f+g)).coeFn_toLp,
      (continuum_multiplier_memLp a C ha hbound f).coeFn_toLp,
      (continuum_multiplier_memLp a C ha hbound g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((continuum_multiplier_memLp a C ha hbound f).toLp _)
        ((continuum_multiplier_memLp a C ha hbound g).toLp _)] with x hfg hf hg hadd hadd'
    rw [hfg,hadd']
    simp only [Pi.add_apply]
    rw [hf,hg]
    change a x*((f+g : ContinuumL2) x)=a x*f x+a x*g x
    change (f+g : ContinuumL2) x=f x+g x at hadd
    rw [hadd,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(continuum_multiplier_memLp a C ha hbound (c • f)).coeFn_toLp,
      (continuum_multiplier_memLp a C ha hbound f).coeFn_toLp,
      Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((continuum_multiplier_memLp a C ha hbound f).toLp _)]
      with x hcf hf hsmul hsmul'
    simp only [RingHom.id_apply]
    rw [hcf,hsmul']
    simp only [Pi.smul_apply]
    rw [hf]
    change a x*((c • f : ContinuumL2) x)=c*(a x*f x)
    change (c • f : ContinuumL2) x=c*f x at hsmul
    rw [hsmul]
    ring

include hC in
theorem continuum_multiplier_linear_bound (f : ContinuumL2) :
    ‖continuum_multiplier_linear a C ha hbound f‖ ≤ C*‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  have hEq := eLpNorm_congr_ae (p:=2) (continuum_multiplier_memLp a C ha hbound f).coeFn_toLp
  change (eLpNorm ((continuum_multiplier_memLp a C ha hbound f).toLp _) 2 volume).toReal ≤ _
  rw [hEq]
  have h : eLpNorm (fun x => a x*f x) 2 volume ≤ ENNReal.ofReal C*eLpNorm f 2 volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (ha.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
    exact Eventually.of_forall (fun x => by
      change ‖a x*f x‖ ≤ C*‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))
  have htop : ENNReal.ofReal C*eLpNorm f 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne
  have hh := ENNReal.toReal_mono htop h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] at hh

include hC
/-- The L² bounded multiplier operator. -/
def continuumBoundedMultiplier : ContinuumL2 →L[ℂ] ContinuumL2 :=
  (continuum_multiplier_linear a C ha hbound).mkContinuous C
    (continuum_multiplier_linear_bound a C hC ha hbound)

theorem continuumBoundedMultiplier_norm :
    ‖continuumBoundedMultiplier a C hC ha hbound‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

theorem continuumBoundedMultiplier_ae (f : ContinuumL2) :
    (continuumBoundedMultiplier a C hC ha hbound f : R3 → ℂ) =ᵐ[volume] fun x => a x*f x :=
  (continuum_multiplier_memLp a C ha hbound f).coeFn_toLp

end Multiplier

end MolecularGround
