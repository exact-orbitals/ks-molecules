module

public import MolecularGround.Analysis.ContinuumBoundedMultiplier

open MeasureTheory Filter Set
open scoped Topology ENNReal

@[expose] public noncomputable section
namespace MolecularGround

/-- A pointwise uniform first-order estimate lifts directly to the exact
operator norm estimate, without an L∞ representative or choice issue. -/
theorem continuumMultiplier_affine_remainder (a b d : R3→ℂ) (A B D C : ℝ)
    (hA : 0≤A) (hB : 0≤B) (hD : 0≤D) (hC : 0≤C)
    (ha : Measurable a) (hb : Measurable b) (hd : Measurable d)
    (haB : ∀ x,‖a x‖≤A) (hbB : ∀ x,‖b x‖≤B) (hdB : ∀ x,‖d x‖≤D) (z : ℂ)
    (hR : ∀ x,‖a x-b x-z*d x‖≤C) :
    ‖continuumBoundedMultiplier a A hA ha haB-continuumBoundedMultiplier b B hB hb hbB-
      z • continuumBoundedMultiplier d D hD hd hdB‖≤C := by
  let M := continuumBoundedMultiplier (fun x => a x-b x-z*d x) C hC ((ha.sub hb).sub (measurable_const.mul hd)) hR
  have he : continuumBoundedMultiplier a A hA ha haB-continuumBoundedMultiplier b B hB hb hbB-
      z • continuumBoundedMultiplier d D hD hd hdB=M := by
    ext f : 1
    apply Lp.ext
    let A' := continuumBoundedMultiplier a A hA ha haB f
    let B' := continuumBoundedMultiplier b B hB hb hbB f
    let D' := continuumBoundedMultiplier d D hD hd hdB f
    filter_upwards [continuumBoundedMultiplier_ae a A hA ha haB f,continuumBoundedMultiplier_ae b B hB hb hbB f,
      continuumBoundedMultiplier_ae d D hD hd hdB f,continuumBoundedMultiplier_ae _ C hC ((ha.sub hb).sub (measurable_const.mul hd)) hR f,
      Lp.coeFn_sub A' B',Lp.coeFn_smul z D',Lp.coeFn_sub (A'-B') (z • D')] with x hx hy hd' hr hs hm hs'
    change ((A'-B'-z • D'):ContinuumL2) x=M f x
    rw [hs',Pi.sub_apply,hs,Pi.sub_apply,hm,Pi.smul_apply]
    change continuumBoundedMultiplier a A hA ha haB f x-continuumBoundedMultiplier b B hB hb hbB f x-
      z*continuumBoundedMultiplier d D hD hd hdB f x=continuumBoundedMultiplier (fun x => a x-b x-z*d x) C hC ((ha.sub hb).sub (measurable_const.mul hd)) hR f x
    change continuumBoundedMultiplier (fun x => a x-b x-z*d x) C hC ((ha.sub hb).sub (measurable_const.mul hd)) hR f x=(a x-b x-z*d x)*f x at hr
    rw [hx,hy,hd',hr]
    ring
  rw [he]
  exact continuumBoundedMultiplier_norm _ _ _ _ _

end MolecularGround
