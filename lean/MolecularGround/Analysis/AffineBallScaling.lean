module
public import MolecularGround.Analysis.UnitAnalyticInterior
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
open MeasureTheory Metric Filter Topology
open scoped ENNReal ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ballAffine (z : EuclideanSpace ℝ ι) (t : ℝ) (ht : t ≠ 0) :
    EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι :=
  (Homeomorph.smulOfNeZero t ht).trans (Homeomorph.addLeft z)

@[simp] lemma ballAffine_apply (z : EuclideanSpace ℝ ι) (t : ℝ) (ht : t ≠ 0) (x : EuclideanSpace ℝ ι) :
    ballAffine z t ht x = z+t•x := rfl

@[simp] lemma ballAffine_symm_apply (z : EuclideanSpace ℝ ι) (t : ℝ) (ht : t ≠ 0) (x : EuclideanSpace ℝ ι) :
    (ballAffine z t ht).symm x = t⁻¹ • (x-z) := by
  simp [ballAffine,Homeomorph.addLeft,sub_eq_add_neg,add_comm]

lemma ballAffine_preimage_ball (z : EuclideanSpace ℝ ι) {t : ℝ} (ht : 0 < t) :
    (ballAffine z t ht.ne') ⁻¹' ball z t = ball 0 1 := by
  ext x
  simp only [Set.mem_preimage,ballAffine_apply,mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero,
    norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  exact mul_lt_iff_lt_one_right ht

lemma ballAffine_map_volume (z : EuclideanSpace ℝ ι) {t : ℝ} (ht : t ≠ 0) :
    Measure.map (ballAffine z t ht) volume =
      ENNReal.ofReal |(t^(Fintype.card ι))⁻¹| • (volume : Measure (EuclideanSpace ℝ ι)) := by
  have he : (⇑(ballAffine z t ht)) = (fun x => z+x) ∘ (fun x => t•x) := rfl
  rw [he,← Measure.map_map (by fun_prop : Measurable (fun x : EuclideanSpace ℝ ι => z+x))
    (by fun_prop : Measurable (fun x : EuclideanSpace ℝ ι => t•x)),Measure.map_addHaar_smul volume ht,
    finrank_euclideanSpace,Measure.map_smul _ (by fun_prop), (measurePreserving_add_left volume z).map_eq]

lemma ballAffine_map_restricted (z : EuclideanSpace ℝ ι) {t : ℝ} (ht : 0 < t) :
    Measure.map (ballAffine z t ht.ne') (volume.restrict (ball 0 1)) =
      ENNReal.ofReal ((t^(Fintype.card ι))⁻¹) • (volume.restrict (ball z t)) := by
  have hmap := ballAffine_map_volume z ht.ne'
  rw [abs_of_pos (by positivity : 0 < (t^(Fintype.card ι))⁻¹)] at hmap
  let φ := ballAffine z t ht.ne'
  have hm := φ.measurableEmbedding
  ext S hS
  rw [hm.map_apply,Measure.restrict_apply (hm.measurable hS)]
  have he : φ ⁻¹' S ∩ ball 0 1 = φ ⁻¹' (S ∩ ball z t) := by
    rw [← ballAffine_preimage_ball z ht]
    rfl
  rw [he,← hm.map_apply, hmap,Measure.smul_apply,Measure.smul_apply,Measure.restrict_apply hS]

lemma ballAffine_inverse_quasi (z : EuclideanSpace ℝ ι) {t : ℝ} (ht : 0 < t) :
    QuasiMeasurePreserving (ballAffine z t ht.ne').symm volume volume := by
  have he : (⇑(ballAffine z t ht.ne').symm) =
      ballAffine ((-t⁻¹) • z) t⁻¹ (inv_ne_zero ht.ne') := by
    funext x
    simp [smul_sub,sub_eq_add_neg,add_comm]
  refine ⟨(ballAffine z t ht.ne').symm.continuous.measurable.aemeasurable,?_⟩
  rw [he,ballAffine_map_volume]
  exact Measure.smul_absolutelyContinuous

lemma ballAffine_l2Norm (z : EuclideanSpace ℝ ι) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ ι → ℂ} (hf : Continuous f) :
    l2NormOn (ball 0 1) (fun x => f (z+t•x)) =
      t^(-(Fintype.card ι:ℝ)/2) * l2NormOn (ball z t) f := by
  let φ := ballAffine z t ht.ne'
  let c := ENNReal.ofReal ((t^(Fintype.card ι))⁻¹)
  have hc : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (inv_pos.2 (pow_pos ht _))
  unfold l2NormOn
  change (eLpNorm (f ∘ φ) 2 (volume.restrict (ball 0 1))).toReal = _
  rw [← eLpNorm_map_measure hf.aestronglyMeasurable φ.continuous.measurable.aemeasurable,
    ballAffine_map_restricted z ht]
  change (eLpNorm f 2 (c • volume.restrict (ball z t))).toReal = _
  rw [eLpNorm_smul_measure_of_ne_zero hc]
  change ((c ^ ((1:ENNReal)/2).toReal)*eLpNorm f 2 (volume.restrict (ball z t))).toReal = _
  rw [ENNReal.toReal_mul]
  have hhalf : ((1:ENNReal)/2).toReal = (1/2:ℝ) := by norm_num
  rw [hhalf,← ENNReal.toReal_rpow]
  have hc' : c.toReal = (t^(Fintype.card ι))⁻¹ := ENNReal.toReal_ofReal (by positivity)
  rw [hc',Real.inv_rpow (by positivity),← Real.rpow_natCast,← Real.rpow_mul ht.le,
    ← Real.rpow_neg ht.le]
  ring_nf

lemma partialDeriv_comp_translate {f : EuclideanSpace ℝ ι → ℂ} (hf : ContDiff ℝ ∞ f)
    (z : EuclideanSpace ℝ ι) (i : ι) (x : EuclideanSpace ℝ ι) :
    partialDeriv i (fun y => f (z+y)) x = partialDeriv i f (z+x) := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ ι => z+y) (ContinuousLinearMap.id ℝ _) x := by
    exact (hasFDerivAt_id x).const_add z
  have hh := (((hf.differentiable (by simp)) (z+x)).hasFDerivAt.comp x hd).fderiv
  change fderiv ℝ (fun y => f (z+y)) x = _ at hh
  rw [partialDeriv,hh]
  simp [partialDeriv]

lemma laplacian_comp_ballAffine {f : EuclideanSpace ℝ ι → ℂ} (hf : ContDiff ℝ ∞ f)
    (z : EuclideanSpace ℝ ι) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    Δ (fun y => f (z+t•y)) x = (t^2) • (Δ f (z+t•x)) := by
  let g := fun y => f (z+y)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have hs (i : ι) : partialDeriv i (fun y => f (z+t•y)) =
      fun y => t • partialDeriv i g (t•y) := by
    funext y
    exact partialDeriv_comp_smul t g i y
  have ht : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ ι => t•y) := by
    change ContDiff ℝ ∞ ⇑(t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))
    exact ContinuousLinearMap.contDiff _
  have ha : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ ι => z+t•y) := contDiff_const.add ht
  have hsc : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ ι => f (z+t•y)) := hf.comp ha
  rw [laplacian_eq_sum_partialDeriv hsc,laplacian_eq_sum_partialDeriv hf,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs]
  have hT : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ ι => partialDeriv i g (t•y)) :=
    (contDiff_partialDeriv hg i).comp ht
  rw [partialDeriv_smul (differentiableAt_const _) (hT.differentiable (by simp) x),
    show partialDeriv i (fun _ : EuclideanSpace ℝ ι => t) x=0 by simp [partialDeriv],
    zero_smul,add_zero,partialDeriv_comp_smul]
  rw [show partialDeriv i g = fun y => partialDeriv i f (z+y) from funext (partialDeriv_comp_translate hf z i)]
  rw [partialDeriv_comp_translate (contDiff_partialDeriv hf i)]
  simp [pow_two,mul_assoc]

end MolecularGround
