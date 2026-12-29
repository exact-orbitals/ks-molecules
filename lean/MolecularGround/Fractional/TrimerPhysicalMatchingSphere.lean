module

public import MolecularGround.Fractional.TrimerPhysicalMatching
import all MolecularGround.Fractional.TrimerSignedTaggedTrace

/-! The physical same-ion signed matching trace with a uniform vanishing relative error. -/

open Filter MeasureTheory Real Set Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

lemma matchingSphere_estimate {D κ : ℝ} (hD : 16 ≤ D) (g : EquilateralTrimer D)
    (hg : ∀ i, ‖g.position i‖ ≤ D) {x : R3} (hx : ‖x‖ = D * √D) :
    x ∈ matchingBand g ∧ taggedCorrection g κ x ≤
      (2/log D + 2/√D) * siteSum g κ x := by
  have hD₀ : 0 < D := by linarith
  have h4 : 4 ≤ √D := (le_sqrt (by norm_num) hD₀.le).mpr (by norm_num;exact hD)
  have h2 : √D+1 ≤ D := by nlinarith [sq_sqrt hD₀.le]
  obtain ⟨hl,hr⟩ := siteDistance_radius g hg x
  have hd : log D + 1/2 ≤ siteDistance g x := by
    nlinarith [log_le_sub_one_of_pos hD₀]
  have hp := log_pos (by linarith : 1 < D)
  refine ⟨⟨hd,by nlinarith⟩,?_⟩
  rw [siteSum_eq_shifted,taggedCorrection,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : 0 < dist x (g.position i) := by
    rw [dist_eq_norm_sub];linarith [siteDistance_le g x i]
  have hu : dist x (g.position i) ≤ 2 * D * √D := by
    rw [dist_eq_norm_sub]
    nlinarith [norm_sub_le x (g.position i),hg i]
  have he : 1/D^2 * dist x (g.position i) ≤ 2/√D := by
    apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1/D^2)).trans_eq
    field_simp
    rw [sq_sqrt hD₀.le]
  apply mul_le_mul_of_nonneg_right _ (radialSiteWeight_pos hi).le
  unfold nearestCorrection
  linarith [show 0 ≤ 1/dist x (g.position i) by positivity]

lemma sameIonTaggedProjection_ae {D : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)
    {F : R3 → TaggedSpace 2} (hF : F =ᵐ[volume] taggedFiber P.neutral) :
    sameIonTaggedProjection P.ion ∘ F =ᵐ[volume] fun x =>
      (projectedUpGround (oneLeaves (0 : Fin 3)) P.neutral P.ion (oneConfig x)).re := by
  filter_upwards [hF,ae_all_iff.2 (ionComponent_apply_tagged_ae P.ion P.neutral)] with x hx hp
  rw [Function.comp_apply,hx]
  simp only [sameIonTaggedProjection,sum_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,hp,projectedUpGround,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,Finset.mul_sum,upJoined]

theorem eventually_physicalMirrorMatchingSphere :
    ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ D, 0 ≤ δ D) ∧
      ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D, (∀ i, ‖g.position i‖ ≤ D) →
      ∃ (P : PhysicalPair g) (b : R3 → ℝ) (a : ℝ), P.IonMirror ∧ Continuous b ∧
        (b =ᵐ[volume] fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
          P.neutral P.ion (oneConfig x)).re) ∧ a ∈ Icc (1/(2*√π)) 1 ∧
        ∀ x : R3, ‖x‖ = D * √D →
          |b x + ∑ i, (a * evenSiteCoefficient i) *
            radialSiteWeight P.neutralRate (P.neutralRate⁻¹-1) ‖x-g.position i‖| ≤
              δ D * siteSum g P.neutralRate x := by
  obtain ⟨B,hB,hh⟩ := eventually_oriented_mirror_matching
  let ε := fun D : ℝ => B * (2/log D + 2/√D)
  have he : Tendsto ε atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using
      (((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_log_atTop).add
        ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_sqrt_atTop)).const_mul B
  refine ⟨fun D => 4*|ε D|,by simpa using he.abs.const_mul 4,fun D => by positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop 16] with D h hD g hg
  obtain ⟨P,F,u,a,hm,hc,hf,_,ha,hp,hT⟩ := h g hg
  let b := sameIonTaggedProjection P.ion ∘ F
  refine ⟨P,b,a/√π,hm,(sameIonTaggedProjection P.ion).continuous.comp hc,
    sameIonTaggedProjection_ae P hf,⟨?_,?_⟩,?_⟩
  · rw [← div_div]
    exact div_le_div_of_nonneg_right ha.1 (sqrt_nonneg _)
  · exact (div_le_self (by linarith [ha.1]) (one_le_sqrt.mpr (by linarith [pi_gt_three]))).trans ha.2
  have htrace (x : R3) (hx : ‖x‖ = D*√D) :
      ‖F x - ∑ i, (shiftedSite g P.neutralRate x i / √π) • u i‖ ≤
        |ε D| * siteSum g P.neutralRate x := by
    obtain ⟨hm,hb⟩ := matchingSphere_estimate (κ := P.neutralRate) hD g hg hx
    apply (hT x hm).trans
    apply (mul_le_mul_of_nonneg_left hb hB.le).trans
    rw [← mul_assoc]
    have hlog := log_pos (by linarith : 1 < D)
    exact mul_le_mul_of_nonneg_right (le_abs_self (ε D))
      (siteSum_nonneg g (by linarith [hm.1]))
  intro x hx
  have ht := sameIonTaggedProjection_matchingTrace P.hi.1.1 (b := b) (F := F) rfl u
    (fun i y => shiftedSite g P.neutralRate y i / √π) htrace x hx
  refine le_trans (le_of_eq (congrArg abs ?_)) ht
  rw [sub_eq_add_neg (b x),← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hp,shiftedSite,dist_eq_norm_sub]
  ring

theorem eventually_physicalMatchingSphere :
    ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ D, 0 ≤ δ D) ∧
      ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D, (∀ i, ‖g.position i‖ ≤ D) →
      ∃ (P : PhysicalPair g) (b : R3 → ℝ) (a : ℝ), Continuous b ∧
        (b =ᵐ[volume] fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
          P.neutral P.ion (oneConfig x)).re) ∧ a ∈ Icc (1/(2*√π)) 1 ∧
        ∀ x : R3, ‖x‖ = D * √D →
          |b x + ∑ i, (a * evenSiteCoefficient i) *
            radialSiteWeight P.neutralRate (P.neutralRate⁻¹-1) ‖x-g.position i‖| ≤
              δ D * siteSum g P.neutralRate x := by
  obtain ⟨δ,hδ,hδ0,h⟩ := eventually_physicalMirrorMatchingSphere
  refine ⟨δ,hδ,hδ0,?_⟩
  filter_upwards [h] with D h g hg
  obtain ⟨P,b,a,_,hRest⟩ := h g hg
  exact ⟨P,b,a,hRest⟩

end MolecularGround.Fractional.ReciprocalCrossing
