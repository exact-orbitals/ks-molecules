module

public import MolecularGround.Fractional.TrimerMirrorIon

public import MolecularGround.Fractional.TrimerMatchingComparison
public import MolecularGround.Fractional.TrimerMatchingPhase
public import MolecularGround.Fractional.TrimerPhysicalTaggedDirectional
public import MolecularGround.Fractional.TrimerSignedEvenReference

/-! Actual physical pair with the oriented vacancy approximation on the entire band. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace Laplacian ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer AtomicTrial AtomicProfile

theorem eventually_matching_data (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D),
      (∀ i, ‖g.position i‖ ≤ D) → ∀ (P : PhysicalPair g) {K : ℝ} (T : AtomicTrial (D/8) K),
      Accurate T A → ∀ (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)
      (F : R3 → TaggedSpace 2), Continuous F → F =ᵐ[volume] taggedFiber P.neutral →
      MatchingData g P T v hv F A C := by
  obtain ⟨C,δ,hC,hδ,h⟩ := eventually_physicalTaggedDirectional A
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop (4/δ))] with D h hD hl g hg P K T hT v hv F hc hf
  have hd (x) (hx : x ∈ matchingBand g) : 4/δ < siteDistance g x := by linarith [hx.1]
  have hp (x) (hx : x ∈ matchingBand g) : 0 < siteDistance g x :=
    (by positivity : 0 < 4/δ).trans (hd x hx)
  obtain ⟨F',u,l,G,hc',hf',hu,he,hh,hW⟩ := h g P T v hv hT (matchingBand g)
    (matchingBand_compact g hg) hp
  rw [Measure.eq_of_ae_eq (hf'.trans hf.symm) hc' hc] at he
  refine ⟨u,l,G,hh,hu,fun _ hx => he hx,?_⟩
  filter_upwards [hW] with x hx hi
  have hm := matchingInterior_subset g hi
  apply hx hm (hm.2.trans (pow_le_pow_right₀ hD (by decide)))
  rw [div_le_iff₀ (hp x hm),mul_comm]
  exact ((div_lt_iff₀ hδ).mp (hd x hm)).le

theorem eventually_oriented_mirror_matching :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D),
      (∀ i, ‖g.position i‖ ≤ D) →
      ∃ (P : PhysicalPair g) (F : R3 → TaggedSpace 2) (u : Fin 3 → TaggedSpace 2) (a : ℝ),
        P.IonMirror ∧ Continuous F ∧ F =ᵐ[volume] taggedFiber P.neutral ∧ Orthonormal ℝ u ∧
        a ∈ Icc (1/2 : ℝ) 1 ∧
        (∀ i, sameIonTaggedProjection P.ion (u i) = -a * evenSiteCoefficient i) ∧
        ∀ x ∈ matchingBand g, ‖F x - ∑ i, (shiftedSite g P.neutralRate x i / √π) • u i‖ ≤
          B * taggedCorrection g P.neutralRate x := by
  obtain ⟨K,A,_,hA,hT⟩ := eventually_accurate
  obtain ⟨C,hC,hData⟩ := eventually_matching_data A
  obtain ⟨B,hB,hcmp⟩ := eventually_matching_compare hA hC
  refine ⟨B,hB,?_⟩
  filter_upwards [hT,hData,hcmp,eventually_mirrorCyclicPair,eventually_even_contraction A,
    eventually_ge_atTop 1] with D hT hD hcmp hp hco h₁ g hg
  obtain ⟨T,hT⟩ := hT
  obtain ⟨P,hp,hn,hm⟩ := hp g
  obtain ⟨ρ,hρ,hc,_⟩ := neutralSmoothDensityData P.hn.1
  obtain ⟨F,hF,hf,_⟩ := neutralPhysicalTaggedFiber_continuous P.hn.1 hρ hc
  obtain ⟨v,hv,hphase,he⟩ := hcmp g hg P T hT F hF hf
  specialize he (hD g hg P T hT v hv F hF hf)
  obtain ⟨Q,U,hq,hr,hu,hu',hw⟩ := P.orient_matching T v hv hphase F hF hf
  obtain ⟨a,ha,hb,hco⟩ := hco P T hp hn hT
  refine ⟨Q,U,T.vacancyFiber g evenAssignmentAmplitude evenAssignmentAmplitude_norm,a,
    ?_,hu,hu',T.vacancyFiber_orthonormal g _ _ (by linarith),⟨ha,hb⟩,?_,?_⟩
  · simpa only [PhysicalPair.IonMirror, hq] using hm
  · rw [hq]
    exact hco
  · intro x hx
    change ‖U x - T.matchingVector g evenAssignmentAmplitude evenAssignmentAmplitude_norm
      Q.neutralRate x‖ ≤ _
    rw [hw,hr]
    exact he x hx

theorem eventually_oriented_matching :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D),
      (∀ i, ‖g.position i‖ ≤ D) →
      ∃ (P : PhysicalPair g) (F : R3 → TaggedSpace 2) (u : Fin 3 → TaggedSpace 2) (a : ℝ),
        Continuous F ∧ F =ᵐ[volume] taggedFiber P.neutral ∧ Orthonormal ℝ u ∧
        a ∈ Icc (1/2 : ℝ) 1 ∧
        (∀ i, sameIonTaggedProjection P.ion (u i) = -a * evenSiteCoefficient i) ∧
        ∀ x ∈ matchingBand g, ‖F x - ∑ i, (shiftedSite g P.neutralRate x i / √π) • u i‖ ≤
          B * taggedCorrection g P.neutralRate x := by
  obtain ⟨B,hB,h⟩ := eventually_oriented_mirror_matching
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with D h g hg
  obtain ⟨P,F,u,a,_,hRest⟩ := h g hg
  exact ⟨P,F,u,a,hRest⟩

end MolecularGround.Fractional.ReciprocalCrossing
