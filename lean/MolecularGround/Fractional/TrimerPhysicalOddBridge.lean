module

public import MolecularGround.Fractional.TrimerCylinderSeparation
public import MolecularGround.Fractional.TrimerPhysicalOddRatio
public import MolecularGround.Fractional.TrimerMirrorIon
public import MolecularGround.Fractional.TrimerReferenceCarrier
public import MolecularGround.Fractional.TrimerCenteredFrame

/-! The odd carrier on the side of the selected crossing, with the same infinitesimal gauge. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D : ℝ} (g : EquilateralTrimer D)

lemma contact_density_mirror {n : ℕ} (s : State g.molecule (n+1))
    (hs : ∀ σ, ∀ᵐ y, s.ψ σ (g.reflectConfig y) = s.ψ σ y) :
    contactSectorVectorDensity s ∘ g.reflect =ᵐ[volume] contactSectorVectorDensity s := by
  have hm := g.oneBodyMirror_measurePreserving
  have hi := contactSectorVectorDensity_integrable s
  refine (hm.integrable_comp_of_integrable hi).ae_eq_of_forall_setIntegral_eq _ _ hi fun A hA _ => ?_
  have ha : g.reflect ⁻¹' (g.reflect ⁻¹' A) = A := by ext x;simp [g.reflect_involutive]
  have hiA := hm.setIntegral_preimage_emb g.oneBodyMirror.toHomeomorph.measurableEmbedding
    (contactSectorVectorDensity s) (g.reflect ⁻¹' A)
  rw [ha] at hiA
  simp only [Function.comp_apply]
  rw [hiA,setIntegral_contactSectorVectorDensity _ (hA.preimage hm.measurable),
    setIntegral_contactSectorVectorDensity _ hA]
  unfold State.electronsIn
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hme : MeasurableEmbedding (g.reflectConfig (n := n+1)) :=
    MeasurableEmbedding.of_measurable_inverse g.reflectConfig_mp.measurable
      (by rw [show range (g.reflectConfig (n := n+1)) = univ from Set.range_eq_univ.mpr (fun x => ⟨_,g.reflectConfig_involutive x⟩)];exact MeasurableSet.univ)
      g.reflectConfig_mp.measurable g.reflectConfig_involutive
  conv_rhs => rw [← g.reflectConfig_mp.integral_comp hme]
  apply integral_congr_ae
  filter_upwards [hs σ] with y hy
  rw [hy]
  congr 1

theorem PhysicalPair.mirror_density {g : EquilateralTrimer D} (P : PhysicalPair g)
    (h : P.IonMirror) (t : ℝ) : P.density t ∘ g.reflect =ᵐ[volume] P.density t := by
  filter_upwards [contact_density_mirror g P.neutral P.hn.2.2.1,
    contact_density_mirror g P.ion h] with x hn hi
  simp only [Function.comp_apply,PhysicalPair.density] at *
  rw [hn,hi]

def orientedPair : EquilateralTrimer D where
  position := g.position ∘ Equiv.swap 1 2
  injective := g.injective.comp (Equiv.swap 1 2).injective
  equilateral := fun _ _ h => g.equilateral _ _ ((Equiv.swap 1 2).injective.ne h)

lemma orientedPair_reflect : (orientedPair g).reflect = g.reflect := by
  funext x
  let a := g.position 2 - g.position 1
  have h : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr g.mirrorAxis_ne_zero
  change x - (2 * ⟪x-g.position 2,g.position 1 - g.position 2⟫_ℝ /
    ‖g.position 1 - g.position 2‖^2 - 1) • (g.position 1 - g.position 2) =
      x - (2 * ⟪x-g.position 1,a⟫_ℝ / ‖a‖^2 - 1) • a
  rw [show g.position 1-g.position 2 = -a by unfold a;abel,
    show x-g.position 2 = x-g.position 1-a by unfold a;abel,inner_neg_right,inner_sub_left,
    real_inner_self_eq_norm_sq,norm_neg,smul_neg,← neg_smul]
  congr 2
  field_simp
  ring

lemma orientedPair_half (hg : g.position = EquilateralTrimer.centeredVertices D) (hd : 0 < D) :
    (orientedPair g).positiveMirrorHalf = {x | 0 < x 1} := by
  ext x
  change 0 < ⟪x-g.position 2,g.position 1-g.position 2⟫_ℝ - ‖g.position 1-g.position 2‖^2 / 2 ↔ 0 < x 1
  rw [← dist_eq_norm,g.equilateral 1 2 (by decide),hg,PiLp.inner_apply,Fin.sum_univ_three]
  simp [EquilateralTrimer.centeredVertices]
  constructor <;> intro h <;> nlinarith

lemma orientedPair_range :
    range (orientedPair g).molecule.position = range g.molecule.position := by
  change range (g.position ∘ Equiv.swap 1 2) = range g.position
  simp

lemma orientedPair_potential :
    (orientedPair g).molecule.potential = g.molecule.potential := by
  funext x
  exact Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2) (fun i => (1:ℝ)/dist x (g.position i))

lemma orientedPair_separation {ρ : R3 → ℝ} {ds : Fin 3 → R3 → ℝ}
    (h : BridgeEnergySeparation g ρ ds) :
    BridgeEnergySeparation (orientedPair g) ρ ds := by
  obtain ⟨a,b,hab,hu,hl⟩ := h.bounds
  refine ⟨a,b,hab,hu,?_⟩
  rw [orientedPair_reflect]
  exact hl


open ReciprocalCrossing

def rightHalf : Set R3 := {x | 0 < x 1} ∩ (range g.molecule.position)ᶜ

def PhysicalOddCarrier {g : EquilateralTrimer D} (P : PhysicalPair g) (t : ℝ) : Prop :=
  ∃ (r H v : R3 → ℝ) (C : ℝ),
    r =ᵐ[volume] P.density t ∧ PositiveRegularDensity (3-t) r ∧
    ContDiffOn ℝ ∞ r (range g.molecule.position)ᶜ ∧
    InInfinitesimalClass v ∧ IsRegularPotential g.molecule v ∧ 0 < C ∧
    ContDiffOn ℝ ∞ H (rightHalf g) ∧ (∀ x ∈ rightHalf g, Δ H x = 2 * v x * H x) ∧
    ContDiffOn ℝ ∞ (fun x => H x / √(r x)) (rightHalf g) ∧
    (∀ x ∈ rightHalf g, 0 < H x ∧ H x ≤ C * √(r x)) ∧
    ∀ᵐ x, x ∈ rightHalf g → gaugeDrift (fun y => √(r y)) (fun y => H y / √(r y)) x ≤ 0

theorem eventually_physical_odd_carrier :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1/200000 ∧ ∀ᶠ D : ℝ in atTop,
      ∀ (g : EquilateralTrimer D), g.position = EquilateralTrimer.centeredVertices D →
      ∀ (P : PhysicalPair g), P.IonMirror → ∀ (t : ℝ), 0 < t → t ≤ t₀ →
      ∀ (w : R3 → ℝ), InInfinitesimalClass w → Represents (3-t) w (P.density t) →
        PhysicalOddCarrier P t := by
  obtain ⟨t₀,ht₀,hsmall,hb⟩ := eventually_physical_bridge_separation
  refine ⟨t₀,ht₀,hsmall,?_⟩
  filter_upwards [hb,PhysicalPair.eventually_mixture,eventually_ge_atTop (1 : ℝ)]
    with D hb hm hd g hg P hP t ht ht' w hw hrep
  have hSize (i : Fin 3) : ‖g.position i‖ ≤ D := by
    rw [hg]
    have hSq := (centeredVertex_geometry D i).2
    exact (sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans hd)).1 (by nlinarith [sq_nonneg D])
  have hlt : t < 1 := by linarith
  obtain ⟨Γ,_,ground,density,_⟩ := hm g P t ht.le hlt.le
  have heven := P.mirror_density hP t
  obtain ⟨r,v,X,T,d,F,ε,hre,hr,hEq,hinv,_,hclass,hveven,hvUpper⟩ :=
    g.exists_even_real_zeroGauge_physical_inverse ht hlt ground density heven hw hrep
  have hN : 0 < 3 - t := by linarith
  have hCharge : totalCharge g.molecule = 3 := by
    change (∑ _i : Fin 3, (1 : ℝ)) = 3
    norm_num
  have hZ : 3 - t ≤ totalCharge g.molecule := by rw [hCharge]; linarith
  have hformal := zeroGivesFormalSolution_iff_actualTwoStay.mpr
    (twoStayGivesFormalSolution_of_singleFromTwo
      (singleFromTwo_of_pairZero
        (noCompleteEscapeAtPairZero_of_noCompleteEscape noCompleteEscape_verified)))
  obtain ⟨r₁, hre₁, hρ, hLip, hSmooth, l, hl, hlb⟩ :=
    FockEnsemble.exists_regularPhysicalDensity_representative hN hZ
      noZeroInSmallCases_of_variationalEnergy
      (descent_of_noCompleteEscape noCompleteEscape_verified) hformal
      noFormalSolution_verified ground density
  have hrr : r₁ = r := (hρ.continuous.ae_eq_iff_eq volume hr.continuous).mp (hre₁.trans hre.symm)
  subst r₁
  obtain ⟨ds,hds⟩ := hr.root_gradient
  have hbridge := orientedPair_separation g (hb g hSize P t ht.le ht' r ds hre hr.continuous
    (fun x => (hr.positive x).le) hds)
  have hrE : r ∘ (orientedPair g).reflect =ᵐ[volume] r := by
    rw [orientedPair_reflect]
    have h : r ∘ g.reflect =ᵐ[volume] P.density t ∘ g.reflect :=
      g.oneBodyMirror_measurePreserving.quasiMeasurePreserving.ae hre
    exact h.trans (heven.trans hre.symm)
  have hvE : v ∘ (orientedPair g).reflect =ᵐ[volume] v := by rw [orientedPair_reflect];exact hveven
  have h := (orientedPair g).exists_classical_odd_ratio_of_bridge hEq hinv hr hLip
    (by rw [orientedPair_range];exact hSmooth) hl (by rw [orientedPair_potential];exact hlb)
    (by linarith) (by linarith) hrE hvE hvUpper hds hbridge
  rw [orientedPair_half g hg (by linarith),orientedPair_range] at h
  obtain ⟨H,v',C,hC,hv',hreg,hH,hHE,hRatio,hBounds,hDrift⟩ := h
  have hclass' : InInfinitesimalClass v' :=
    inInfinitesimalClass_of_ae_add_const hclass (c := 0) (by simpa using hv')
  have hreg' : IsRegularPotential g.molecule v' := by
    obtain ⟨ha,hb⟩ := hreg
    rw [orientedPair_potential] at ha
    rw [orientedPair_range] at hb
    exact ⟨ha,hb⟩
  refine ⟨r,H,v',C,hre,hr,hSmooth,hclass',hreg',hC,hH,hHE,hRatio,?_,hDrift⟩
  intro x hx
  obtain ⟨hp,hu⟩ := hBounds x hx
  have hs := Real.sqrt_pos.mpr (hr.positive x)
  exact ⟨by simpa using (lt_div_iff₀ hs).mp hp,(div_le_iff₀ hs).mp hu⟩

end MolecularGround.Fractional.Trimer
