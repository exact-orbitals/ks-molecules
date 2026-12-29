module

public import MolecularGround.Fractional.TrimerTrialEnergy
public import MolecularGround.Fractional.TrimerPhysicalSites
public import MolecularGround.Fractional.TrimerBridgeChord
public import MolecularGround.Fractional.TrimerBridgeOddReduction

/-! Quantitative lower bound from physical site masses and two cylinders.
The conductance and the errors on the endpoint traces are kept separate. -/

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

abbrev DiskPlane := EuclideanSpace ℝ (Fin 2)

def bridgeScale (D : ℝ) := D * Real.exp (-D) / 2

variable {D R : ℝ} {g : EquilateralTrimer D} {ρ : R3 → ℝ}
  {W : R3 → OrbitalFactorSpace} {dW : Fin 3 → R3 → OrbitalFactorSpace}

def siteBall (g : EquilateralTrimer D) (R : ℝ) (i : Fin 3) :=
  Metric.closedBall (g.position i) R

/-- Discrepancy in the physical measure on the three site balls. -/
structure SiteApprox (g : EquilateralTrimer D) (R : ℝ) (ρ : R3 → ℝ)
    (W : R3 → OrbitalFactorSpace) (v : Fin 3 → OrbitalFactorSpace) : Prop where
  unit : ∀ i, ‖v i‖ = 1
  reflect : v 1 = v 2
  errInt : ∀ i, IntegrableOn (fun x => ρ x * ‖W x - v i‖) (siteBall g R i)
  err : ∀ i, (∫ x in siteBall g R i, ρ x * ‖W x - v i‖) ≤ 1/10000

theorem SiteApprox.chord {v : Fin 3 → OrbitalFactorSpace} (h : SiteApprox g R ρ W v)
    (hD : 2*R < D) (hm : ∀ i, |(∫ x in siteBall g R i, ρ x) - 1| ≤ 1/10000)
    (hi : Integrable ρ) (hp : ∀ᵐ x, 0 ≤ ρ x) (hu : ∀ᵐ x, ‖W x‖ = 1)
    (hG : ∀ z : OrbitalFactorSpace, Integrable (fun x => ρ x * ⟪z, W x⟫_ℝ ^ 2) ∧
      (∫ x, ρ x * ⟪z, W x⟫_ℝ ^ 2) ≤ 2 * ‖z‖ ^ 2) :
    194/100 ≤ ‖v 0 - v 1‖ ^ 2 := by
  have h₁ := site_gram_le_of_integrated_frame (A := siteBall g R)
    (v 1) (h.unit 1) (fun _ => measurableSet_closedBall)
    (pairwise_disjoint_bridgeSiteBalls g hD) h.unit hu hp hi (hG _).1 (hG _).2 h.errInt
  have h₂ : ∑ i, (∫ x in siteBall g R i, ρ x) * ⟪v 1, v i⟫_ℝ ^ 2 ≥
      ∑ i, (1-1/10000) * ⟪v 1, v i⟫_ℝ ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hm i)).1])
      (sq_nonneg _)
  have h₃ := h₂.trans h₁
  rw [Fin.sum_univ_three,Fin.sum_univ_three,← h.reflect,real_inner_self_eq_norm_sq,h.unit] at h₃
  have h4 := h.err 2
  rw [← h.reflect] at h4
  have hb : ⟪v 1,v 0⟫_ℝ ^ 2 ≤ 9/10000 := by linarith [h.err 0,h.err 1]
  have ha : ⟪v 1,v 0⟫_ℝ ≤ 3/100 := by nlinarith
  rw [norm_sub_sq_real,h.unit,h.unit,real_inner_comm (v 1)]
  linarith

/-- One transverse disk with its pullback density, longitudinal derivative,
trace endpoints, and a lower bound on the longitudinal conductance. -/
structure Cylinder (D : ℝ) (ρ : R3 → ℝ) (a b : OrbitalFactorSpace) where
  disk : Set DiskPlane
  chart : DiskPlane → ℝ → R3
  deriv : DiskPlane → ℝ → OrbitalFactorSpace
  left : DiskPlane → OrbitalFactorSpace
  right : DiskPlane → OrbitalFactorSpace
  p : DiskPlane → ℝ
  pInt : IntegrableOn p disk
  pMass : 5/4 * bridgeScale D ≤ ∫ u in disk, p u
  errInt : IntegrableOn (fun u => p u * (‖left u - a‖ + ‖right u - b‖)) disk
  err : (∫ u in disk, p u * (‖left u - a‖ + ‖right u - b‖)) ≤ bridgeScale D / 1000
  energyInt : IntegrableOn (fun u => D * ∫ l in Set.Ioc (-D/4) (D/4),
    ρ (chart u l) * ‖deriv u l‖ ^ 2) disk
  slices : ∀ᵐ u ∂volume.restrict disk,
    0 ≤ p u ∧
    p u * (∫ l in Set.Ioc (-D/4) (D/4), (ρ (chart u l))⁻¹) ≤ D ∧
    (∀ᵐ l ∂volume.restrict (Set.Ioc (-D/4) (D/4)), 0 < ρ (chart u l)) ∧
    MemLp (fun l => √(ρ (chart u l)) * ‖deriv u l‖) 2
      (volume.restrict (Set.Ioc (-D/4) (D/4))) ∧
    MemLp (fun l => (√(ρ (chart u l)))⁻¹) 2 (volume.restrict (Set.Ioc (-D/4) (D/4))) ∧
    (∫ l in Set.Ioc (-D/4) (D/4), deriv u l) = right u - left u

namespace Cylinder

variable {a b : OrbitalFactorSpace} (C : Cylinder D ρ a b)

def energy : ℝ := ∫ u in C.disk, D * ∫ l in Set.Ioc (-D/4) (D/4),
  ρ (C.chart u l) * ‖C.deriv u l‖ ^ 2

private lemma trace_loss (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (s t : OrbitalFactorSpace) :
    ‖a-b‖ ^ 2 - 4*(‖s-a‖+‖t-b‖) ≤ ‖t-s‖ ^ 2 := by
  have h : ‖a-b‖ ≤ ‖s-a‖ + ‖t-b‖ + ‖t-s‖ := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub a s b
    rw [norm_sub_rev a s] at h₁
    linarith [norm_sub_le_norm_sub_add_norm_sub s t b,norm_sub_rev s t]
  have h₂ := norm_sub_le a b
  by_cases he : ‖a-b‖ ≤ ‖t-s‖
  · nlinarith [norm_nonneg (s-a),norm_nonneg (t-b),norm_nonneg (a-b)]
  nlinarith [mul_nonneg (show 0 ≤ 4-(‖a-b‖ + ‖t-s‖) by linarith)
    (show 0 ≤ ‖a-b‖-‖t-s‖ by linarith)]

theorem lower (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : 194/100 ≤ ‖a-b‖ ^ 2) (hD : 0 ≤ D) :
    12/5 * bridgeScale D ≤ C.energy := by
  have hi := C.pInt.mul_const (194/100)
  have hj := C.errInt.const_mul 4
  have h : (∫ u in C.disk, (C.p u * (194/100) -
      4 * (C.p u * (‖C.left u - a‖ + ‖C.right u - b‖)))) ≤ C.energy := by
    refine integral_mono_ae (hi.sub hj) C.energyInt ?_
    filter_upwards [C.slices] with u hu
    obtain ⟨hp,hr,hw,hE,hR,hf⟩ := hu
    have hch := weighted_bridge_chord (w := fun l => ρ (C.chart u l))
      (dU := C.deriv u) hw hE hR hf
    have he : 0 ≤ ∫ l in Set.Ioc (-D/4) (D/4), ρ (C.chart u l) * ‖C.deriv u l‖ ^ 2 :=
      integral_nonneg_of_ae (hw.mono fun _ hl => mul_nonneg hl.le (sq_nonneg _))
    have ht := mul_le_mul_of_nonneg_left
      (show 194/100 - 4 * (‖C.left u - a‖ + ‖C.right u - b‖) ≤ ‖C.right u-C.left u‖ ^ 2 from
        (sub_le_sub hc le_rfl).trans (trace_loss ha hb _ _)) hp
    linarith [mul_le_mul_of_nonneg_left hch hp,mul_le_mul_of_nonneg_left hr he]
  rw [integral_sub hi hj,integral_mul_const,integral_const_mul] at h
  have hs : 0 ≤ bridgeScale D := by unfold bridgeScale;positivity
  linarith [C.pMass,C.err]

end Cylinder


/-- The two longitudinal cylinders and their endpoint traces are needed
only for frames whose total cost is below the comparison threshold.
The final inequality accounts for disjointness and the transverse Jacobian. -/
def EvenCylinderEstimates (g : EquilateralTrimer D) (R : ℝ) (ρ : R3 → ℝ) : Prop :=
  ∀ (W : R3 → OrbitalFactorSpace) (dW : Fin 3 → R3 → OrbitalFactorSpace),
    IsLocalH1 Set.univ W dW → (∀ᵐ x, ‖W x‖ = 1) → W ∘ g.reflect =ᵐ[volume] W →
    Integrable (fun x => ρ x * ∑ i, ‖dW i x‖ ^ 2) →
    (∫ x, ρ x * ∑ i, ‖dW i x‖ ^ 2) < 24/5 * bridgeScale D →
    ∃ v : Fin 3 → OrbitalFactorSpace, SiteApprox g R ρ W v ∧
      ∃ (C₁ : Cylinder D ρ (v 0) (v 1)) (C₂ : Cylinder D ρ (v 0) (v 2)),
        C₁.energy + C₂.energy ≤ ∫ x, ρ x * ∑ i, ‖dW i x‖ ^ 2

theorem EvenCylinderEstimates.lower (h : EvenCylinderEstimates g R ρ)
    (hD : 2*R < D) (hd : 0 ≤ D) (hm : ∀ i, |(∫ x in siteBall g R i, ρ x) - 1| ≤ 1/10000)
    (hi : Integrable ρ) (hp : ∀ᵐ x, 0 ≤ ρ x)
    (hl : IsLocalH1 Set.univ W dW) (hu : ∀ᵐ x, ‖W x‖ = 1)
    (he : W ∘ g.reflect =ᵐ[volume] W)
    (hG : ∀ z : OrbitalFactorSpace, Integrable (fun x => ρ x * ⟪z, W x⟫_ℝ ^ 2) ∧
      (∫ x, ρ x * ⟪z, W x⟫_ℝ ^ 2) ≤ 2 * ‖z‖ ^ 2)
    (hI : Integrable (fun x => ρ x * ∑ i, ‖dW i x‖ ^ 2)) :
    24/5 * bridgeScale D ≤ ∫ x, ρ x * ∑ i, ‖dW i x‖ ^ 2 := by
  by_contra! hc
  obtain ⟨v,hv,C₁,C₂,hC⟩ := h W dW hl hu he hI hc
  have h₁ := hv.chord hD hm hi hp hu hG
  have h₂ : 194/100 ≤ ‖v 0 - v 2‖ ^ 2 := by rw [← hv.reflect];exact h₁
  linarith [C₁.lower (hv.unit 0) (hv.unit 1) h₁ hd,C₂.lower (hv.unit 0) (hv.unit 2) h₂ hd]

/-- The only extra estimates used here are the cost of the explicit
exponential trial and the cylinder estimates. The conclusion applies to
every nonnegative representative and its actual square-root gradient. -/
theorem PhysicalPair.eventually_bridge_separation :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D)
      (P : PhysicalPair g) (t : ℝ), 0 ≤ t → t ≤ 1/200000 →
      bridgeTrialCost g (P.density t) ≤ 4657/1000 * bridgeScale D →
      EvenCylinderEstimates g R (P.density t) →
      ∀ (ρ : R3 → ℝ) (ds : Fin 3 → R3 → ℝ), ρ =ᵐ[volume] P.density t →
        (∀ x, 0 ≤ ρ x) → HasH1Gradient (fun x => √(ρ x)) ds → BridgeEnergySeparation g ρ ds := by
  filter_upwards [PhysicalPair.eventually_sites (ε := 1/10000) (by norm_num)] with R hR
  filter_upwards [hR,PhysicalPair.eventually_trial_factor,eventually_gt_atTop (2*R),
    eventually_gt_atTop (0:ℝ)] with D h hF hD hd g P t ht ht' hU hL ρ ds he hp hs
  have hM := (h g P t ht (by linarith)).2
  have hS : 0 < bridgeScale D := by unfold bridgeScale;positivity
  refine ⟨4657/1000 * bridgeScale D,24/5 * bridgeScale D,by linarith,?_,?_⟩
  · obtain ⟨W,G,K,hW,hK⟩ := hF g P t ht (by linarith) ρ he hp ds hs
    have hEq : bridgeTrialCost g ρ = bridgeTrialCost g (P.density t) :=
      integral_congr_ae (he.mono fun x hx => by simp only [hx])
    exact ⟨W,G,K,hW,hK.trans (hEq.trans_le hU)⟩
  intro W dW hW hu hEven hG hI
  have hE : (fun x => ρ x * ∑ i, ‖dW i x‖ ^ 2) =ᵐ[volume]
      (fun x => P.density t x * ∑ i, ‖dW i x‖ ^ 2) := he.mono fun x hx => by simp only [hx]
  rw [integral_congr_ae hE]
  refine hL.lower hD hd.le hM (P.integrable t) (ae_of_all _ (P.nonneg ht (by linarith)))
    hW hu hEven (fun z => ?_) (hI.congr hE)
  have hZ : (fun x => ρ x * ⟪z,W x⟫_ℝ ^ 2) =ᵐ[volume]
      (fun x => P.density t x * ⟪z,W x⟫_ℝ ^ 2) := he.mono fun x hx => by simp only [hx]
  exact ⟨(hG z).1.congr hZ,(integral_congr_ae hZ.symm).trans_le (hG z).2⟩

end MolecularGround.Fractional.Trimer
