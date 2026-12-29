module

public import MolecularGround.Fractional.TrimerIonTaggedDirection
public import MolecularGround.Fractional.TrimerIonFarDecay
public import MolecularGround.Fractional.TrimerTaggedMixtureEnergy
public import MolecularGround.Fractional.TrimerTaggedExteriorDirection

/-! The actual fractional tagged vector retains the ionization gap and
the neutral exterior floor in the same carrier. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

private theorem ionSitePotential_eventually_carrier {D : ℝ} {g : EquilateralTrimer D}
    (hg : ∀ i, ‖g.position i‖ ≤ D) (P : PhysicalPair g)
    (hκ : 0 < P.neutralRate)
    (hGap : P.neutralRate ^ 2 / 2 < (groundEnergy g.molecule 1).toReal - P.ion.energy) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ →
      let w := fun y : R3 => carrierWeight P.neutralRate (P.neutralRate⁻¹ - 1) ‖y‖
      Δ w x / w x ≤ 2 * ionSitePotential g P.ion x := by
  let κ := P.neutralRate
  let p := κ⁻¹ - 1
  let e := (groundEnergy g.molecule 1).toReal - P.ion.energy - κ^2/2
  have he : 0 < e := sub_pos.mpr hGap
  let R := max (max 1 (2 * D)) ((24 + 2 * |p * (p+1)|) / e)
  have hR : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨R,hR,fun x hx => ?_⟩
  intro w
  have hr := hR.trans_le hx
  have hr₁ : 1 ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hrD : 2*D ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hsum : (∑ i, 1 / ‖x - g.position i‖) ≤ 6 / ‖x‖ := by
    have hOne (i : Fin 3) : 1 / ‖x - g.position i‖ ≤ 2 / ‖x‖ := by
      have hDist := norm_sub_norm_le x (g.position i)
      have h₁ : ‖x‖ / 2 ≤ ‖x - g.position i‖ := by linarith [hg i]
      have h₂ : 0 < ‖x - g.position i‖ := (by positivity : 0 < ‖x‖ / 2).trans_le h₁
      exact (div_le_div_iff₀ h₂ hr).2 (by linarith)
    calc
      _ ≤ ∑ _i : Fin 3, 2 / ‖x‖ := Finset.sum_le_sum fun i _ => hOne i
      _ = _ := by simp [Fintype.card_fin]; ring
  have hsmall : 12 / ‖x‖ + |p*(p+1)| / ‖x‖^2 ≤ 2 * e := by
    have h₀ : (24 + 2 * |p * (p+1)|) / e ≤ ‖x‖ := (le_max_right _ _).trans hx
    have h₁ := (div_le_iff₀ he).1 h₀
    have h₂ : |p*(p+1)| / ‖x‖^2 ≤ |p*(p+1)| / ‖x‖ :=
      div_le_div_of_nonneg_left (abs_nonneg _) hr (by nlinarith)
    refine (add_le_add le_rfl h₂).trans ?_
    rw [← add_div]
    exact (div_le_iff₀ hr).2 (by nlinarith)
  have hHalf := carrierWeight_ionization hκ (rfl : κ^2/2 = κ^2/2) (norm_pos_iff.mp hr)
  change Δ w x / (2 * w x) = κ^2/2 - 1/‖x‖ + p*(p+1)/(2*‖x‖^2) at hHalf
  have hw : w x ≠ 0 := (Real.exp_pos _).ne'
  rw [show Δ w x / w x = 2 * (Δ w x / (2 * w x)) by field_simp [hw],hHalf]
  have hp := div_le_div_of_nonneg_right (le_abs_self (p*(p+1))) (sq_nonneg ‖x‖)
  have hRpos : 0 ≤ 1 / ‖x‖ := by positivity
  unfold ionSitePotential
  dsimp only [e] at hsmall
  have hp' : 2 * (p*(p+1)/(2*‖x‖^2)) = p*(p+1)/‖x‖^2 := by ring
  simp only [div_eq_mul_inv] at hsum hsmall hp hp' hRpos ⊢
  nlinarith only [hsum,hsmall,hp,hp',hRpos]

/-- The mixed tagged field carries the exact mixture density and keeps the
neutral-gauge directional lower bound at every sufficiently large radius
where its weak Laplacian is defined. -/
theorem eventually_mixedTagged_floor :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), (∀ i, ‖g.position i‖ ≤ D) →
      ∀ (P : PhysicalPair g) {t : ℝ}, 0 < t → t < 1 →
      ∃ (uₙ lₙ : R3 → TaggedSpace 2) (Gₙ : Fin 3 → R3 → TaggedSpace 2)
        (uᵢ lᵢ : R3 → TaggedSpace 1) (Gᵢ : Fin 3 → R3 → TaggedSpace 1) (C R : ℝ),
        0 ≤ C ∧ 0 < R ∧
        Continuous uₙ ∧ uₙ =ᵐ[volume] taggedFiber P.neutral ∧ HasH2Laplacian uₙ Gₙ lₙ ∧
        Continuous uᵢ ∧ uᵢ =ᵐ[volume] taggedFiber P.ion ∧ HasH2Laplacian uᵢ Gᵢ lᵢ ∧
        let w := fun x : R3 => carrierWeight P.neutralRate (P.neutralRate⁻¹ - 1) ‖x‖
        let u := fun x => taggedMixture (1-t) t (uₙ x) (uᵢ x)
        let l := fun x => taggedMixture (1-t) t (lₙ x) (lᵢ x)
        (∀ᵐ x ∂volume, ‖u x‖ ^ 2 = P.density t x) ∧
        ∀ᵐ x ∂volume, R ≤ ‖x‖ →
          -(2 * C * ‖u x‖^2 / ‖x‖^2) ≤ ⟪u x,l x⟫_ℝ - ‖u x‖^2 * (Δ w x / w x) := by
  obtain ⟨C,δ,hC,hδ,hN⟩ := eventually_taggedExterior_direction
  filter_upwards [hN,ion_threshold_gap,eventually_rates (ε := 1) (by norm_num),
    eventually_gt_atTop (0 : ℝ)] with D hN hGap hRate hD g hg P t ht ht₁
  obtain ⟨uₙ,lₙ,Gₙ,huc,hue,hu,hNe⟩ := hN g hg P.neutral P.ion P.hn.1 P.hi.1
  obtain ⟨uᵢ,lᵢ,Gᵢ,hic,hie,hi,hIe⟩ := actualIonTagged_direction g P.ion P.hi.1
  obtain ⟨κPos,κGap⟩ := hGap g P
  obtain ⟨Rᵢ,hRᵢ,hIR⟩ := ionSitePotential_eventually_carrier hg P κPos κGap
  let p := P.neutralRate⁻¹ - 1
  let C₀ := (6 + 2*C)*D + |p*(p+1)| / 2
  let R := max Rᵢ (max (2*D) (4/δ))
  have hR : 0 < R := hRᵢ.trans_le (le_max_left _ _)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨uₙ,lₙ,Gₙ,uᵢ,lᵢ,Gᵢ,C₀,R,hC₀,hR,huc,hue,hu,hic,hie,hi,?_,?_⟩
  · filter_upwards [hue,hie, taggedFiber_norm P.neutral,taggedFiber_norm P.ion]
      with x huₙ huᵢ hₙ hᵢ
    rw [taggedMixture_norm_sq (sub_nonneg.mpr ht₁.le) ht.le,huₙ,huᵢ,hₙ,hᵢ]
    rfl
  · filter_upwards [hNe,hIe] with x hNe hIe hx
    have hr := hR.trans_le hx
    have h2D : 2*D ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hδx : 4 / ‖x‖ ≤ δ := by
      have h := (div_le_iff₀ hδ).1 (((le_max_right _ _).trans (le_max_right _ _)).trans hx :
        4/δ ≤ ‖x‖)
      exact (div_le_iff₀ hr).2 (by simpa only [mul_comm] using h)
    let w := fun x : R3 => carrierWeight P.neutralRate p ‖x‖
    have hw : w x ≠ 0 := (Real.exp_pos _).ne'
    have hW := carrierWeight_ionization κPos (hRate g P).2.1 (norm_pos_iff.mp hr)
    change Δ w x / (2 * w x) = P.ion.energy - P.neutral.energy - 1/‖x‖ +
      p*(p+1)/(2*‖x‖^2) at hW
    have hW' : Δ w x / w x ≤ 2 * neutralExteriorPotential P.neutral P.ion C D x + 2 * C₀ / ‖x‖^2 := by
      rw [show Δ w x / w x = 2 * (Δ w x / (2 * w x)) by field_simp [hw],hW]
      have hp := div_le_div_of_nonneg_right (le_abs_self (p*(p+1))) (sq_nonneg ‖x‖)
      have hEq : 2 * (p*(p+1)/(2*‖x‖^2)) = p*(p+1)/‖x‖^2 := by ring
      unfold neutralExteriorPotential
      dsimp [C₀]
      have hCeq : 2*((6+2*C)*D + |p*(p+1)|/2)/‖x‖^2 =
          2*((6+2*C)*D)/‖x‖^2 + |p*(p+1)|/‖x‖^2 := by ring
      rw [hCeq]
      simp only [div_eq_mul_inv] at hp hEq ⊢
      nlinarith only [hp,hEq]
    have hN' := mul_le_mul_of_nonneg_right hW' (sq_nonneg ‖uₙ x‖)
    have hNeutral : -(2 * C₀ * ‖uₙ x‖^2 / ‖x‖^2) ≤
        ⟪uₙ x,lₙ x⟫_ℝ - ‖uₙ x‖^2 * (Δ w x / w x) := by
      have h := hNe h2D hδx
      linear_combination hN' + h
    have hI' := mul_le_mul_of_nonneg_right (hIR x ((le_max_left _ _).trans hx)) (sq_nonneg ‖uᵢ x‖)
    have hIon : -(2 * C₀ * ‖uᵢ x‖^2 / ‖x‖^2) ≤
        ⟪uᵢ x,lᵢ x⟫_ℝ - ‖uᵢ x‖^2 * (Δ w x / w x) := by
      have hNonneg : 0 ≤ 2 * C₀ * ‖uᵢ x‖^2 / ‖x‖^2 := by positivity
      linarith only [hI',hIe,hNonneg]
    rw [taggedMixture_norm_sq (sub_nonneg.mpr ht₁.le) ht.le,
      taggedMixture_inner (sub_nonneg.mpr ht₁.le) ht.le]
    linear_combination (1-t) * hNeutral + t * hIon

end MolecularGround.Fractional.ReciprocalCrossing
