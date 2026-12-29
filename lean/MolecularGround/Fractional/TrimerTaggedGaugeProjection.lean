module

public import MolecularGround.Fractional.TrimerIonicTaggedProjection
public import MolecularGround.Fractional.TrimerTaggedHalfPower

/-! The normalized scalar projection controls the full tagged vector's
normalized derivative energy. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem normalizedProjection_gradient_ae {F : R3 → H} {G : Fin 3 → R3 → H}
    (hF : HasH1Gradient F G) (L : H →L[ℝ] ℝ)
    {Ω : Set R3} (hΩ : IsOpen Ω) {w B : R3 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hB : ContDiffOn ℝ ∞ B Ω) (hwP : ∀ x ∈ Ω, 0 < w x)
    (he : ∀ᵐ x ∂volume, x ∈ Ω → w x * B x = L (F x)) :
    ∀ᵐ x ∂volume, x ∈ Ω → ∀ i : Fin 3,
      w x * partialDeriv i B x = L (G i x - (partialDeriv i w x / w x) • F x) := by
  let s := fun x => w x * B x
  have hs : ContDiffOn ℝ ∞ s Ω := hw.mul hB
  have hL := hF.clm L
  have hWeak : HasWeakGradientOn Ω s (fun i x => L (G i x)) := by
    intro η hη hηΩ i
    have hEq : (∫ x, partialDeriv i η x • s x) = ∫ x, partialDeriv i η x • L (F x) := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      by_cases hηx : partialDeriv i η x = 0
      · simp [hηx]
      · have hxs := tsupport_partialDeriv η i (subset_tsupport _ hηx)
        change partialDeriv i η x • (w x * B x) = _
        rw [hx (hηΩ hxs)]
    exact hEq.trans (hL.weak η hη i)
  have hD : ∀ᵐ x ∂volume, ∀ i : Fin 3, x ∈ Ω → L (G i x) = partialDeriv i s x :=
    ae_all_iff.2 fun i => hWeak.ae_eq_partialDeriv hΩ
      (fun j => .of_locallyIntegrable ((hL.memLp_gradient j).locallyIntegrable one_le_two)) hs i
  filter_upwards [hD,he] with x hx hEx hxΩ i
  have h := hx i hxΩ
  have hwD := (hw.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by simp)
  have hBD := (hB.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by simp)
  change L (G i x) = partialDeriv i (fun y => w y * B y) x at h
  rw [partialDeriv_mul hwD hBD] at h
  rw [map_sub,map_smul,smul_eq_mul,← hEx hxΩ,h]
  field_simp [(hwP x hxΩ).ne']
  <;> ring

theorem normalizedProjection_energy_lower {F : R3 → H} {G : Fin 3 → R3 → H}
    (hF : HasH1Gradient F G) (L : H →L[ℝ] ℝ)
    {Ω : Set R3} (hΩ : IsOpen Ω) {w B : R3 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hB : ContDiffOn ℝ ∞ B Ω) (hwP : ∀ x ∈ Ω, 0 < w x)
    (he : ∀ᵐ x ∂volume, x ∈ Ω → w x * B x = L (F x)) {d : ℝ} (hd : 0 < d)
    (hGrad : ∀ x ∈ Ω, d^2 / ‖x‖^2 ≤ ∑ i, partialDeriv i B x ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, x ∈ Ω → 2 * c * (w x)^2 / ‖x‖^2 ≤
      ∑ i, ‖G i x - (partialDeriv i w x / w x) • F x‖ ^ 2 := by
  let C := 1 + ‖L‖ ^ 2
  let c := d ^ 2 / (2 * C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [normalizedProjection_gradient_ae hF L hΩ hw hB hwP he] with x hx hxΩ
  let V := fun i => G i x - (partialDeriv i w x / w x) • F x
  have hSum : (w x)^2 * ∑ i, partialDeriv i B x ^ 2 ≤ C * ∑ i, ‖V i‖ ^ 2 := by
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow,hx hxΩ i]
    have hp := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (V i)) 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _))
  have hLe := (mul_le_mul_of_nonneg_left (hGrad x hxΩ) (sq_nonneg (w x))).trans hSum
  have hIdentity : 2 * c * (w x)^2 / ‖x‖^2 * C = (w x)^2 * (d^2 / ‖x‖^2) := by
    dsimp [c]
    field_simp [hC.ne']
  apply (le_of_mul_le_mul_right _ hC)
  rw [hIdentity,mul_comm (∑ i, ‖V i‖ ^ 2)]
  exact hLe

open Trimer in
/-- The same normalized signed ionic amplitude transfers its gradient
lower bound to the full physical tagged vector. -/
theorem physicalNormalizedProjection_energy_lower {D : ℝ} {g : EquilateralTrimer D}
    (P : PhysicalPair g) {F : R3 → TaggedSpace 2} {G : Fin 3 → R3 → TaggedSpace 2}
    (hF : HasH1Gradient F G) (hFc : Continuous F) (hFe : F =ᵐ[volume] taggedFiber P.neutral)
    {b : R3 → ℝ} (hb : Continuous b)
    (hbe : b =ᵐ[volume] fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
      P.neutral P.ion (oneConfig x)).re)
    {Ω : Set R3} (hΩ : IsOpen Ω) {w : R3 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hwP : ∀ x ∈ Ω, 0 < w x) {d : ℝ} (hd : 0 < d)
    (hB : ContDiffOn ℝ ∞ (fun x => -b x / w x) Ω)
    (hGrad : ∀ x ∈ Ω, d^2 / ‖x‖^2 ≤ ∑ i, partialDeriv i (fun y => -b y / w y) x ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, x ∈ Ω → 2 * c * (w x)^2 / ‖x‖^2 ≤
      ∑ i, ‖G i x - (partialDeriv i w x / w x) • F x‖ ^ 2 := by
  let L : TaggedSpace 2 →L[ℝ] ℝ :=
    -(Complex.reCLM.comp ((ionicTaggedAmplitude P.ion (fun _ => 0)).restrictScalars ℝ))
  obtain ⟨hUp,_⟩ := ionicTaggedAmplitude_eq P hFc hFe hb hbe
  refine normalizedProjection_energy_lower hF L hΩ hw hB hwP (.of_forall fun x hx => ?_) hd hGrad
  change w x * (-b x / w x) = -((ionicTaggedAmplitude P.ion (fun _ => 0)) (F x)).re
  rw [hUp,Complex.ofReal_re]
  field_simp [(hwP x hx).ne']

end MolecularGround.Fractional.ReciprocalCrossing
