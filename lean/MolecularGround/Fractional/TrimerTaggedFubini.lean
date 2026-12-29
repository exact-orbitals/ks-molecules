module

public import MolecularGround.Fractional.TrimerTaggedL2Curry

/-! Bochner testing of tagged Hilbert fibers reduces to pointwise testing
in the tagged coordinate followed by scalar integration in the spectator. -/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem memLp_tensor {a : R3 → ℝ} (ha : MemLp a 2 volume)
    (w : Lp H 2 (volume : Measure (Config n))) :
    MemLp (fun p : R3 × Config n => a p.1 • w p.2) 2 (volume.prod volume) := by
  have hw : MemLp w 2 volume := Lp.memLp w
  have hma := ha.aestronglyMeasurable
  have hmw := hw.aestronglyMeasurable
  have haI := ha.integrable_norm_pow two_ne_zero
  have hwI := hw.integrable_norm_pow two_ne_zero
  refine (memLp_two_iff_integrable_sq_norm (hma.comp_fst.smul hmw.comp_snd)).mpr ?_
  change Integrable (fun p : R3 × Config n => ‖a p.1 • w p.2‖ ^ 2) (volume.prod volume)
  simp only [norm_smul, mul_pow]
  apply (integrable_prod_iff (hma.norm.pow 2 |>.comp_fst |>.mul (hmw.norm.pow 2 |>.comp_snd))).mpr
  constructor
  · exact .of_forall fun x => hwI.const_mul (‖a x‖ ^ 2)
  · change Integrable (fun x => ∫ y, ‖‖a x‖ ^ 2 * ‖w y‖ ^ 2‖) _
    simp only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), integral_const_mul]
    exact haI.mul_const _

/-- A tagged integral paired with a fixed spectator vector can equivalently
be evaluated by integrating in the tagged coordinate inside the pairing. -/
theorem configurationTaggedFiber_integral_inner (j : Fin (n + 1))
    {f : Config (n + 1) → H} (hf : MemLp f 2 volume) {a : R3 → ℝ} (ha : MemLp a 2 volume)
    (w : Lp H 2 (volume : Measure (Config n))) :
    ⟪w, ∫ x, a x • configurationTaggedFiber j f x⟫_ℝ =
      ∫ z, ⟪w z, ∫ x, a x • f (putAt j x z)⟫_ℝ := by
  let F := configurationTaggedFiber j f
  let e := oneLeaves j
  have hF := configurationTaggedFiber_memLp j hf
  have hC := configurationTaggedFiber_coe_ae j hf
  have hp : MeasurePreserving (fun p : R3 × Config n => putAt j p.1 p.2)
      (volume.prod volume) volume := e.measurePreserving_join.comp
    (measurePreserving_oneAt.prod (MeasurePreserving.id volume))
  have hfP : MemLp (fun p : R3 × Config n => f (putAt j p.1 p.2)) 2 (volume.prod volume) :=
    hf.comp_measurePreserving hp
  have hpair : Integrable (fun p : R3 × Config n => a p.1 * ⟪w p.2, f (putAt j p.1 p.2)⟫_ℝ)
      (volume.prod volume) := by
    have hA := memLp_tensor ha w
    have hB : Integrable (fun p : R3 × Config n =>
        ‖a p.1 • w p.2‖ * ‖f (putAt j p.1 p.2)‖) (volume.prod volume) :=
      memLp_one_iff_integrable.mp (hA.norm.smul hfP.norm)
    refine hB.mono' ((ha.aestronglyMeasurable.comp_fst).mul
      ((Lp.memLp w).aestronglyMeasurable.comp_snd.inner hfP.aestronglyMeasurable))
      (.of_forall fun p => ?_)
    rw [← real_inner_smul_left, Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  rw [← integral_inner (L2Limit.integrable_smul ha hF)]
  calc
    _ = ∫ x, ∫ z, a x * ⟪w z, f (putAt j x z)⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [hC] with x hx
      rw [real_inner_smul_right,L2.inner_def]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hx] with z hz
      rw [hz]
    _ = ∫ z, ∫ x, a x * ⟪w z, f (putAt j x z)⟫_ℝ := integral_integral_swap hpair
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [e.swap.memLp_join hf] with z hz
      have hZ := hz.comp_measurePreserving measurePreserving_oneAt
      simp only [Function.comp_def, Division.swap_join] at hZ
      change MemLp (fun x => f (putAt j x z)) 2 volume at hZ
      simp only [← real_inner_smul_right, integral_inner (L2Limit.integrable_smul ha hZ)]

end MolecularGround.Fractional.ReciprocalCrossing
