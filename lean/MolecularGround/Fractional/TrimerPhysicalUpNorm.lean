module

public import MolecularGround.Fractional.TrimerPhysicalSignedSource
public import MolecularGround.Fractional.TrimerPhysicalFiberNorm

/-! The exterior neutral norm comparison controls the normalized
spin-resolved masses of the exact projected up tag. -/

open Filter MeasureTheory Set

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem oneConfig_eq_oneAt (x : R3) : oneConfig x = oneAt x := by
  ext q
  have h := congrArg (fun y : R3 => y q.2) (pos_oneConfig x q.1)
  change oneConfig x q = x q.2 at h
  exact h

/-- The four normalized up-tag spin masses are bounded using the actual
spin-complete tagged density. The ionic state does not enter this norm
estimate. -/
theorem physical_up_mass_sum_le {mol : Molecule} (neutral : State mol 3)
    {ρ : R3 → ℝ} (hρ : ρ =ᵐ[volume] densityOf neutral.spinor)
    (W : Config 1 → ℝ) :
    ∀ᵐ x, 0 < W (oneConfig x) →
      (∑ σ : Spins 2, Real.sqrt (∫ y,
        ‖normalizedUpGroundFiber (oneLeaves (0 : Fin 3)) neutral W σ (oneConfig x) y‖ ^ 2)) ≤
          4 * (Real.sqrt (ρ x) / W (oneConfig x)) := by
  let e := oneLeaves (0 : Fin 3)
  have hFiber := physicalTaggedNorm_eq_ae neutral hρ
  filter_upwards [Trimer.taggedSlice_mem neutral, hFiber] with x hx hNorm
  intro hW
  let z := W (oneConfig x)
  let U (σ : Spins 2) (y : Config 2) :=
    normalizedUpGroundFiber e neutral W σ (oneConfig x) y
  let V := Trimer.taggedSlice neutral x
  have hMass : ‖Trimer.taggedFiber neutral x‖ ^ 2 = 3 * ∫ y, ‖V y‖ ^ 2 := by
    dsimp only [V]
    rw [Trimer.taggedFiber, dite_eq_left hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Lp.norm_toLp, toReal_eLpNorm_sq hx]
  have hSlope (σ : Spins 2) :
      Real.sqrt (∫ y, ‖U σ y‖ ^ 2) ≤ ‖Trimer.taggedFiber neutral x‖ / z := by
    have hBind (y : Config 2) :
        U σ y = (Real.sqrt 3 / z) •
          neutral.ψ (e.joinSpin (fun _ => 0, σ)) (putAt 0 x y) := by
      simp only [U, normalizedUpGroundFiber, z, oneConfig_eq_oneAt, e, putAt]
    have hcomp (y : Config 2) : ‖neutral.ψ (e.joinSpin (fun _ => 0, σ)) (putAt 0 x y)‖ ^ 2 ≤ ‖V y‖ ^ 2 := by
      rw [show ‖V y‖ ^ 2 = neutral.totalDensity (putAt 0 x y) from neutral.length_sq _]
      exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖neutral.ψ j _‖)
        (Finset.mem_univ _)
    have hUL (y : Config 2) : ‖U σ y‖ ^ 2 ≤ (3 / z ^ 2) * ‖V y‖ ^ 2 := by
      rw [hBind, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      exact mul_le_mul_of_nonneg_left (hcomp y) (by positivity)
    have hRaw : MemLp (fun y => neutral.ψ (e.joinSpin (fun _ => 0, σ)) (putAt 0 x y)) 2 volume := by
      refine hx.norm.of_le_mul (c := 1) ?_ (ae_of_all _ fun y => ?_)
      · exact ((EuclideanSpace.proj (𝕜 := ℂ) (e.joinSpin (fun _ => 0, σ))).continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable)
      · rw [one_mul, norm_norm]
        exact (Real.le_sqrt_of_sq_le (hcomp y)).trans_eq
          (Real.sqrt_sq (norm_nonneg _))
    have hUI : Integrable (fun y => ‖U σ y‖ ^ 2) := by
      have hm : MemLp (U σ) 2 volume := by
        rw [show U σ = fun y => (Real.sqrt 3 / z) •
          neutral.ψ (e.joinSpin (fun _ => 0, σ)) (putAt 0 x y) from funext hBind]
        exact hRaw.const_smul (Real.sqrt 3 / z)
      exact hm.integrable_norm_pow (by norm_num)
    have hVI : Integrable (fun y => ‖V y‖ ^ 2) := hx.integrable_norm_pow (by norm_num)
    have hInt := integral_mono hUI (hVI.const_mul (3 / z ^ 2)) hUL
    have hInt' : (∫ y, ‖U σ y‖ ^ 2) ≤ (‖Trimer.taggedFiber neutral x‖ / z) ^ 2 := by
      change (∫ y, ‖U σ y‖ ^ 2) ≤ ∫ y, (3 / z ^ 2) * ‖V y‖ ^ 2 at hInt
      rw [integral_const_mul] at hInt
      refine hInt.trans_eq ?_
      rw [div_pow, hMass]
      ring
    exact (Real.sqrt_le_sqrt hInt').trans_eq (Real.sqrt_sq (div_nonneg (norm_nonneg _) hW.le))
  rw [hNorm]
  change (∑ σ, Real.sqrt (∫ y, ‖U σ y‖ ^ 2)) ≤ _
  calc
    _ ≤ ∑ _σ : Spins 2, ‖Trimer.taggedFiber neutral x‖ / z := Finset.sum_le_sum fun σ _ => hSlope σ
    _ = _ := by simp [Spins, z]

end MolecularGround.Fractional.ReciprocalCrossing
