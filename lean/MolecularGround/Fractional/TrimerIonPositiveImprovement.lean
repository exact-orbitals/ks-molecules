module

public import MolecularGround.Fractional.TrimerIonLogTest
public import MolecularGround.Fractional.TrimerPositiveIndicatorScale
public import MolecularGround.Fractional.TrimerWeakGradientConstant
public import MolecularGround.Analysis.Cutoffs

/-! Positivity improvement for a nonnegative scalar configuration
solution with a locally integrable coefficient. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "X" => EuclideanSpace ℝ ι

/-- A nonzero, nonnegative configuration solution is positive almost
everywhere. No uniform bound on the coefficient at Coulomb singularities is needed. -/
theorem ae_pos_of_nonnegative_solution {f V : X → ℝ} {G : ι → X → ℝ}
    (hf : HasH2Laplacian f G (fun x => V x * f x)) (hV : LocallyIntegrable V volume)
    (hf₀ : ∀ᵐ x, 0 ≤ f x) (hne : ¬ f =ᵐ[volume] 0) : ∀ᵐ x, 0 < f x := by
  let w : X → ℝ := fun x => if 0 < f x then 1 else 0
  let F := fun n x => positiveIndicatorScale n (f x)
  have hFm (n) : AEStronglyMeasurable (F n) volume :=
    (positiveIndicatorScale_smooth n).continuous.comp_aestronglyMeasurable
      hf.hasH1Gradient.memLp.aestronglyMeasurable
  have htend : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (w x)) :=
    hf₀.mono fun _ hx => positiveIndicatorScale_tendsto _ hx
  have hwm : AEStronglyMeasurable w volume := aestronglyMeasurable_of_tendsto_ae _ hFm htend
  have hwL : LocallyIntegrable w volume :=
    (locallyIntegrable_const (1:ℝ)).mono hwm (.of_forall fun x => by
      dsimp [w]
      split_ifs <;> norm_num)
  have hwG : HasWeakGradient w (fun _ _ => 0) := by
    intro η hη i
    obtain ⟨χ,hχ,-,-,U,hU,hKU,hOne⟩ :=
      exists_cutoff_eq_one isOpen_univ hη.compact.isCompact (subset_univ _)
    let dη := partialDeriv i η
    let z := fun n x => χ x * G i x / (f x+indicatorEpsilon n)
    let L := 4 * (∑ j, ∫ x, (partialDeriv j χ x)^2) + 2 * ∫ x, |V x| * (χ x)^2
    have hdηI : Integrable dη := (hη.partialDeriv i).smooth.continuous.integrable_of_hasCompactSupport
      (hη.partialDeriv i).compact
    have hz (n : ℕ) : MemLp (z n) 2 volume :=
      weightedReciprocalGradient_memLp hf.hasH1Gradient hf₀ (indicatorEpsilon_pos n) hχ i
    have hE (n : ℕ) : (∫ x, ‖z n x‖^2) ≤ L := by
      simp only [Real.norm_eq_abs,sq_abs]
      exact (Finset.single_le_sum
        (f := fun j => ∫ x, (χ x * G j x / (f x+indicatorEpsilon n))^2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)).trans
        (reciprocalLogGradient_bound hf hV hf₀ (indicatorEpsilon_pos n) hχ)
    have hL₀ : 0 ≤ L := (integral_nonneg (fun _ => sq_nonneg _)).trans (hE 0)
    have hLeft : Tendsto (fun n => ∫ x, dη x * F n x) atTop (𝓝 (∫ x, dη x * w x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => ‖dη x‖ + 2 * (‖dη x‖ * ‖f x‖))
        (fun n => (hη.partialDeriv i).smooth.continuous.aestronglyMeasurable.mul (hFm n))
        (hdηI.norm.add ((L2Limit.integrable_smul (hη.partialDeriv i).memLp.norm
          hf.hasH1Gradient.memLp.norm).const_mul 2)) ?_
        (htend.mono fun x hx => hx.const_mul _)
      intro n
      filter_upwards [hf₀] with x hx
      obtain ⟨hfN,hfU⟩ := positiveIndicatorScale_le n hx
      rw [norm_mul]
      change ‖dη x‖ * ‖positiveIndicatorScale n (f x)‖ ≤ _
      rw [Real.norm_of_nonneg hfN,Real.norm_of_nonneg hx]
      nlinarith only [mul_le_mul_of_nonneg_left hfU (norm_nonneg (dη x))]
    let J := fun n => ∫ x, η x * (deriv (positiveIndicatorScale n) (f x) * G i x)
    have hJ (n) : ‖J n‖ ≤ (2/((n:ℝ)+1)) * (√(∫ x, ‖η x‖^2) * √L) := by
      have hηz := L2Limit.integrable_smul hη.memLp.norm (hz n).norm
      have hM := (hη.smooth.continuous.aestronglyMeasurable.mul
        (((positiveIndicatorScale_smooth n).continuous_deriv (by simp)).comp_aestronglyMeasurable
          hf.hasH1Gradient.memLp.aestronglyMeasurable |>.mul
            (hf.hasH1Gradient.memLp_gradient i).aestronglyMeasurable)).norm
      have hPoint : ∀ᵐ x, ‖η x * (deriv (positiveIndicatorScale n) (f x) * G i x)‖ ≤
          (2/((n:ℝ)+1)) * (‖η x‖ * ‖z n x‖) := by
        filter_upwards [hf₀] with x hx
        by_cases he : η x = 0
        · simp [he]
        have hC : χ x = 1 := hOne x (hKU (subset_tsupport _ he))
        have hD := positiveIndicatorScale_deriv_le n hx
        have hpos := (indicatorEpsilon_pos n).trans_le (le_add_of_nonneg_left hx)
        rw [norm_mul,norm_mul,Real.norm_eq_abs (deriv _ _)]
        dsimp only [z]
        rw [hC,one_mul,norm_div,Real.norm_of_nonneg hpos.le]
        calc
          _ ≤ ‖η x‖ * (((2 / ((n:ℝ)+1)) / (f x+indicatorEpsilon n)) * ‖G i x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by ring
      have hR := hηz.const_mul (2/((n:ℝ)+1))
      have h := (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (hR.mono' hM (hPoint.mono fun x hx => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hx)) hR hPoint)
      rw [integral_const_mul] at h
      have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (f := fun x => ‖η x‖) (g := fun x => ‖z n x‖)
        (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
        (by simpa using hη.memLp.norm) (by simpa using (hz n).norm)
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hH
      refine h.trans (mul_le_mul_of_nonneg_left (hH.trans ?_) (by positivity))
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hE n)) (Real.sqrt_nonneg _)
    have hzero : Tendsto J atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero (fun _ => norm_nonneg _) hJ
      have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      simpa only [zero_mul] using
        ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hN).mul_const (√(∫ x, ‖η x‖^2) * √L)
    have hG (n) := hf.hasH1Gradient.weak_comp_deriv (positiveIndicatorScale_smooth n)
      (positiveIndicatorScale_deriv_bounded n) η hη i
    have hzero' : Tendsto (fun n => ∫ x, dη x * F n x) atTop (𝓝 0) := by
      simpa only [neg_zero, F, dη, smul_eq_mul] using hzero.neg.congr (fun n => (hG n).symm)
    have hb := tendsto_nhds_unique hLeft hzero'
    simpa only [dη,smul_eq_mul,mul_zero,integral_zero,neg_zero] using hb
  obtain ⟨c,hc⟩ := ae_eq_const_of_weakGradient_zero hwL hwG
  have hc₀ : c ≠ 0 := by
    intro hz
    apply hne
    filter_upwards [hc,hf₀] with x hx hp
    change w x = c at hx
    rw [hz] at hx
    by_contra hn
    exact one_ne_zero (by simpa only [w,ite_eq_left (lt_of_le_of_ne hp (Ne.symm hn))] using hx)
  filter_upwards [hc] with x hx
  by_contra hp
  exact hc₀ (hx.symm.trans (by simp [w,hp]))

end MolecularGround.Fractional.ReciprocalCrossing
