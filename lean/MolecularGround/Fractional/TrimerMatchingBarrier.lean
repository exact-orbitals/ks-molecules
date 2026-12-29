module

public import MolecularGround.Fractional.TrimerPhysicalFiberNorm
public import MolecularGround.Fractional.TrimerScalarPhysical
public import MolecularGround.Fractional.TrimerMatchingResidual

/-! Boundary control and a globally continuous scalar barrier for the tagged error. -/

open MeasureTheory Filter Real Set Topology
open scoped InnerProductSpace Laplacian ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer AtomicTrial

variable {D κ A K : ℝ} (g : EquilateralTrimer D)

theorem eventually_matching_outer :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D),
      (∀ i, ‖g.position i‖ ≤ D) → ∀ (P : PhysicalPair g) {K : ℝ}
      (T : AtomicTrial (D/8) K) (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)
      (F : R3 → TaggedSpace 2), Continuous F → F =ᵐ[volume] taggedFiber P.neutral →
      ∀ x, D^2 ≤ siteDistance g x →
          ‖F x - T.matchingVector g v hv P.neutralRate x‖ ≤ C * taggedCorrection g P.neutralRate x := by
  obtain ⟨C,hC,h⟩ := eventually_neutralNorm_siteSum
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with D h hD g hg P K T v hv F hc hf x hd
  obtain ⟨ρ,hρ,hr,_⟩ := neutralSmoothDensityData P.hn.1
  have hF := congrFun (physicalTaggedNorm_eq_of_continuous P.neutral hρ hr hf hc) x
  have hlog : log D+1/2 ≤ siteDistance g x := by
    nlinarith [log_le_sub_one_of_pos (by linarith : 0 < D)]
  have ht : ‖T.matchingVector g v hv P.neutralRate x‖ ≤ siteSum g P.neutralRate x := by
    rw [matchingVector,siteSum_eq_shifted]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hp : 0 < dist x (g.position i) := by
      rw [dist_eq_norm_sub];exact (by positivity : 0 < D^2).trans_le (hd.trans (siteDistance_le g x i))
    have hs : 0 ≤ shiftedSite g P.neutralRate x i := (radialSiteWeight_pos hp).le
    rw [norm_smul,(T.vacancyFiber_orthonormal g v hv (by linarith)).1 i,mul_one,
      Real.norm_of_nonneg (by positivity)]
    exact div_le_self hs (one_le_sqrt.mpr (by linarith [pi_gt_three]))
  refine (norm_sub_le _ _).trans ?_
  change √(ρ x) = ‖F x‖ at hF
  rw [← hF]
  apply (add_le_add (h g hg P ρ hρ hr x hlog) ht).trans
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_left (siteSum_le_taggedCorrection hD hd) (by positivity)

def clippedTagged (κ : ℝ) (x : R3) :=
  ∑ i, let r := max 1 ‖x-g.position i‖
       radialSiteWeight κ (κ⁻¹-1) r * nearestCorrection (2/log D) (1/D^2) r

lemma clippedTagged_continuous (κ : ℝ) : Continuous (clippedTagged g κ) := by
  unfold clippedTagged
  apply continuous_finsetSum
  intro i _
  let r := fun x : R3 => max 1 ‖x-g.position i‖
  have hr : Continuous r := continuous_const.max (continuous_id.sub continuous_const).norm
  have hn (x) : r x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  unfold radialSiteWeight nearestCorrection
  exact ((Real.continuous_exp.comp (continuous_const.mul hr)).mul
    (hr.rpow_const (fun x => Or.inl (hn x)))).mul
      ((continuous_const.sub (continuous_const.div hr hn)).add (continuous_const.mul hr))

lemma clippedTagged_eq {x : R3} (hd : 1 ≤ siteDistance g x) :
    clippedTagged g κ x = taggedCorrection g κ x := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [max_eq_right (hd.trans (siteDistance_le g x i)),shiftedSite,dist_eq_norm_sub,mul_comm]

lemma clippedTagged_eq_sum {x : R3} (hd : 1 < siteDistance g x) :
    clippedTagged g κ =ᶠ[𝓝 x]
      ∑ i, correctedSite κ (κ⁻¹-1) (2/log D) (1/D^2) (g.position i) := by
  filter_upwards [(siteDistance_continuous g).continuousAt.preimage_mem_nhds
    (Ici_mem_nhds hd)] with y hy
  rw [clippedTagged_eq g (show 1 ≤ siteDistance g y from hy),Finset.sum_apply]
  simp only [taggedCorrection,shiftedSite,dist_eq_norm_sub,correctedSite,mul_comm]

lemma clippedTagged_smooth {x : R3} (hd : 1 < siteDistance g x) :
    ContDiffAt ℝ ∞ (clippedTagged g κ) x := by
  apply ContDiffAt.congr_of_eventuallyEq _ (clippedTagged_eq_sum g hd)
  simp only [show ∀ f : Fin 3 → R3 → ℝ, (∑ i, f i) = fun y => ∑ i, f i y from
    fun f => by ext y;rw [Finset.sum_apply]]
  apply ContDiffAt.sum
  intro i _
  have hp : 0 < ‖x-g.position i‖ := zero_lt_one.trans (hd.trans_le (siteDistance_le g x i))
  have hr : ContDiffAt ℝ ∞ (fun y => ‖y-g.position i‖) x :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (norm_pos_iff.mp hp)
  unfold correctedSite radialSiteWeight nearestCorrection
  exact (((contDiffAt_const (c := -κ)).mul hr).exp.mul (hr.rpow_const_of_ne hp.ne')).mul
    ((contDiffAt_const.sub (contDiffAt_const.div hr hp.ne')).add (contDiffAt_const.mul hr))

lemma siteSum_nearest {x : R3} (hk : 1/2 ≤ κ) (hd : 1 ≤ siteDistance g x) :
    siteSum g κ x ≤ (3*(48*exp (1/2))) *
      radialSiteWeight κ (κ⁻¹-1) (siteDistance g x) := by
  have hp : κ⁻¹-1 ≤ 1 := by
    have h : κ⁻¹ ≤ (2:ℝ) := by simpa using inv_anti₀ (by norm_num : (0:ℝ)<1/2) hk
    linarith
  calc
    _ ≤ ∑ _i : Fin 3, 48*exp (1/2)*radialSiteWeight κ (κ⁻¹-1) (siteDistance g x) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := siteDistance_le g x i
      exact (le_mul_of_one_le_left (radialSiteWeight_pos ((zero_lt_one.trans_le hd).trans_le hi)).le
        (one_le_pow₀ (by linarith))).trans (siteWeight_moment hk hp hd hi)
    _ = _ := by simp [mul_assoc]

def matchingSource (κ A : ℝ) (x : R3) :=
  matchingCost A * (1/siteDistance g x^2 + 1/D^2) * siteSum g κ x

lemma matchingSource_nonneg {x : R3} (hd : 0 < siteDistance g x) :
    0 ≤ matchingSource g κ A x :=
  mul_nonneg (mul_nonneg (matchingCost_pos A).le (by positivity)) (siteSum_nonneg g hd)

lemma matchingSource_continuousAt {x : R3} (hd : 0 < siteDistance g x) :
    ContinuousAt (matchingSource g κ A) x :=
  (continuousAt_const.mul ((continuousAt_const.div ((siteDistance_continuous g).continuousAt.pow 2)
    (pow_ne_zero _ hd.ne')).add continuousAt_const)).mul (siteSum_continuousAt g hd)

lemma taggedCorrection_nonneg {x : R3} (hlog : 0 < log D) (hd : log D ≤ siteDistance g x) :
    0 ≤ taggedCorrection g κ x := by
  apply Finset.sum_nonneg
  intro i _
  have hr : log D ≤ dist x (g.position i) := by
    rw [dist_eq_norm_sub];exact hd.trans (siteDistance_le g x i)
  have hr' := hlog.trans_le hr
  refine mul_nonneg ?_ (radialSiteWeight_pos hr').le
  unfold nearestCorrection
  exact add_nonneg (sub_nonneg.mpr ((one_div_le_one_div_of_le hlog hr).trans
    (div_le_div_of_nonneg_right (by norm_num) hlog.le))) (by positivity)

def matchingBudget (A : ℝ) := 8 * matchingCost A * (3 * (48 * exp (1/2)))

theorem eventually_matchingBarrier {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) {κ A B : ℝ}, 1/2 ≤ κ →
      matchingBudget A ≤ B → ∀ x, log D+1/2 ≤ siteDistance g x →
      matchingSource g κ A x ≤ -(Δ (B • clippedTagged g κ) x)/2 +
        (κ^2/2-1/siteDistance g x-C/siteDistance g x^2) * (B • clippedTagged g κ) x := by
  filter_upwards [eventually_correctedSite_operator_sum (ι := Fin 3) hC,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with D hh hl g κ A B hk hb x hx
  let d := siteDistance g x
  have hd : 1 < siteDistance g x := by linarith
  have h₀ := matchingCost_pos A
  have hB : 0 ≤ B := le_trans (by unfold matchingBudget; positivity) hb
  obtain ⟨i,hi⟩ := siteDistance_eq g x
  have h := hh g.position i (x := x) hk
  dsimp only at h
  rw [hi] at h
  specialize h (by linarith) (siteDistance_le g x)
  have he := clippedTagged_eq_sum (κ := κ) g hd
  rw [← he.eq_of_nhds,← (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds] at h
  rw [InnerProductSpace.laplacian_smul B ((clippedTagged_smooth g hd).of_le (by simp)),
    Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  let r := 1/d^2 + 1/D^2
  let W := radialSiteWeight κ (κ⁻¹-1) d
  have hw : 0 < W := radialSiteWeight_pos (zero_lt_one.trans hd)
  have hr : 0 ≤ r := by unfold r;positivity
  apply (mul_le_mul_of_nonneg_left (siteSum_nearest g hk hd.le)
    (mul_nonneg h₀.le hr)).trans
  have hb' := mul_le_mul_of_nonneg_right hb (show 0 ≤ (1/8*r)*W by positivity)
  unfold matchingBudget r W d at hb'
  dsimp [r,d]
  linarith only [hb',mul_le_mul_of_nonneg_left h hB]

end MolecularGround.Fractional.ReciprocalCrossing
