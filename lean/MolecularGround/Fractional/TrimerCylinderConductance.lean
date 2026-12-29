module

public import MolecularGround.Fractional.TrimerCenteredTrialUpper

/-! Quantitative conductance on a fixed transverse disk. -/

open Filter MeasureTheory Real Set Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

def diskConductance (D : ℝ) (u : DiskPlane) : ℝ :=
  (2/5 * D * exp (-D)) * exp (-2*‖u‖^2)

lemma diskConductance_integrable (D : ℝ) : Integrable (diskConductance D) :=
  (Integrable.of_integral_ne_zero (transverse_gaussian.trans_ne (by positivity))).const_mul _

theorem exists_conductance_disk :
    ∃ R : ℝ, 0 < R ∧ ∀ D : ℝ, 0 < D →
      5/4 * bridgeScale D ≤ ∫ u in Metric.closedBall (0 : DiskPlane) R, diskConductance D u := by
  let s (n : ℕ) := Metric.closedBall (0 : DiskPlane) n
  have hs : (⋃ n, s n) = univ := Set.eq_univ_of_forall fun x => by
    obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
    exact mem_iUnion.mpr ⟨n,Metric.mem_closedBall.mpr hn.le⟩
  have hi := Integrable.of_integral_ne_zero (transverse_gaussian.trans_ne (by positivity))
  have ht := tendsto_setIntegral_of_monotone (s := s) (fun _ => measurableSet_closedBall)
    (fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)) hi.integrableOn
  rw [hs,setIntegral_univ,transverse_gaussian] at ht
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (lt_mem_nhds (show 25/16 < π/2 by linarith [pi_gt_d2])))).exists
  refine ⟨n,by exact_mod_cast hn,fun D hd => ?_⟩
  unfold diskConductance bridgeScale
  rw [integral_const_mul]
  exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left h.le
    (show 0 ≤ 2/5 * D * exp (-D) by positivity))

def reciprocalProfile (l : ℝ) := (2*cosh (1999/1000*l))⁻¹

lemma reciprocalProfile_integral (D : ℝ) (hd : 0 < D) :
    (∫ l in Ioc (-D/4) (D/4), reciprocalProfile l) ≤ π/2 / (1999/1000) := by
  let a : ℝ := 1999/1000
  have ha : 0 < a := by norm_num [a]
  have h (l : ℝ) : HasDerivAt (fun l => arctan (exp (a*l)) / a) (reciprocalProfile l) l := by
    convert ((hasDerivAt_arctan' _).comp l ((hasDerivAt_id' l).const_mul a).exp).div_const a using 1
    · rfl
    unfold reciprocalProfile
    rw [cosh_eq,exp_neg]
    change (2*((exp (a*l)+(exp (a*l))⁻¹)/2))⁻¹ = _
    field_simp
    ring
  rw [← intervalIntegral.integral_of_le (by linarith : -D/4 ≤ D/4)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun l _ => h l)
    ((show Continuous reciprocalProfile from by unfold reciprocalProfile; fun_prop (disch := intro x; exact mul_ne_zero (by norm_num) (cosh_pos _).ne')).intervalIntegrable _ _)]
  exact (sub_le_self _ (div_nonneg (arctan_nonneg.mpr (exp_pos _).le) ha.le)).trans
    (div_le_div_of_nonneg_right (arctan_lt_pi_div_two _).le ha.le)

private lemma pair_exp_bound {D l b s t : ℝ} (hl : 0 ≤ l) (hl' : l ≤ D/4)
    (hb : 0 ≤ b) (hd : 8000*b ≤ D)
    (hs : s^2 = (D/2-l)^2+D*b) (ht : t^2 = (D/2+l)^2+D*b) :
    (999/1000) * exp (-D) * exp (-2*b) * (2*cosh (1999/1000*l)) ≤
      exp (-2*s) + exp (-2*t) := by
  have h₁ : s ≤ D/2-l+b+l/2000 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (b+l/2000),mul_le_mul_of_nonneg_right hd hl,
      mul_le_mul_of_nonneg_right hl' hl]
  have h₂ : t ≤ D/2+l+b := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [mul_nonneg hl hb]
  let z := 1999/1000*l
  have hz : l ≤ z := by unfold z; linarith
  have e₁ := exp_le_exp.mpr (show -D + -2*b + z ≤ -2*s by unfold z;linarith)
  have e₂ := exp_le_exp.mpr (show -D + -2*b + (-z + -(l/1000)) ≤ -2*t by unfold z;linarith)
  rw [exp_add,exp_add] at e₁
  rw [exp_add,exp_add,exp_add] at e₂
  have h₃ : 999/1000 * (2*cosh z) ≤ exp z + exp (-z) * exp (-(l/1000)) := by
    rw [cosh_eq]
    have hm : exp (-z) * l ≤ exp z :=
      (mul_le_of_le_one_left hl (exp_le_one_iff.mpr (by linarith))).trans
        (by linarith [add_one_le_exp z])
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-(l/1000))) (exp_pos (-z)).le,
      exp_pos (-z)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ exp (-D)*exp (-2*b) by positivity)
  unfold z at *
  linarith only [h₄,e₁,e₂]

theorem hydrogenSum_cylinder {D : ℝ} (g : EquilateralTrimer D)
    (h : EquilateralTrimer D) (e : Equiv.Perm (Fin 3)) (he : h.position = g.position ∘ e)
    {l : ℝ} (hl : l ∈ Ioc (-D/4) (D/4)) {u : DiskPlane} (hd : 8000*‖u‖^2 ≤ D) :
    π⁻¹ * (999/1000 * exp (-D) * exp (-2*‖u‖^2) * (2*cosh (1999/1000*l))) ≤
      hydrogenSum g (pairChart h (u,l)) := by
  let x := pairChart h (u,l)
  unfold hydrogenSum
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pi_pos.le)
  rw [← Equiv.sum_comp e]
  change _ ≤ ∑ j, exp (-2*dist x ((g.position ∘ e) j))
  rw [← he,Fin.sum_univ_three,add_assoc]
  refine le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)
  obtain ⟨hl,hu⟩ := hl
  have hD : 0 ≤ D := by linarith
  have h₁ := pair_dist_one h hD (u,l)
  have h₂ := pair_dist_two h hD (u,l)
  rcases le_total 0 l with hp|hp
  · rw [add_comm]
    exact pair_exp_bound hp hu (sq_nonneg _) hd h₂ h₁
  have h' := pair_exp_bound (neg_nonneg.mpr hp) (by linarith : -l ≤ D/4)
    (sq_nonneg _) hd (s := dist x (h.position 1)) (t := dist x (h.position 2))
    (by rw [sub_neg_eq_add];exact h₁) (by rw [← sub_eq_add_neg];exact h₂)
  rwa [mul_neg,cosh_neg] at h'

theorem cylinder_resistance {D : ℝ} (hD : 0 < D) (u : DiskPlane)
    {w : ℝ → ℝ} (hm : AEStronglyMeasurable w (volume.restrict (Ioc (-D/4) (D/4))))
    (hw : ∀ᵐ l ∂volume.restrict (Ioc (-D/4) (D/4)),
      99/100 * π⁻¹ * exp (-D) * exp (-2*‖u‖^2) * (2*cosh (1999/1000*l)) ≤ w l) :
    (∀ᵐ l ∂volume.restrict (Ioc (-D/4) (D/4)), 0 < w l) ∧
    IntegrableOn (fun l => (w l)⁻¹) (Ioc (-D/4) (D/4)) ∧
    diskConductance D u * (∫ l in Ioc (-D/4) (D/4), (w l)⁻¹) ≤ D := by
  let c := 99/100 * π⁻¹ * exp (-D) * exp (-2*‖u‖^2)
  have hc : 0 < c := by unfold c;positivity
  have hp := hw.mono fun l h => lt_of_lt_of_le
    (mul_pos hc (mul_pos (by norm_num) (cosh_pos _))) h
  have hi : IntegrableOn (fun l => c⁻¹ * reciprocalProfile l) (Ioc (-D/4) (D/4)) := by
    apply Continuous.integrableOn_Ioc
    unfold reciprocalProfile
    fun_prop (disch := intro x; exact mul_ne_zero (by norm_num) (cosh_pos _).ne')
  have hle : ∀ᵐ l ∂volume.restrict (Ioc (-D/4) (D/4)), (w l)⁻¹ ≤ c⁻¹ * reciprocalProfile l := by
    filter_upwards [hw] with l h
    unfold reciprocalProfile
    rw [← mul_inv]
    simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hc (mul_pos (by norm_num) (cosh_pos _))) h
  have hj := hi.mono_nonneg hm.inv₀ (hp.mono fun _ h => (inv_pos.mpr h).le) hle
  refine ⟨hp,hj,?_⟩
  have hu := integral_mono_ae hj hi hle
  rw [integral_const_mul] at hu
  have ht := hu.trans (mul_le_mul_of_nonneg_left (reciprocalProfile_integral D hD)
    (inv_nonneg.mpr hc.le))
  unfold diskConductance
  apply (mul_le_mul_of_nonneg_left ht (show 0 ≤ 2/5 * D * exp (-D) * exp (-2*‖u‖^2) by positivity)).trans
  unfold c
  field_simp
  nlinarith [pi_lt_d4,pi_pos]

end MolecularGround.Fractional.Trimer
