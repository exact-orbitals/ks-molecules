module

public import MolecularGround.Fractional.TrimerTrialRecenter
public import MolecularGround.Fractional.TrimerPhysicalTrialUpper

/-! Translation-uniform scalar density hypotheses for the trial cost.
Only a bounded multiple of the internuclear separation is needed. -/

open MeasureTheory Filter Topology Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open ReciprocalCrossing

variable {D : ℝ} (g : EquilateralTrimer D)

/-- A bounded window in centered coordinates. -/
def middleWindow :=
  {x : R3 | ‖x‖ ≤ 12*D ∧ ∀ j, D/4 ≤ dist x (g.position j)}

theorem bridgeRegion_subset_window (hD : 193 ≤ D) (hg : ∀ i, ‖g.position i‖ ≤ D) :
    bridgeRegion g ⊆ middleWindow g := by
  let R := ionThresholdRadius g.molecule (1/16)
  have he : R = ∑ a : Fin 3, (‖g.position a‖ + 64) := by
    change (∑ a : Fin 3, (‖g.position a‖ + (1:ℝ) / (1/16 / (3+1)))) = _
    norm_num
  have hr : |R| ≤ 3*D+192 := by
    rw [he,abs_of_nonneg (by positivity),Fin.sum_univ_three]
    linarith [hg 0,hg 1,hg 2]
  rintro x ⟨h₁,h₂⟩
  change ¬ 1 + |R| + 8*D ≤ ‖x‖ at h₂
  refine ⟨by linarith,fun j => le_of_not_gt fun hj => h₁ ?_⟩
  exact Set.mem_iUnion.mpr ⟨j,Metric.mem_closedBall.mpr hj.le⟩

/-- The ionic density is needed only up to a fixed multiplicative constant.
The neutral comparison error tends uniformly to zero. -/
def CenteredBridgeComparison : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D),
    (∀ j, ‖g.position j‖ ≤ D) → ∀ P : PhysicalPair g, ∀ᵐ x, x ∈ middleWindow g →
      |contactSectorVectorDensity P.neutral x / hydrogenSum g x - 1| ≤ ε ∧
      contactSectorVectorDensity P.ion x ≤ C * hydrogenSum g x

private theorem centered_estimates (h : CenteredBridgeComparison)
    {D : ℕ → ℝ} (g : ∀ n, EquilateralTrimer (D n)) (P : ∀ n, PhysicalPair (g n))
    (hD : Tendsto D atTop atTop) (hg : ∀ᶠ n in atTop, ∀ j, ‖(g n).position j‖ ≤ D n) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, (P n).bridgeBound (g n) C) ∧
    ∀ i, ∀ᵐ z : BridgePlane, Tendsto (fun n =>
      contactSectorVectorDensity (P n).neutral (chartAt (g n) i z) /
        hydrogenSum (g n) (chartAt (g n) i z)) atTop (𝓝 1) := by
  obtain ⟨C,hc,h⟩ := h
  have he (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ᵐ x, x ∈ bridgeRegion (g n) →
        |contactSectorVectorDensity (P n).neutral x / hydrogenSum (g n) x - 1| ≤ ε ∧
        contactSectorVectorDensity (P n).ion x ≤ C * hydrogenSum (g n) x := by
    filter_upwards [hD.eventually (h ε hε),hD.eventually (eventually_ge_atTop 193),hg]
      with n hn hd hpos
    filter_upwards [hn (g n) hpos (P n)] with x hx hx'
    exact hx (bridgeRegion_subset_window _ hd hpos hx')
  constructor
  · refine ⟨max 2 C,by positivity,?_⟩
    filter_upwards [he 1 one_pos] with n hn
    filter_upwards [hn] with x hx hx'
    have hp := hydrogenSum_pos (g n) x
    obtain ⟨h₁,h₂⟩ := hx hx'
    exact ⟨(div_le_iff₀ hp).mp (le_trans (by linarith [(abs_le.mp h₁).2] :
      contactSectorVectorDensity (P n).neutral x / hydrogenSum (g n) x ≤ 2)
      (le_max_left _ _)),h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)⟩
  intro i
  have ha (k : ℕ) : ∀ᵐ z : BridgePlane, ∀ᶠ n in atTop,
      |contactSectorVectorDensity (P n).neutral (chartAt (g n) i z) /
        hydrogenSum (g n) (chartAt (g n) i z) - 1| ≤ 1 / (k+1:ℝ) := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((he (1/(k+1:ℝ)) (by positivity)).and
      (hD.eventually (eventually_gt_atTop 0)))
    have hh : ∀ᵐ z : BridgePlane, ∀ n, N ≤ n → chartAt (g n) i z ∈ bridgeRegion (g n) →
        |contactSectorVectorDensity (P n).neutral (chartAt (g n) i z) /
        hydrogenSum (g n) (chartAt (g n) i z) - 1| ≤ 1/(k+1:ℝ) := by
      refine ae_all_iff.mpr fun n => ?_
      by_cases hn : N ≤ n
      · filter_upwards [(pairChart_quasi (pairLabels (g n) i) (hN n hn).2).ae (hN n hn).1]
          with z hz _ hx
        exact (hz hx).1
      exact ae_of_all _ fun _ h' => (hn h').elim
    filter_upwards [hh] with z hz
    filter_upwards [eventually_ge_atTop N,hD.eventually (eventually_activeCell i z)] with n hn ha'
    exact hz n hn (ha' (g n)).1
  filter_upwards [ae_all_iff.mpr ha] with z hz
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists
  filter_upwards [hz k] with n hn
  rw [Real.dist_eq]
  exact hn.trans_lt hk

theorem CenteredBridgeComparison.uniform_upper (h : CenteredBridgeComparison) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D)
      (P : PhysicalPair g) (t : ℝ), 0 ≤ t → t ≤ t₀ →
      bridgeTrialCost g (P.density t) ≤ 4657/1000 * bridgeScale D := by
  by_contra! hn
  have he (n : ℕ) : ∃ (D : ℝ) (g : EquilateralTrimer D) (P : PhysicalPair g) (t : ℝ),
      n ≤ D ∧ 0 ≤ t ∧ t ≤ 1/(n+1:ℝ) ∧
      4657/1000 * bridgeScale D < bridgeTrialCost g (P.density t) := by
    obtain ⟨D,hD,g,P,t,ht,ht',hu⟩ := frequently_atTop.1 (hn (1/(n+1:ℝ)) (by positivity)) n
    exact ⟨D,g,P,t,hD,ht,ht',hu⟩
  choose D g P t hh using he
  have hd : Tendsto D atTop atTop :=
    tendsto_atTop_mono (fun n => (hh n).1) tendsto_natCast_atTop_atTop
  have ht (n) := (hh n).2.1
  have ht' (n) : t n ≤ 1 := (hh n).2.2.1.trans (by
    rw [div_le_iff₀ (by positivity)];simp)
  have hz : Tendsto t atTop (𝓝 0) :=
    squeeze_zero ht (fun n => (hh n).2.2.1) tendsto_one_div_add_atTop_nhds_zero_nat
  let p (n) := (g n).position 0
  let G (n) := offset (g n) (p n)
  let Q (n) := (P n).shifted (p n)
  have hg : ∀ᶠ n in atTop, ∀ j, ‖(G n).position j‖ ≤ D n := by
    filter_upwards [hd.eventually (eventually_ge_atTop 0)] with n hn j
    change ‖(g n).position j - (g n).position 0‖ ≤ D n
    rw [← dist_eq_norm]
    by_cases hj : j = 0
    · rwa [hj,dist_self]
    exact ((g n).equilateral j 0 hj).le
  obtain ⟨hb,hN⟩ := centered_estimates h G Q hd hg
  obtain ⟨n,hu⟩ := ((physical_charts G Q t hd hz ht ht' hb hN).upper Q hd ht ht').exists
  rw [show bridgeTrialCost (G n) ((Q n).density (t n)) = bridgeTrialCost (g n) ((P n).density (t n))
    from (P n).cost_shifted (p n) (t n)] at hu
  exact (hh n).2.2.2.not_ge hu

end MolecularGround.Fractional.Trimer
