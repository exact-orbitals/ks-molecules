module

public import MolecularGround.Fractional.TrimerBridgeProfile
public import MolecularGround.Fractional.TrimerTrialTails
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! A uniform integrable majorant for the scaled trial on each nearest-pair
cell in longitudinal and transverse coordinates. -/

open MeasureTheory Filter Topology Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

abbrev BridgePlane := DiskPlane × ℝ

def bridgeMajor (C : ℝ) (z : BridgePlane) :=
  (3456*C*exp (1/2)) * (exp (-(1/2)*‖z.1‖) * exp (-1*|z.2|))

theorem bridgeMajor_integrable (C : ℝ) : Integrable (bridgeMajor C) := by
  have h₁ : Integrable (fun u : DiskPlane => exp (-(1/2) * ‖u‖)) := by
    refine (integrable_fun_norm_addHaar volume (f := fun r : ℝ => exp (-(1/2)*r))).2 ?_
    simpa [DiskPlane] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (p := 1) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have h₂ : Integrable (fun l : ℝ => exp (-1 * |l|)) := by
    refine (integrable_fun_norm_addHaar volume (f := fun r : ℝ => exp (-1*r))).2 ?_
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 0) (p := 1) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  exact (h₁.mul_prod h₂).const_mul _

theorem second_distance_lower {D r : ℝ} (hD : 1 ≤ D) (z : BridgePlane) (hr : 0 ≤ r)
    (he : r^2 = (D/2 + |z.2|)^2 + D * ‖z.1‖^2) :
    |z.2| + (‖z.1‖-1)/2 ≤ 2*r-D := by
  have hp : 0 ≤ D := by linarith
  have h₁ : D/2 + |z.2| ≤ r := by
    nlinarith [abs_nonneg z.2,mul_nonneg hp (sq_nonneg ‖z.1‖)]
  have h₂ : (D+‖z.1‖-1)^2 ≤ (2*r)^2 := by
    nlinarith [mul_nonneg hp (abs_nonneg z.2),sq_nonneg |z.2|,
      mul_nonneg hp (sq_nonneg (‖z.1‖-1)),mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg ‖z.1‖),
      mul_nonneg hp (sq_nonneg ‖z.1‖),mul_nonneg hp (norm_nonneg z.1)]
  have h₃ : D+‖z.1‖-1 ≤ 2*r := by nlinarith [norm_nonneg z.1]
  linarith

theorem scaled_trial_domination {D C : ℝ} (g : EquilateralTrimer D)
    (hD : 1 ≤ D) (z : BridgePlane) (x : R3) (i : Fin 3) {r ν : ℝ}
    (hr : 0 ≤ r) (he : r^2 = (D/2 + |z.2|)^2 + D * ‖z.1‖^2)
    (hd : ∀ j, j ≠ i → r ≤ dist x (g.position j))
    (hp : 0 ≤ ν) (hc : 0 ≤ C) (hν : ν ≤ C * exp (-2*dist x (g.position i))) :
    ‖2 * exp D * (ν * trialSpeed g x)‖ ≤ bridgeMajor C z := by
  have hq : 0 ≤ trialSpeed g x := by unfold trialSpeed;positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (bridgeTrial_density_suppression g i x hd hp hν)
    (by positivity : 0 ≤ 2 * exp D)).trans ?_
  have h := second_distance_lower hD z hr he
  calc
    _ = 3456*C * exp (D + -2*r) := by rw [exp_add];ring
    _ ≤ 3456*C * exp (1/2 + (-(1/2)*‖z.1‖ + -1*|z.2|)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
    _ = _ := by rw [exp_add,exp_add];unfold bridgeMajor;ring

/-- The geometric and density inputs to domination on one chart. At
points outside its cell the pulled-back integrand is zero. -/
def BridgeCellBound {D : ℝ} (g : EquilateralTrimer D) (ρ : R3 → ℝ) (C : ℝ)
    (z : BridgePlane) (w : ℝ) : Prop :=
  w = 0 ∨ ∃ (x : R3) (i : Fin 3) (r : ℝ), x ∈ bridgeRegion g ∧ 0 ≤ r ∧
    r^2 = (D/2 + |z.2|)^2 + D * ‖z.1‖^2 ∧
    (∀ j, j ≠ i → r ≤ dist x (g.position j)) ∧
    ρ x ≤ C * exp (-2*dist x (g.position i)) ∧ w = 2*exp D*(ρ x * trialSpeed g x)

theorem bridgeCell_limit {D : ℕ → ℝ} (g : ∀ n, EquilateralTrimer (D n)) (ρ : ℕ → R3 → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hd : Tendsto D atTop atTop) (f : ℕ → BridgePlane → ℝ)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) volume)
    (hb : ∀ᶠ n in atTop, (∀ x, 0 ≤ ρ n x) ∧
      ∀ᵐ z, BridgeCellBound (g n) (ρ n) C z (f n z))
    (hl : ∀ᵐ z : BridgePlane, Tendsto (fun n => f n z) atTop (𝓝 (bridgeLimitProfile z.1 z.2))) :
    Tendsto (fun n => ∫ z, f n z) atTop (𝓝 (∫ u, ∫ l, bridgeLimitProfile u l)) := by
  have hbound : ∀ᶠ n in atTop, ∀ᵐ z, ‖f n z‖ ≤ bridgeMajor C z := by
    filter_upwards [hb,hd.eventually (eventually_ge_atTop 1)] with n h hD
    filter_upwards [h.2] with z hz
    rcases hz with h0|⟨x,i,r,_,hr,he,hj,hν,hf⟩
    · rw [h0,norm_zero];unfold bridgeMajor;positivity
    rw [hf]
    exact scaled_trial_domination (g n) hD z x i hr he hj (h.1 x) hc hν
  have hi : Integrable (fun z : BridgePlane => bridgeLimitProfile z.1 z.2) := by
    have hu : Integrable (fun u : DiskPlane => exp (-2 * ‖u‖ ^ 2)) :=
      Integrable.of_integral_ne_zero (transverse_gaussian.trans_ne (by positivity))
    exact (((hu.const_mul (2/π)).mul_const (1-(49/100:ℝ)^2))).mul_prod
      longitudinalProfile_integrable
  rw [← integral_prod _ hi]
  exact tendsto_integral_filter_of_dominated_convergence _ hm hbound (bridgeMajor_integrable C) hl


/-- Three nearest-pair charts in the unscaled density. The first comparison
includes the Jacobian and subdivision. The pointwise limits of density
and frame speed are stated separately. -/
def HasBridgeCharts {D : ℕ → ℝ} (g : ∀ n, EquilateralTrimer (D n)) (ρ : ℕ → R3 → ℝ) : Prop :=
  ∃ (C : ℝ) (f : Fin 3 → ℕ → BridgePlane → ℝ) (x : Fin 3 → ℕ → BridgePlane → R3),
    0 ≤ C ∧
    (∀ᶠ n in atTop, (∫ y in bridgeRegion (g n), ρ n y * trialSpeed (g n) y) ≤
      bridgeScale (D n) * ∑ i, ∫ z, f i n z) ∧
    ∀ i, (∀ᶠ n in atTop, AEStronglyMeasurable (f i n) volume ∧
      ∀ᵐ z, BridgeCellBound (g n) (ρ n) C z (f i n z)) ∧
      ∀ᵐ z : BridgePlane,
        (∀ᶠ n in atTop, f i n z = 2 * exp (D n) *
          (ρ n (x i n z) * trialSpeed (g n) (x i n z))) ∧
        Tendsto (fun n => exp (D n) * ρ n (x i n z)) atTop
          (𝓝 (π⁻¹ * exp (-2*‖z.1‖^2) * (2*cosh (2*z.2)))) ∧
        Tendsto (fun n => trialSpeed (g n) (x i n z)) atTop
          (𝓝 ((1-(49/100:ℝ)^2)/(cosh (2*z.2)+49/100)^2))

theorem HasBridgeCharts.upper {D : ℕ → ℝ} {g : ∀ n, EquilateralTrimer (D n)}
    (P : ∀ n, PhysicalPair (g n)) {t : ℕ → ℝ}
    (h : HasBridgeCharts g (fun n => (P n).density (t n)))
    (hd : Tendsto D atTop atTop) (ht : ∀ n, 0 ≤ t n) (ht' : ∀ n, t n ≤ 1) :
    ∀ᶠ n in atTop, bridgeTrialCost (g n) ((P n).density (t n)) ≤ 4657/1000 * bridgeScale (D n) := by
  obtain ⟨C,f,x,hc,he,hf⟩ := h
  let L := ∫ u, ∫ l, bridgeLimitProfile u l
  have hi (i : Fin 3) : Tendsto (fun n => ∫ z, f i n z) atTop (𝓝 L) := by
    refine bridgeCell_limit g (fun n => (P n).density (t n)) hc hd (f i)
      ((hf i).1.mono fun _ hn => hn.1)
      ((hf i).1.mono fun n hn => ⟨(P n).nonneg (ht n) (ht' n),hn.2⟩) ?_
    filter_upwards [(hf i).2] with z hz
    obtain ⟨ha,hρ,hq⟩ := hz
    have hL := (hρ.mul hq).const_mul 2
    have hLimit := hL.congr' (f₂ := fun n => f i n z)
      (ha.mono fun n hn => by dsimp only; rw [hn];ring)
    convert hLimit using 2
    unfold bridgeLimitProfile longitudinalProfile
    ring
  obtain ⟨b,hb,hb'⟩ := exists_between bridgeLimitProfile_margin
  have hh : Tendsto (fun n => ∑ i, ∫ z, f i n z) atTop (𝓝 (3*L)) := by
    simpa [Finset.sum_const,nsmul_eq_mul] using tendsto_finsetSum Finset.univ fun i _ => hi i
  have hε := PhysicalPair.eventually_trial_tails (sub_pos.mpr hb')
  filter_upwards [hd.eventually hε,hd.eventually (eventually_ge_atTop 0),
    hh.eventually (gt_mem_nhds hb),he] with n htail hD hsum hle
  have hp : 0 ≤ bridgeScale (D n) := by unfold bridgeScale;positivity
  have h₁ := htail _ (P n) _ (ht n) (ht' n)
  linarith [mul_le_mul_of_nonneg_left hsum.le hp]


/-- Sequence tests yield a common interval and threshold, with no choice
of physical pair depending on the mixing parameter. -/
theorem uniform_trial_of_charts
    (h : ∀ (D : ℕ → ℝ) (g : ∀ n, EquilateralTrimer (D n))
      (P : ∀ n, PhysicalPair (g n)) (t : ℕ → ℝ), Tendsto D atTop atTop →
      Tendsto t atTop (𝓝 0) → (∀ n, 0 ≤ t n) → (∀ n, t n ≤ 1) →
      HasBridgeCharts g (fun n => (P n).density (t n))) :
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
  obtain ⟨n,hu⟩ := ((h D g P t hd hz ht ht').upper P hd ht ht').exists
  exact (hh n).2.2.2.not_ge hu

end MolecularGround.Fractional.Trimer
