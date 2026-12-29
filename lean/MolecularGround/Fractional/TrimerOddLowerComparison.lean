module

public import MolecularGround.Fractional.TrimerOddAngularCutoff
public import MolecularGround.Fractional.TrimerOddHalfBarrierRadial

/-! A finite inner collar is enough to compare the odd ratio with the
half-power barrier on an unbounded crossing patch. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

def unitDirection (x : R3) : R3 := ‖x‖⁻¹ • x

private theorem unitDirection_continuousOn :
    ContinuousOn unitDirection ({0}ᶜ : Set R3) :=
  (continuous_norm.continuousOn.inv₀ fun _ h => norm_ne_zero_iff.mpr h).smul continuousOn_id

def outerDirections (R : ℝ) (V : Set R3) : Set R3 :=
  {x | R < ‖x‖} ∩ unitDirection ⁻¹' V

theorem outerDirections_open {R : ℝ} (hR : 0 < R) {V : Set R3} (hV : IsOpen V) :
    IsOpen (outerDirections R V) :=
  (unitDirection_continuousOn.mono (fun _ h => norm_ne_zero_iff.mp
    (ne_of_gt (hR.trans h)))).isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm) hV

private theorem closed_outerDirections {R : ℝ} (hR : 0 < R) {L : Set R3} (hL : IsClosed L) :
    IsClosed ({x : R3 | R ≤ ‖x‖} ∩ unitDirection ⁻¹' L) :=
  (unitDirection_continuousOn.mono (fun _ h => norm_ne_zero_iff.mp
    (ne_of_gt (hR.trans_le h)))).preimage_isClosed_of_isClosed
      (isClosed_le continuous_const continuous_norm) hL

/-- The half-power drift bound and positive ratio imply a lower envelope
on smaller directions without a boundary condition at infinity. -/
theorem exists_oddRatio_inner_lower {κ p R₀ c C Z : ℝ} (hκ : 0 < κ) (hR₀ : 0 < R₀)
    (hc : 0 < c) (hC : 0 ≤ C) (hZ : 0 ≤ Z)
    {K V : Set R3} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {ρ A z q : R3 → ℝ}
    (hρ : Continuous ρ) (hρP : ∀ x, 0 < ρ x) (hρI : Integrable ρ)
    (hA : ContDiffOn ℝ ∞ A (outerDirections R₀ V))
    (hz : ContDiffOn ℝ ∞ z (outerDirections R₀ V))
    (hq : ContDiffOn ℝ ∞ q (outerDirections R₀ V))
    (hData : ∀ x ∈ outerDirections R₀ V,
      (A x)^2 = ρ x ∧ 0 < z x ∧ z x ≤ Z ∧ 0 < q x ∧ gaugeDrift A q x ≤ 0 ∧
      A x = carrierWeight κ p ‖x‖ * (z x)^2 ∧
      (c / (z x)^3 - C * z x) / ‖x‖^2 + oddBarrierGrad z x ^ 2 / z x ≤ gaugeDrift A z x) :
    ∃ R k : ℝ, 0 < k ∧ ∀ x, R ≤ ‖x‖ → unitDirection x ∈ K → k ≤ q x := by
  obtain ⟨α,L,J,J₀,hL,hLV,hJ,hJ₀,hα,hα0,hInner,hOuter,hDiff⟩ :=
    exists_oddAngularCutoff hK hV hKV (M := 1 + 2 * Z) (by positivity)
  obtain ⟨P,R,hP,hR,hPR,hBarrier⟩ := exists_oddHalfBarrier_nonnegDrift hc hC hZ hJ hJ₀ hκ
  let T := 1 + max R₀ (max R (2 * |p| / κ))
  have hTR₀ : R₀ < T := by dsimp [T]; linarith [le_max_left R₀ (max R (2 * |p| / κ))]
  have hTR : R < T := by
    dsimp [T]
    linarith [(le_max_left R (2 * |p| / κ)).trans (le_max_right R₀ (max R (2 * |p| / κ)))]
  have hTP : 2 * |p| / κ < T := by
    dsimp [T]
    linarith [(le_max_right R (2 * |p| / κ)).trans (le_max_right R₀ (max R (2 * |p| / κ)))]
  have hT : 0 < T := hR₀.trans hTR₀
  let Ω := outerDirections T V
  have hΩ : IsOpen Ω := outerDirections_open hT hV
  have hSub : Ω ⊆ outerDirections R₀ V := fun _ hx => ⟨hTR₀.trans hx.1,hx.2⟩
  have hOff : Ω ⊆ ({0}ᶜ : Set R3) := fun _ hx => norm_ne_zero_iff.mp (ne_of_gt (hT.trans hx.1))
  let u := fun x : R3 => 1 + P * ‖x‖⁻¹
  let w := fun x : R3 => carrierWeight κ p ‖x‖
  let b := fun x => 1 + u x * z x - α x
  have hu : ContDiffOn ℝ ∞ u Ω := (oddHalfBarrier_radial_contDiff P).mono hOff
  have hw : ContDiffOn ℝ ∞ w Ω :=
    (((contDiffOn_const.mul contDiffOn_norm).add (contDiffOn_const.mul contDiffOn_log_norm)).exp).mono hOff
  have hb : ContDiffOn ℝ ∞ b Ω := (contDiffOn_const.add (hu.mul (hz.mono hSub))).sub (hα.mono hOff)
  have hRad (x : R3) (hx : x ∈ Ω) : 1 ≤ u x ∧ u x ≤ 2 ∧
      (P * κ / 2) / ‖x‖^2 ≤ gaugeDrift w u x ∧ oddBarrierGrad u x ≤ P / ‖x‖^2 :=
    oddHalfBarrier_radial_bounds (p := p) hP.le hκ (hOff hx)
      (hPR.trans (hTR.le.trans hx.1.le)) (hTP.le.trans hx.1.le)
  have hbTop (x : R3) (hx : x ∈ Ω) : b x ≤ 1 + 2 * Z := by
    have h := hData x (hSub hx)
    have hU := (hRad x hx).2.1
    have H := mul_le_mul hU h.2.2.1 h.2.1.le (by norm_num : (0 : ℝ) ≤ 2)
    dsimp [b]
    linarith [hα0 x]
  have hbNonpos (x : R3) (hx : x ∈ Ω) (hDir : unitDirection x ∉ L) : b x ≤ 0 := by
    have h := hData x (hSub hx)
    have hU := (hRad x hx).2.1
    have H := mul_le_mul hU h.2.2.1 h.2.1.le (by norm_num : (0 : ℝ) ≤ 2)
    have hαM : α x = 1 + 2 * Z := hOuter x hDir
    dsimp [b]
    linarith
  have hDrift (x : R3) (hx : x ∈ Ω) : 0 ≤ gaugeDrift A b x := by
    obtain ⟨_,hzP,hzZ,_,_,hEq,hSource⟩ := hData x (hSub hx)
    obtain ⟨hu₁,hu₂,huEq,huG⟩ := hRad x hx
    obtain ⟨hαG,hαLap,hαRad⟩ := hDiff x (hOff hx)
    exact hBarrier hΩ (fun y hy => (hData y (hSub hy)).2.2.2.2.2.1)
      hw (hz.mono hSub) hu (hα.mono hOff) x hx (hTR.le.trans hx.1.le)
      (Real.exp_pos _) hzP hzZ hu₁ hu₂ hSource huEq huG hαLap hαG (hαRad κ p)
  let collar := ({x : R3 | T ≤ ‖x‖} ∩ unitDirection ⁻¹' L) ∩ Metric.closedBall 0 (T + 1)
  have hCollar : IsCompact collar :=
    (isCompact_closedBall 0 _).inter_left (closed_outerDirections hT hL.isClosed)
  have hCollarSub : collar ⊆ outerDirections R₀ V :=
    fun _ hx => ⟨hTR₀.trans_le hx.1.1,hLV hx.1.2⟩
  obtain ⟨m,hm,hLower⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ collar, m ≤ q x := by
    by_cases hne : collar.Nonempty
    · obtain ⟨x,hx,hmin⟩ := hCollar.exists_isMinOn hne (hq.continuousOn.mono hCollarSub)
      exact ⟨q x,(hData x (hCollarSub hx)).2.2.2.1,fun y hy => hmin hy⟩
    · exact ⟨1,one_pos,fun x hx => False.elim (hne ⟨x,hx⟩)⟩
  let a := m / (1 + 2 * Z)
  have hBpos : 0 < 1 + 2 * Z := by positivity
  have ha : 0 < a := div_pos hm hBpos
  have hSupport : closure {x ∈ Ω | q x < a * b x} ⊆ Ω := by
    refine ((closure_minimal ?_ (closed_outerDirections (R := T + 1) (by positivity) hL.isClosed))).trans ?_
    · intro x hx
      have hxΩ := hx.1
      have hqp := (hData x (hSub hxΩ)).2.2.2.1
      have hDir : unitDirection x ∈ L := by
        by_contra hn
        have h := mul_nonpos_of_nonneg_of_nonpos ha.le (hbNonpos x hxΩ hn)
        linarith [hx.2]
      refine ⟨?_,hDir⟩
      by_contra hn
      have hxc : x ∈ collar := ⟨⟨(show T < ‖x‖ from hxΩ.1).le,hDir⟩,by
        simpa [Metric.mem_closedBall,dist_zero_right] using (le_of_not_ge hn)⟩
      have hh := hLower x hxc
      have hBound := mul_le_mul_of_nonneg_left (hbTop x hxΩ) ha.le
      have haEq : a * (1 + 2 * Z) = m := div_mul_cancel₀ _ hBpos.ne'
      linarith [hx.2,haEq]
    · exact fun _ hx => ⟨(lt_add_one T).trans_le hx.1,hLV hx.2⟩
  have hAll := scaledBarrier_le_positiveRatio hΩ hρ hρP hρI (hA.mono hSub)
    (fun x hx => (hData x (hSub hx)).1) hb (hq.mono hSub)
    (fun x hx => (hData x (hSub hx)).2.2.2.1) (fun x hx => (hData x (hSub hx)).2.2.2.2.1)
    (fun x hx _ => hDrift x hx) ha hbTop hSupport ⟨0,fun h => hT.not_gt (by simpa only [norm_zero] using (show T < ‖(0 : R3)‖ from h.1))⟩
  refine ⟨T+1,a,ha,fun x hx hDir => ?_⟩
  have hxΩ : x ∈ Ω := ⟨(lt_add_one T).trans_le hx,hKV hDir⟩
  have hqA := hAll x hxΩ
  have hbOne : 1 ≤ b x := by
    have h := hInner x hDir
    have hp := mul_nonneg (zero_le_one.trans (hRad x hxΩ).1) (hData x (hSub hxΩ)).2.1.le
    dsimp [b]
    linarith
  exact (le_mul_of_one_le_right ha.le hbOne).trans hqA

end MolecularGround.Fractional.ReciprocalCrossing
