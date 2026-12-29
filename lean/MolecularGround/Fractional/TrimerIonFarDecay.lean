module

public import MolecularGround.Fractional.TrimerIonBridgePhysical
import all MolecularGround.Fractional.TrimerOverlapMaximum

/-! Faster ionic decay at each fixed separation, relative to the neutral threshold. -/

open Filter MeasureTheory Set Topology Real
open scoped ContDiff Laplacian Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

theorem ion_threshold_gap :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : PhysicalPair g),
      0 < P.neutralRate ∧ P.neutralRate^2/2 <
        (groundEnergy g.molecule 1).toReal - P.ion.energy := by
  obtain ⟨D₀,_,h⟩ := ionization_energy_bounds (ε := 1/4) (by norm_num)
  filter_upwards [eventually_ge_atTop D₀, eventually_ge_atTop (1 : ℝ),
    eventually_rates (ε := 1) (by norm_num)] with D hD h₁ hRate g P
  obtain ⟨E,hE,hi,hn⟩ := h D hD g
  have hp : 0 < D := by linarith
  have he₂ : E 2 = P.ion.energy := EReal.coe_injective ((hE 2).trans P.hi.1.2.symm)
  have he₃ : E 3 = P.neutral.energy := EReal.coe_injective ((hE 3).trans P.hn.1.2.symm)
  have hLower := (abs_le.mp hi).1
  have hUpper := (abs_le.mp hn).2
  obtain ⟨hκ,hκI,_,_⟩ := hRate g P
  constructor
  · linarith
  rw [hκI,← hE 1,EReal.toReal_coe,← he₂,← he₃]
  simp only [div_eq_mul_inv,one_mul] at hLower hUpper
  linarith only [hLower,hUpper,inv_pos.mpr hp]

/-- A radial exponential that is strictly between the two ionization
rates bounds the ionic root density outside a fixed sphere. -/
theorem ionFar_compare {D I a R M : ℝ} {g : EquilateralTrimer D}
    {ρ : R3 → ℝ} (hc : Continuous ρ) (hs : ContDiffOn ℝ ∞ ρ (range g.molecule.position)ᶜ)
    (hD : 0 ≤ D) (hg : ∀ i, ‖g.position i‖ ≤ D)
    (ha : 0 < a) (hR : D < R) (hI : a^2/2 + 3/(R-D) ≤ I)
    (hM : 0 ≤ M) (hB : ∀ x, ‖x‖ = R → √(ρ x) ≤ M)
    (hDecay : ∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → √(ρ x) < ε)
    (hw : ∀ η : R3 → ℝ, IsTest η → tsupport η ⊆ {y | 0 < siteDistance g y} →
      (∀ x, 0 ≤ η x) →
      (∫ y, 2 * (I - ∑ i, 1 / ‖y - g.position i‖) * √(ρ y) * η y) ≤
        ∫ y, Δ η y * √(ρ y)) :
    ∀ x, R ≤ ‖x‖ → √(ρ x) ≤ (M * exp (a*R)) * exp (-a*‖x‖) := by
  let c := M * exp (a*R)
  let u := fun y => √(ρ y)
  let b := fun y : R3 => c * exp (-a*‖y‖)
  let V := fun y : R3 => I - ∑ i, 1 / ‖y - g.position i‖
  let Ω := {y | 0 < siteDistance g y}
  let K := {y : R3 | R ≤ ‖y‖}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (siteDistance_continuous g)
  have hK : IsClosed K := isClosed_le continuous_const continuous_norm
  have hu : Continuous u := continuous_sqrt.comp hc
  have hb : Continuous b := by unfold b; fun_prop
  have hb0 (y : R3) (_hy : y ∈ K) : 0 ≤ b y := by unfold b c; positivity
  have hV : ContinuousOn V Ω := by
    apply continuousOn_const.sub
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.div
      (continuous_id.sub continuous_const).norm.continuousOn fun y hy => ?_
    exact (lt_of_lt_of_le hy (siteDistance_le g y i)).ne'
  intro x hx
  by_contra! h
  obtain ⟨y,hy,hPos,hMax⟩ := positive_global_max hK hu hb.continuousOn hb0 hDecay hx (sub_pos.mpr h)
  have hnB : ‖y‖ ≠ R := by
    intro he
    have hbM : b y = M := by dsimp [b,c]; rw [he,mul_assoc,← exp_add]; simp
    exact (not_le_of_gt (sub_pos.mp hPos)) (hbM ▸ hB y he)
  have hy' : R < ‖y‖ := lt_of_le_of_ne hy (Ne.symm hnB)
  have hy0 : 0 < ‖y‖ := by linarith
  have hyΩ : y ∈ Ω := by
    obtain ⟨i,hi⟩ := siteDistance_eq g y
    rw [show Ω = {y | 0 < siteDistance g y} from rfl, Set.mem_ofPred_eq,← hi]
    linarith [norm_sub_norm_le y (g.position i), hg i]
  have hCM : 0 < u y := (hb0 y hy).trans_lt (sub_pos.mp hPos)
  obtain ⟨hu₂,hLap⟩ := weak_to_positive_laplacian g hΩ hc hs
    (fun _ hy => hy) hV hw y hyΩ hCM
  have hFloor : a^2/2 ≤ V y := by
    have hsum : (∑ i, 1 / ‖y - g.position i‖) ≤ ∑ _i : Fin 3, 1/(R-D) := by
      refine Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le (by linarith) ?_
      linarith [norm_sub_norm_le y (g.position i), hg i]
    have hSum' : (∑ i, 1 / ‖y - g.position i‖) ≤ 3/(R-D) := by
      apply hsum.trans_eq
      simp [div_eq_mul_inv]
    dsimp [V]
    linarith only [hSum',hI]
  have hVpos : 0 < V y := lt_of_lt_of_le (by positivity) hFloor
  let f := fun x : R3 => exp (-a*‖x‖)
  have hf : ContDiffAt ℝ 2 f y :=
    (contDiffAt_const.mul (contDiffAt_id.norm ℝ (norm_pos_iff.mp hy0))).exp
  have hb₂ : ContDiffAt ℝ 2 b y := hf.const_smul c
  have hLapF : Δ f y = (a^2/2-a/‖y‖) * (2*f y) := by
    have h := carrierWeight_laplacian_half (κ := a) (p := 0) (norm_pos_iff.mp hy0)
    have hEq : (fun x : R3 => carrierWeight a 0 ‖x‖) = f := by
      funext x
      simp [f,carrierWeight]
    rw [hEq] at h
    exact (div_eq_iff (by dsimp [f]; positivity : (2 * f y) ≠ 0)).mp (by simpa using h)
  have hbLap : Δ b y ≤ 2 * V y * b y := by
    rw [show b = c • f by rfl,InnerProductSpace.laplacian_smul c hf,hLapF]
    simp only [Pi.smul_apply,smul_eq_mul]
    have hf0 : 0 ≤ f y := (exp_pos _).le
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    have hh : a^2/2 - a/‖y‖ ≤ V y :=
      (sub_le_self _ (div_nonneg ha.le hy0.le)).trans hFloor
    nlinarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hc0 hf0)]
  exact no_scalar_positive_max hu₂ hb₂ hLap hbLap hVpos (sub_pos.mp hPos)
    (hMax.isLocalMax (continuous_norm.continuousAt.preimage_mem_nhds (Ici_mem_nhds hy')))


theorem eventually_ionRoot_neutralCarrier_invSq :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), (∀ i, ‖g.position i‖ ≤ D) →
      ∀ (P : PhysicalPair g) {ρ : R3 → ℝ}, Continuous ρ →
      ρ =ᵐ[volume] densityOf P.ion.spinor →
      ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ x, R ≤ ‖x‖ →
        √(ρ x) ≤ C * (carrierWeight P.neutralRate (P.neutralRate⁻¹-1) ‖x‖ / ‖x‖^2) := by
  obtain ⟨M,hM,hBound⟩ := ionRootDensity_uniform
  obtain ⟨D₁,_,hE1⟩ := low_sector_lower (ε := 1) (by norm_num)
  obtain ⟨D₂,_,hE2⟩ := low_sector_upper (ε := 1) (by norm_num)
  filter_upwards [eventually_ge_atTop D₁,eventually_ge_atTop D₂,
    eventually_ge_atTop (128:ℝ),ion_threshold_gap] with D hD₁ hD₂ hD hGap g hg P ρ hρc hρ
  have hD0 : 0 < D := by linarith
  have hEL := (hE1 D hD₁ g).1
  have hEU := (hE2 D hD₂ g).1
  rw [← P.hi.1.2,EReal.coe_le_coe_iff] at hEL hEU
  have hD4 : (4:ℝ)/D ≤ 1 := (div_le_one hD0).mpr (by linarith)
  have hEnergy : |P.ion.energy| ≤ 2 := by
    simp only [div_eq_mul_inv,one_mul] at hEL hEU hD4
    exact abs_le.mpr ⟨by linarith only [hEL,hD4], by linarith only [hEU,inv_nonneg.mpr hD0.le]⟩
  let κ := P.neutralRate
  let p := κ⁻¹-1
  let I := (groundEnergy g.molecule 1).toReal - P.ion.energy
  obtain ⟨hκ,hI⟩ := hGap g P
  change 0 < κ at hκ
  change κ^2/2 < I at hI
  have hI0 : 0 < I := (by positivity : 0 < κ^2/2).trans hI
  have hroot : κ < √(2*I) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity : 0 ≤ √(2*I))
    rw [sq_sqrt (by positivity)]
    linarith
  let a := (κ + √(2*I))/2
  have ha : κ < a := by dsimp [a]; linarith
  have ha0 : 0 < a := hκ.trans ha
  have haI : a^2/2 < I := by
    have ha' : a < √(2*I) := by dsimp [a]; linarith
    have hs := pow_lt_pow_left₀ ha' ha0.le (by decide : (2:ℕ) ≠ 0)
    rw [sq_sqrt (by positivity)] at hs
    linarith
  let R := D + 3/(I-a^2/2) + 1
  have hRD : D < R := by dsimp [R]; linarith [div_pos (by norm_num : 0 < (3:ℝ)) (sub_pos.mpr haI)]
  have hIR : a^2/2 + 3/(R-D) ≤ I := by
    have hdiff : 0 < I-a^2/2 := sub_pos.mpr haI
    have hR0 : 0 < R-D := sub_pos.mpr hRD
    have hd : 3/(I-a^2/2) ≤ R-D := by dsimp [R]; linarith
    have hm := (div_le_iff₀ hdiff).mp hd
    have hh := (div_le_iff₀ hR0).mpr (show 3 ≤ (I-a^2/2)*(R-D) by linarith only [hm])
    linarith
  obtain ⟨ρ',hρ',hc,_,hs,_,hDecay,hw⟩ := ionNormWeakLower g P.ion P.hi.1
  have hEq : ρ' = ρ := Measure.eq_of_ae_eq (hρ'.trans hρ.symm) hc hρc
  subst ρ'
  have hFar := ionFar_compare hρc hs hD0.le hg ha0 hRD hIR hM.le
    (fun x _ => hBound g P.ion P.hi.1 P.hi.1.1 hEnergy hρ hρc x) hDecay hw
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2-p) (a-κ) (sub_pos.mpr ha)
  have he := ht.eventually (eventually_le_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨T,hT⟩ := eventually_atTop.1 he
  let C := M * exp (a*R)
  refine ⟨C,max (max T R) 1,by dsimp [C]; positivity,by positivity,?_⟩
  intro x hx
  let r := ‖x‖
  have hr : 0 < r := zero_lt_one.trans_le ((le_max_right _ _).trans hx)
  have hRr : R ≤ r := (le_max_right T R).trans ((le_max_left _ _).trans hx)
  have hTr : T ≤ r := (le_max_left T R).trans ((le_max_left _ _).trans hx)
  have hh := hT r hTr
  have hcomp : exp (-a*r) ≤ carrierWeight κ p r / r^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    unfold carrierWeight
    have hscale := mul_le_mul_of_nonneg_right hh (exp_pos (-κ*r + p * log r)).le
    rw [one_mul,rpow_def_of_pos hr,← exp_add,← exp_add,
      show log r*(2-p) + -(a-κ)*r + (-κ*r+p*log r) = -a*r + 2*log r by ring,
      exp_add, show exp (2*log r) = r^2 by rw [mul_comm, ← rpow_def_of_pos hr, rpow_two]] at hscale
    exact hscale
  exact (hFar x hRr).trans (mul_le_mul_of_nonneg_left hcomp (mul_nonneg hM.le (exp_pos _).le))

end MolecularGround.Fractional.ReciprocalCrossing
