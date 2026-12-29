module

public import MolecularGround.Fractional.TrimerMatchingVector
public import MolecularGround.Fractional.TrimerLocalizedTrialGraph

/-! Uniform matching at the inner sphere with the exact physical phase retained. -/

open Filter MeasureTheory Real
open scoped InnerProductSpace ENNReal ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.AtomicTrial

open LocalizedGap ReciprocalCrossing AtomicProfile

theorem eventually_matching_graph {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D)
      (P : PhysicalPair g) {K : ℝ} (T : AtomicTrial (D/8) K), Accurate T A →
      ∀ F : R3 → TaggedSpace 2, Continuous F → F =ᵐ[volume] taggedFiber P.neutral →
      ∃ (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1),
        (∃ b : ℝ, |b| = 1 ∧ v = fun a => b • evenAssignmentAmplitude a) ∧
        ∀ x, ‖F x - T.localizedFiber g v hv x‖ ≤ B/D^2 := by
  obtain ⟨C,hC,hGraph⟩ := exists_neutralTaggedTrialTrace
  obtain ⟨G,_,hRadial⟩ := exists_radialGap 0
  obtain ⟨D₁,_,hLower⟩ := low_sector_lower (ε := 1) (by norm_num)
  obtain ⟨D₂,_,hUpper⟩ := low_sector_upper (ε := 1) (by norm_num)
  let B₀ := Real.sqrt 3 * (20002 * (20001 / (1 / (16 * G.R)) + 20000) *
    (6 * (1 + AtomicProfile.residualConstant A 3)))
  let B := max 66560 B₀
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 66560).trans (le_max_left _ _)
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  filter_upwards [ eventually_ge_atTop (384 * G.R),eventually_ge_atTop (8 : ℝ),
    eventually_ge_atTop D₁,eventually_ge_atTop D₂] with D hD hD₀ hD₁ hD₂ g P K T hT F hcF hf
  obtain ⟨H⟩ := exists_heatResolvent g.molecule
  obtain ⟨L⟩ := G.block_labels g H hD hRadial
  have hEL := (hLower D hD₁ g).2
  have hEU := (hUpper D hD₂ g).2
  rw [← P.hn.1.2,EReal.coe_le_coe_iff] at hEL hEU
  have hDpos : 0 < D := by linarith only [hD₀]
  have hA₁ : 4 / D ≤ (1 : ℝ) / 2 := (div_le_iff₀ hDpos).2 (by linarith only [hD₀])
  have hA₂ : 1 / D ≤ (3 : ℝ) / D := div_le_div_of_nonneg_right (by norm_num) hDpos.le
  have hsE : |P.neutral.energy| ≤ 2 := by
    apply abs_le.mpr
    exact ⟨by linarith only [hEL,hA₁,show 4 / D = 3 / D + 1 / D by ring],
      by linarith only [hEU,hA₂]⟩
  obtain ⟨v,hv,hphase,hTest,hErr⟩ := evenOrderedTrial_physical_graph g G H hD hRadial L P.hn hsE
    (by linarith only [hD₀]) hA hT
  have hGround : P.neutral.IsGround := P.hn.1
  obtain ⟨ρ,hρ,hc,_,_,_⟩ := neutralSmoothDensityData hGround
  obtain ⟨F',hc',hF,hE⟩ := hGraph hGround hρ hc hTest
  have hTrial (x : R3) : Real.sqrt (3 : ℝ) • smoothTaggedFiber (0 : Fin 3) hTest x =
      T.localizedFiber g v hv x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (Real.sqrt (3 : ℝ)) (smoothTaggedFiber (0 : Fin 3) hTest x),
      smoothTaggedFiber_coe (0 : Fin 3) hTest x,T.localizedFiber_coe g v hv x] with z h₁ h₂ h₃
    rw [h₁, Pi.smul_apply,h₂,h₃]
  refine ⟨v,hv,hphase,fun x => ?_⟩
  rw [Measure.eq_of_ae_eq (hf.trans hF.symm) hcF hc',← hTrial]
  refine (hE x).2.trans ((mul_le_mul_of_nonneg_left hErr hC).trans ?_)
  rw [← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hC) (sq_nonneg _)

theorem eventually_matching_inner {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D)
      (P : PhysicalPair g) {K : ℝ} (T : AtomicTrial (D/8) K), Accurate T A →
      ∀ F : R3 → TaggedSpace 2, Continuous F → F =ᵐ[volume] taggedFiber P.neutral →
      ∃ (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1),
        (∃ b : ℝ, |b| = 1 ∧ v = fun a => b • evenAssignmentAmplitude a) ∧
        ∀ x, siteDistance g x = log D+1/2 →
          ‖F x - T.matchingVector g v hv P.neutralRate x‖ ≤ C * taggedCorrection g P.neutralRate x := by
  obtain ⟨B,hB,he⟩ := eventually_matching_graph hA
  refine ⟨(B+3*(66560+1))*(2*exp 1),by positivity,?_⟩
  filter_upwards [he,eventually_log_correction_floor,eventually_rates (ε := 1/39) (by norm_num),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with D ht hc hk hl hd g P K T hT F hF hf
  obtain ⟨v,hv,hphase,h₁⟩ := ht g P T hT F hF hf
  obtain ⟨hk₀,_,hk',_⟩ := hk g P
  refine ⟨v,hv,hphase,fun x hx => ?_⟩
  have hp : 0 < D := by linarith
  have hl₀ : 0 < log D := by linarith
  have hr (i) : log D ≤ dist x (g.position i) := by
    rw [dist_eq_norm_sub];linarith [siteDistance_le g x i]
  have hr' (i) : dist x (g.position i) ≤ 13*D := by
    rw [dist_eq_norm_sub];linarith [siteDistance_upper g x i,log_le_sub_one_of_pos hp]
  obtain ⟨j,hj⟩ := siteDistance_eq g x
  have hj' : dist x (g.position j) ≤ log D + 1 := by rw [dist_eq_norm_sub];linarith
  have h₂ := local_trial_shift (B := 66560) (x := x) (hu := hT.2.2.1) T g P v hv (by linarith) hp hl hk₀ hk' hr hr'
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (h₁ x) h₂).trans ?_)
  rw [mul_assoc (B+3*(66560+1))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hc g P x hr ⟨j,hj'⟩) (by positivity))
  have hh : 1/D^2 ≤ 1/(D*log D) := one_div_le_one_div_of_le (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le])
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left hh hB]

end MolecularGround.Fractional.Trimer.AtomicTrial
