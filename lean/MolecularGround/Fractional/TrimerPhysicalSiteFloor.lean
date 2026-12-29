module

public import MolecularGround.Fractional.TrimerPhysicalMatching
public import MolecularGround.Fractional.TrimerLogBoundary
public import MolecularGround.Fractional.TrimerLocalizedTrialGraph
import all MolecularGround.Fractional.TrimerSiteFiberFloor

/-! The sitewise density floor across the inner, shell and matching regions, without changing the physical pair. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open ReciprocalCrossing AtomicTrial AtomicProfile

theorem eventually_physical_site_floor :
    ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D, (∀ j, ‖g.position j‖ ≤ D) →
    ∀ P : PhysicalPair g, ∀ᵐ x, ‖x‖ ≤ 12*D →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → ∀ i,
        exp (-2*dist x (g.position i)) / 128 ≤ P.density t x := by
  obtain ⟨K,A,_,hA,hT⟩ := eventually_accurate
  obtain ⟨C,hC,hdata⟩ := eventually_matching_data A
  obtain ⟨B,hB,hcmp⟩ := eventually_matching_compare hA hC
  obtain ⟨J,hJ,hj⟩ := localizedTrialApproximation.log_boundary
  obtain ⟨L,hL,hi⟩ := localizedTrialApproximation.inner
  filter_upwards [hT,hdata,hcmp,hj,hi,eventually_exterior_small hJ,eventually_exterior_small hB.le,
    eventually_shifted_weights (ε := 1/2) (by norm_num),eventually_ge_atTop (4*L+14),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with D hT hdata hcmp hj hi ej eb hw hd hl g hg P
  have hD : 0 < D := by linarith
  obtain ⟨T,ht⟩ := hT
  obtain ⟨ρ,hρ,hc,_⟩ := neutralSmoothDensityData P.hn.1
  obtain ⟨F,hF,hf,_⟩ := neutralPhysicalTaggedFiber_continuous P.hn.1 hρ hc
  obtain ⟨v,hv,_,hu⟩ := hcmp g hg P T ht F hF hf
  specialize hu (hdata g hg P T ht v hv F hF hf)
  have ho := T.vacancyFiber_orthonormal g v hv (by linarith)
  obtain ⟨R,K',S,z,hz,hR,hz'⟩ := hj g hg P
  filter_upwards [hf,hz',hi g hg P,taggedFiber_norm P.neutral] with x hxF hh hn hm hx t ht ht' i
  have hf₀ : exp (-dist x (g.position i)) / 8 ≤ ‖taggedFiber P.neutral x‖ := by
    by_cases hr : ∀ j, log D ≤ dist x (g.position j)
    · have hi' : dist x (g.position i) ≤ 13*D := by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hg i])
      have hr' : |shiftedSite g P.neutralRate x i - exp (-dist x (g.position i))| ≤
          (1/2) * exp (-dist x (g.position i)) := (hw g P _ (hl.trans (hr i)) hi').1
      have hv' : shiftedSite g P.neutralRate x i / 4 ≤ ‖taggedFiber P.neutral x‖ := by
        by_cases hnear : ∃ j, dist x (g.position j) ≤ log D + 1
        · exact component_floor _ (S.vacancyFiber_orthonormal g z hz hR) _ _
            ((hh hr hnear).trans (ej g hg x hx hr P.neutralRate)) i
        push Not at hnear
        have hband : x ∈ matchingBand g := by
          obtain ⟨j,hj⟩ := siteDistance_eq g x
          have hj' := hnear j
          rw [dist_eq_norm_sub,hj] at hj'
          rw [dist_eq_norm_sub] at hi'
          exact ⟨by linarith,by nlinarith [siteDistance_le g x i]⟩
        rw [← hxF]
        exact component_floor _ ho _ _ ((hu x hband).trans (eb g hg x hx hr P.neutralRate)) i
      linarith [(abs_le.mp hr').1]
    push Not at hr
    obtain ⟨j,hj⟩ := hr
    obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ
      (fun k => dist x (g.position k)) Finset.univ_nonempty
    have hkl := (hk j (Finset.mem_univ j)).trans hj.le
    have h₁ : 1/D ≤ exp (-dist x (g.position k)) := by
      simpa only [one_div,exp_neg,exp_log hD] using exp_le_exp.mpr (neg_le_neg hkl)
    have h₂ : L/D^2 ≤ 1/D/4 := by
      field_simp
      linarith
    have h₃ : exp (-dist x (g.position k))/2 ≤ exp (-dist x (g.position k))/√π :=
      div_le_div_of_nonneg_left (exp_pos _).le (sqrt_pos.mpr pi_pos)
        (by nlinarith [sq_sqrt pi_pos.le,pi_lt_four])
    linarith [hn k hkl,exp_le_exp.mpr (neg_le_neg (hk i (Finset.mem_univ i))),
      exp_pos (-dist x (g.position k))]
  have hn₀ := pow_le_pow_left₀ (by positivity) hf₀ 2
  rw [hm,div_pow,sq,← exp_add,show -dist x (g.position i) + -dist x (g.position i) =
    -2*dist x (g.position i) by ring] at hn₀
  unfold PhysicalPair.density
  linarith [mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-t by linarith)
    (contactSectorVectorDensity_nonneg P.neutral x),
    mul_nonneg ht (contactSectorVectorDensity_nonneg P.ion x)]

end MolecularGround.Fractional.Trimer
