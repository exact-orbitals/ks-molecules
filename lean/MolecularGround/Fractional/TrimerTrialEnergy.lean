module

public import MolecularGround.Fractional.TrimerTrialLipschitz
public import MolecularGround.Fractional.TrimerPhysicalSites
public import MolecularGround.Fractional.TrimerBridgeCap
public import MolecularGround.Fractional.FiniteContactSquareRoot

/-! Exact excess energy of the physical trial, with its orbital factor. -/

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {D t : ℝ} {g : EquilateralTrimer D}

namespace Trimer.PhysicalPair

private lemma ground_root {n : ℕ} (u : State g.molecule (n+1)) (hn : n < 3) (hu : u.IsGround) :
    ∃ ds, HasH1Gradient (fun x => √(contactSectorVectorDensity u x)) ds := by
  have hd : IsGroundDensity g.molecule (n+1) (contactSectorVectorDensity u) := by
    refine ⟨_,fun _ => u,?_,hasSum_ite_eq (0:ℕ) (1:ℝ),fun _ => hu,
      contactSectorVectorDensity_integrable _,fun A hA => ?_⟩
    · intro k; split <;> norm_num
    rw [setIntegral_contactSectorVectorDensity _ hA]
    exact (hasSum_ite_eq (0:ℕ) (u.electronsIn A)).congr_fun fun k => by split <;> simp
  have hb : groundEnergy g.molecule (n+1) < groundEnergy g.molecule n :=
    groundEnergy_strictBinding _ _ (by
      rw [Molecule.totalCharge];change _ < ∑ _ : Fin 3, (1:ℝ);norm_num;exact_mod_cast hn)
  obtain ⟨r,he,hr⟩ := groundDensityRegular _ _ hb _ hd
  obtain ⟨ds,hs⟩ := hr.sqrt_memH1
  exact ⟨ds,hs.congr_ae (he.symm.mono fun _ h => congrArg Real.sqrt h)⟩

theorem root_gradient (P : Trimer.PhysicalPair g) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ ds, HasH1Gradient (fun x => √(P.density t x)) ds := by
  let d : Fin 2 → R3 → ℝ := ![contactSectorVectorDensity P.neutral,contactSectorVectorDensity P.ion]
  let w : Fin 2 → ℝ := ![1-t,t]
  have hd (i : Fin 2) (x : R3) : 0 ≤ d i x := by
    fin_cases i <;> exact contactSectorVectorDensity_nonneg _ _
  have hw (i : Fin 2) : 0 ≤ w i := by
    fin_cases i
    · exact sub_nonneg.mpr ht'
    exact ht
  have hg (i : Fin 2) : ∃ ds, HasH1Gradient (fun x => √(d i x)) ds := by
    fin_cases i
    · exact ground_root P.neutral (by decide) P.hn.1
    exact ground_root P.ion (by decide) P.hi.1
  simpa [Fin.sum_univ_two,w,d,density] using rootGradient_weighted_sum hd hw hg

end Trimer.PhysicalPair

def bridgeTrialCost (g : EquilateralTrimer D) (ρ : R3 → ℝ) : ℝ :=
  ∫ x, ρ x * ∑ i, ‖partialDeriv i (bridgeTrialUnit g) x‖ ^ 2

theorem bridgeTrial_orbital_factor {ρ : R3 → ℝ} (hp : ∀ x, 0 ≤ ρ x)
    {ds : Fin 3 → R3 → ℝ} (hs : HasH1Gradient (fun x => √(ρ x)) ds)
    (hGram : ∀ z : BridgeTrialSpace, (∫ x, ρ x * ⟪z, bridgeTrialUnit g x⟫_ℝ ^ 2) ≤ 2 * ‖z‖ ^ 2) :
    ∃ (W : R3 → OrbitalFactorSpace) (G : Fin 3 → R3 → OrbitalFactorSpace) (K : ℝ),
      IsFactor W G ρ K ∧ 2*K - (∫ x, ∑ i, ds i x ^ 2) ≤ bridgeTrialCost g ρ := by
  let V := bridgeTrialUnit g
  let G (i : Fin 3) (x : R3) := √(ρ x) • partialDeriv i V x + ds i x • V x
  let K : ℝ := 1/2 * ∑ i, ∫ x, ‖G i x‖ ^ 2
  have hV : HasH1Gradient (fun x => √(ρ x) • V x) G := bridgeTrial_root_gradient g hs
  have hf : IsFactor (fun x => √(ρ x) • V x) G ρ K :=
    isFactor_of_normalized_gram_bound hV hp (ae_of_all _ (norm_bridgeTrialUnit g)) le_rfl hGram
  obtain ⟨X,T,hd,ht,hT⟩ := exists_densityMatrix_of_factor hf rfl
  obtain ⟨W,dW,hW,_⟩ := X.exists_factor hd ht
  refine ⟨W,dW,T,hW,?_⟩
  have he : (fun x => ρ x * ∑ i, ‖partialDeriv i V x‖ ^ 2) =ᵐ[volume]
      fun x => (∑ i, ‖G i x‖ ^ 2) - ∑ i, ds i x ^ 2 := by
    filter_upwards [ae_all_iff.mpr (bridgeTrial_tangent g)] with x hx
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ho : ⟪partialDeriv i V x,V x⟫_ℝ = 0 := (real_inner_comm _ _).trans (hx i)
    rw [show G i x = _ from rfl,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      ho,norm_smul,norm_smul,show ‖V x‖ = 1 from norm_bridgeTrialUnit g x]
    simp only [Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt (hp x)]
    ring
  have hi (i) : Integrable (fun x => ‖G i x‖ ^ 2) :=
    (hV.memLp_gradient i).integrable_norm_pow two_ne_zero
  unfold bridgeTrialCost
  rw [integral_congr_ae he,integral_sub (integrable_finsetSum _ fun i _ => hi i)
    (integrable_finsetSum _ fun i _ => (hs.memLp_gradient i).integrable_sq),
    integral_finsetSum _ (fun i _ => hi i)]
  unfold K at hT
  linarith

theorem Trimer.PhysicalPair.eventually_trial_factor :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : Trimer.PhysicalPair g)
      (t : ℝ), 0 ≤ t → t ≤ 1/4000 →
      ∀ (ρ : R3 → ℝ), ρ =ᵐ[volume] P.density t → (∀ x, 0 ≤ ρ x) →
      ∀ ds, HasH1Gradient (fun x => √(ρ x)) ds →
      ∃ (W : R3 → OrbitalFactorSpace) (G : Fin 3 → R3 → OrbitalFactorSpace) (K : ℝ),
        IsFactor W G ρ K ∧ 2*K - (∫ x, ∑ i, ds i x ^ 2) ≤ bridgeTrialCost g ρ := by
  filter_upwards [Trimer.PhysicalPair.eventually_trial_cap] with D h g P t ht ht' ρ he hp ds hs
  refine bridgeTrial_orbital_factor hp hs fun z => ?_
  refine le_trans (le_of_eq (integral_congr_ae ?_)) ((h g P t ht ht').1 z)
  exact he.mono fun x hx => by simp only [hx]

end MolecularGround.Fractional
