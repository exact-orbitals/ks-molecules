module

public import MolecularGround.Fractional.TrimerNeutralOrderedScalarGraph
public import MolecularGround.Fractional.TrimerLocalizedTrialGraphConsumer
public import MolecularGround.Fractional.TrimerLowSectorUpper

/-! The physical configuration graph estimate for the concrete localized trial. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.AtomicTrial

open LocalizedGap ReciprocalCrossing

private theorem signed_localizedSpinor {D R K : ℝ} (g : EquilateralTrimer D) (T : AtomicTrial R K)
    (b : ℝ) :
    T.localizedSpinor g (fun a => b • evenAssignmentAmplitude a) = b • evenOrderedTrial g T := by
  funext x
  simp only [evenOrderedTrial, Pi.smul_apply, localizedSpinor]
  rw [smul_comm b (1 / Real.sqrt 6 : ℝ)]
  apply congrArg ((1 / Real.sqrt 6 : ℝ) • ·)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_sub,smul_comm b (T.product g (siteOrder (i,false)) x),
    smul_comm b (T.product g (siteOrder (i,true)) x)]

private theorem signed_difference_norm {α H : Type*} [MeasureSpace α]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {b : ℝ} (hb : b = 1 ∨ b = -1) (f q : α → H) :
    eLpNorm (f - b • q) 2 volume = eLpNorm (q - b • f) 2 volume := by
  rcases hb with rfl|rfl
  · rw [one_smul, one_smul, ← eLpNorm_neg (q - f), neg_sub]
  · simp [sub_neg_eq_add,add_comm]

/-- The selected sign acts on the six unit amplitudes. The spinor graph error
uses the exact full spin normalization, rather than an additional premise
on the tagged trace. -/
theorem evenOrderedTrial_physical_graph {D K A : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap)
    (H : HeatResolvent g.molecule) (hD : 384 * G.R ≤ D) (hRadial : G.Radial)
    (P : G.BlockLabels g H hD) {s : State g.molecule 3} (hs : g.IsNeutralMember s)
    (hsE : |s.energy| ≤ 2) (hD₀ : 6 ≤ D) {T : AtomicTrial (D / 8) K}
    (hA : 0 ≤ A) (hT : AtomicProfile.Accurate T A) :
    ∃ v : Fin 3 × Bool → SpinAmplitude, (∀ a, ‖v a‖ = 1) ∧
      (∃ b : ℝ, |b| = 1 ∧ v = fun a => b • evenAssignmentAmplitude a) ∧
      IsTest (T.localizedSpinor g v) ∧
      (eLpNorm (s.spinor - T.localizedSpinor g v) 2 volume).toReal +
        (eLpNorm ((fun z => (2 * (g.molecule.coulombEnergy z - s.energy)) • s.spinor z) -
          Δ (T.localizedSpinor g v)) 2 volume).toReal ≤
      Real.sqrt 3 * ((20002 * (20001 / (1 / (16 * G.R)) + 20000) *
         (6 * (1 + AtomicProfile.residualConstant A 3))) / D ^ 2) := by
  obtain ⟨b,hb,hBound⟩ := evenOrderedTrial_scalar_graph g G H hD hRadial P hs hsE hD₀ hA hT
  let v := fun a => b • evenAssignmentAmplitude a
  let u := evenOrderedTrial g T
  let L := fun z => (2 * (g.molecule.coulombEnergy z - s.energy)) • s.spinor z
  have hu : IsTest u := evenOrderedTrial_test g T
  have hbAbs : |b| = 1 := by rcases hb with rfl|rfl <;> simp
  have hv (a) : ‖v a‖ = 1 := by
    change ‖b • evenAssignmentAmplitude a‖ = 1
    rw [norm_smul, evenAssignmentAmplitude_norm, Real.norm_eq_abs,hbAbs,mul_one]
  have hvEq : T.localizedSpinor g v = b • u := signed_localizedSpinor g T b
  have hvT : IsTest (T.localizedSpinor g v) := by
    rw [hvEq]
    exact ⟨hu.smooth.const_smul b,hu.compact.smul_left⟩
  refine ⟨v,hv,⟨b,hbAbs,rfl⟩,hvT,?_⟩
  let f := fun x => u x - b • s.spinor x
  let l := fun x => Δ u x - b • L x
  have hState := neutralSpinor_groundH2 hs.1
  have hf : HasH2Laplacian f
      (fun i x => partialDeriv i u x - b • s.spinorGradient i x) l :=
    hu.hasH2Laplacian_of_compact.sub (hState.const_smul b)
  have hAnti : IsAntisymmetric (fun σ x => f x σ) := by
    intro π σ
    filter_upwards [s.antisymmetric π σ] with x hx
    have h := evenOrderedTrial_exchange g T π σ x
    change u (permute π x) (σ ∘ π) = _ at h
    change u (permute π x) (σ ∘ π) - b • s.ψ (σ ∘ π) (permute π x) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) * (u x σ - b • s.ψ σ x)
    rw [h,hx,Complex.real_smul,Complex.real_smul]
    ring
  have hSpin (σ : Spins 3) (hσ : (Finset.univ.filter fun i => σ i = 0).card ≠ 2) :
      (fun x => f x σ) =ᵐ[volume] 0 := by
    filter_upwards [hs.2.2.2 σ hσ] with x hx
    change u x σ - b • s.ψ σ x = 0
    simp only [hx,Pi.zero_apply,smul_zero,sub_zero]
    exact evenOrderedTrial_fixed_spin g T σ hσ x
  obtain ⟨hLa,hLs⟩ := laplacian_fixed_spin (mol := g.molecule) hf hAnti hSpin
  have hMass := spinor_norm_of_fixed_spin hf.hasH1Gradient.memLp hAnti hSpin
  have hLap := spinor_norm_of_fixed_spin hf.memLp_laplacian hLa hLs
  have hEval (x : Config 3) :
    Δ u x evenSpinTag = Δ (fun y => evenOrderedTrial g T y evenSpinTag) x := by
    let P := (EuclideanSpace.proj (𝕜 := ℂ) evenSpinTag).restrictScalars ℝ
    exact (ContDiffAt.laplacian_CLM_comp_left (l := P)
      (hu.smooth.contDiffAt.of_le (by simp))).symm
  have hEvalF : (fun x => f x evenSpinTag) =
      (fun x => evenOrderedTrial g T x evenSpinTag) - (fun x => b • s.ψ evenSpinTag x) := rfl
  have hEvalL : (fun x => l x evenSpinTag) =
      Δ (fun x => evenOrderedTrial g T x evenSpinTag) -
        (fun x => b • ((2 * (g.molecule.coulombEnergy x - s.energy)) • s.ψ evenSpinTag x)) := by
    funext x
    change Δ u x evenSpinTag - _ = _
    rw [hEval]
    rfl
  have hΔ : Δ (T.localizedSpinor g v) = b • Δ u := by
    rw [hvEq]
    funext x
    exact InnerProductSpace.laplacian_smul b (hu.smooth.contDiffAt.of_le (by simp))
  rw [hΔ,hvEq,signed_difference_norm hb s.spinor u,signed_difference_norm hb L (Δ u)]
  change (eLpNorm f 2 volume).toReal + (eLpNorm l 2 volume).toReal ≤ _
  rw [hMass,hLap,hEvalF,hEvalL,← mul_add]
  exact mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _)


/-- The exact selected physical neutral has the configuration graph
approximation needed by the logarithmic-shell comparison. -/
theorem localizedTrialGraphApproximation : LocalizedTrialGraphApproximation := by
  obtain ⟨G,_,hRadial⟩ := exists_radialGap 0
  obtain ⟨K,A,_,hA,hAtomic⟩ := AtomicProfile.eventually_accurate
  obtain ⟨D₁,_,hLower⟩ := low_sector_lower (ε := 1) (by norm_num)
  obtain ⟨D₂,_,hUpper⟩ := low_sector_upper (ε := 1) (by norm_num)
  let B₀ := Real.sqrt 3 * (20002 * (20001 / (1 / (16 * G.R)) + 20000) *
    (6 * (1 + AtomicProfile.residualConstant A 3)))
  let B := max 66560 B₀
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 66560).trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  filter_upwards [hAtomic,eventually_ge_atTop (384 * G.R),eventually_ge_atTop (8 : ℝ),
    eventually_ge_atTop D₁,eventually_ge_atTop D₂] with D hAtom hD hD₀ hD₁ hD₂ g _ P
  obtain ⟨T,hT⟩ := hAtom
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
  obtain ⟨v,hv,_,hTest,hGraph⟩ := evenOrderedTrial_physical_graph g G H hD hRadial L P.hn hsE
    (by linarith only [hD₀]) hA hT
  refine ⟨D/8,K,T,v,by linarith only [hD₀],hv,?_,hTest,?_⟩
  · exact fun y => (hT.2.2.1 y).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · refine hGraph.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- The logarithmic-shell tagged approximation obtained from the actual
spin-selected ground state and the ordered compact atomic trial. -/
theorem localizedTrialApproximation : LocalizedTrialApproximation :=
  localizedTrialGraphApproximation.to_localizedTrialApproximation

end MolecularGround.Fractional.Trimer.AtomicTrial
