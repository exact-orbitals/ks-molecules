module
public import MolecularGround.Analysis.PairLeadingExplicit
public import MolecularGround.Analysis.PairTauShiftCoefficients
public import MolecularGround.Analysis.PairContinuationHomogeneity
public import MolecularGround.Analysis.PairBoundedContinuation
open Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

lemma pairLeadingReducedFactor_zero {m : ℕ} {D d : ℝ} (j : ℕ)
    (a : Config m×Config 1) :
    pairLeadingReducedFactor D d j (a,0)=1 := by
  simp [pairLeadingReducedFactor,pairPhaseRegularUnit]

lemma pairLeadingReducedFactor_tendsto_zero {m : ℕ} {D d : ℝ} (hD : 0<D) (hd : 0<d) (j : ℕ)
    {a : Config m×Config 1} (ha : a∈pairNonparallel m) :
    Tendsto (fun t=>pairLeadingReducedFactor D d j (a,t)) (𝓝[>] 0) (𝓝 1) := by
  have h := (pairLeadingReducedFactor_analyticAt hD hd j ha le_rfl (div_pos hd hD)).continuousAt.comp
    (continuous_const.prodMk continuous_id).continuousAt
  have h' : Tendsto (fun t=>pairLeadingReducedFactor D d j (a,t)) (𝓝[>] 0)
      (𝓝 (pairLeadingReducedFactor D d j (a,0))) := h.continuousWithinAt
  simpa only [pairLeadingReducedFactor_zero] using h'

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The true order-zero shifted polynomial on the entire ratio
interval. Every scalar coefficient is admissible, has globally
homogeneous angular dependence, and the leading limit is the
projected n=0 coefficient. -/
theorem SecondExpansion.exists_leading_shiftPolynomial (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume)
    {V : Set (Config m×Config 1)} (hV : V⊆((C ×ˢ {0}ᶜ) ∩ pairNonparallel m))
    (F : (Config m×Config 1)×ℝ→ℝ→ℂ)
    (hF : IsPairAdmissiblePolynomial V (slow.rate/D) F 0)
    (he : ∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • F (a,t) τ =
        pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly φ 0 n a.1 a.2) t) :
    ∃ N : ℕ,∃ J : Fin (N+1)→(Config m×Config 1)×ℝ→ℝ→ℂ,
      (∀ k,IsPairAdmissiblePolynomial V (slow.rate/D) (J k) 0) ∧
      (∀ k (s t : ℝ),0<s → 0<t → ∀ a r τ,J k ((s•a.1,t•a.2),r) τ=J k (a,r) τ) ∧
      (∀ a∈V,∀ t∈Set.Ioo 0 (slow.rate/D),∀ τ lam : ℝ,
        (∑ k : Fin (N+1),lam^k.val • J k (a,t) τ)=F (a,t) (τ+lam)) ∧
      ∀ a∈V,∀ τ,Tendsto (fun t=>J 0 (a,t) τ) (𝓝[>] 0)
        (𝓝 (pairLogEval 0 τ (E.shiftedLogPoly φ 0 0 a.1 a.2))) := by
  let V₀ := (C ×ˢ ({0}ᶜ : Set (Config 1)))∩pairNonparallel m
  let u : Config m×Config 1 → Config m×Config 1 := fun a=>(pairUnit a.1,pairUnit a.2)
  let N := E.projectedLogDegreeBound slow.index slow.index
  let c (j : Fin (N+1)) (a : Config m×Config 1) :=
    (E.shiftedLogPoly φ 0 0 a.1 a.2).coeff (pairLogMonomial 0 j.val)
  let g (j : Fin (N+1)) (p : (Config m×Config 1)×ℝ) :=
    (pairLeadingReducedFactor D slow.rate slow.index (u p.1,p.2):ℂ)*c j (u p.1)
  have hV₀ : IsOpen V₀ := (hC.isOpen.prod isClosed_singleton.isOpen_compl).inter (pairNonparallel_open m)
  have hu : Set.MapsTo u V V₀ := fun a ha=>by
    have h := pairUnit_mem_pairNonparallel (hV ha).2
    exact ⟨⟨hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 (hV ha).2.1)) _ (hV ha).1.1,h.2.1⟩,h⟩
  have hc (j : Fin (N+1)) : ContDiffOn ℝ ∞ (c j) V₀ :=
    ((E.projectedLogPoly_smooth φ slow.index slow.index) (pairLogMonomial 0 j.val)).mono Set.inter_subset_left
  have hg (j : Fin (N+1)) : IsPairAdmissibleRatio V (slow.rate/D) (g j) 0 :=
    (pairLeadingReduced_admissible hD slow.rate_pos slow.index hV₀ Set.inter_subset_right _ (hc j)).comp_analyticAt
      (fun a ha=>analyticAt_pairUnit_prod (hV ha).2) hu
  let J := fun k : Fin (N+1)=>pairTauShiftCoeff g k.val
  have hFsum (a : Config m×Config 1) (ha : a∈V) (t : ℝ) (ht : t∈Set.Ioo 0 (slow.rate/D)) (τ : ℝ) :
      (∑ j : Fin (N+1),τ^j.val • g j (a,t))=F (a,t) τ := by
    have hunit : E.shiftedLogPoly φ 0 0 (u a).1 (u a).2=E.shiftedLogPoly φ 0 0 a.1 a.2 :=
      E.shiftedLogPoly_unit φ hφ 0 0 hC hm (hV ha).1.1 (hV ha).1.2
    have hfac : pairLeadingReducedFactor D slow.rate slow.index (u a,t)=
        pairLeadingReducedFactor D slow.rate slow.index (a,t) := by
      simp only [pairLeadingReducedFactor,pairPhaseRegularUnit,pairPhaseNormalizedRegular,
        pairCrossNormalizedJoint,u,pairUnit_eq_self _ (pairUnit_norm _ (hV ha).2.1),
        pairUnit_eq_self _ (pairUnit_norm _ (hV ha).2.2.1)]
    rw [E.leading_continuation_formula hD hC hm levels inverse φ hφ hV F hF he ha ht τ]
    have hN : (E.shiftedLogPoly φ 0 0 a.1 a.2).totalDegree≤N := by
      simpa only [N,shiftedLogPoly,Nat.add_zero] using E.projectedLogPoly_degree φ slow.index slow.index a.1 a.2
    rw [pairLogEval_zero_inner_grid _ hN,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [g,c,hfac,hunit,Complex.real_smul,Complex.ofReal_pow]
    ring
  refine ⟨N,J,fun k=>pairTauShiftCoeff_admissible hg k.val,?_,?_,?_⟩
  · intro k s t hs ht a r τ
    simp only [J,pairTauShiftCoeff,g,u,pairUnit_smul hs,pairUnit_smul ht]
  · intro a ha t ht τ lam
    rw [show (∑ k : Fin (N+1),lam^k.val • J k (a,t) τ)=_ from pairTauShiftCoeff_sum g (a,t) τ lam]
    exact hFsum a ha t ht (τ+lam)
  · intro a ha τ
    have hne : u a∈pairNonparallel m := (hu ha).2
    have hfac := pairLeadingReducedFactor_tendsto_zero hD slow.rate_pos slow.index hne
    have hpol : ∀ j : Fin (N+1), Tendsto (fun t=>τ^j.val • g j (a,t)) (𝓝[>] 0)
        (𝓝 (τ^j.val • c j (u a))) := by
      intro j
      have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp hfac).mul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ=>c j (u a)) (𝓝[>] 0) (𝓝 (c j (u a))))
      have h2 : Tendsto (fun t=>g j (a,t)) (𝓝[>] 0) (𝓝 (c j (u a))) := by
        simpa [g] using h1
      exact tendsto_const_nhds.smul h2
    have h := LaurentLogSeries.tendsto_finite_sum Finset.univ (fun (j : Fin (N+1)) t=>τ^j.val • g j (a,t))
      (fun j=>τ^j.val • c j (u a)) (fun j _=>hpol j)
    have hN : (E.shiftedLogPoly φ 0 0 a.1 a.2).totalDegree≤N := by
      simpa only [N,shiftedLogPoly,Nat.add_zero] using E.projectedLogPoly_degree φ slow.index slow.index a.1 a.2
    have hunit := E.shiftedLogPoly_unit φ hφ 0 0 hC hm (hV ha).1.1 (hV ha).1.2
    rw [pairLogEval_zero_inner_grid _ hN]
    have htarget : (∑ j : Fin (N+1),τ^j.val • c j (u a)) =
        ∑ j : Fin (N+1),(E.shiftedLogPoly φ 0 0 a.1 a.2).coeff (pairLogMonomial 0 j.val)*(τ:ℂ)^j.val := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [c]
      rw [show E.shiftedLogPoly φ 0 0 (u a).1 (u a).2 =
        E.shiftedLogPoly φ 0 0 a.1 a.2 from hunit]
      simp only [Complex.real_smul,Complex.ofReal_pow]
      ring
    rw [htarget] at h
    simpa only [J,Fin.val_zero,pairTauShiftCoeff_zero] using h

end PairConeInitial
end MolecularGround
