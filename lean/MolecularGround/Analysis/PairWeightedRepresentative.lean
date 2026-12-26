module
public import MolecularGround.Analysis.PairSolutionSpan
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

lemma weightedH2_const_mul_cartesian {t : ℝ} {u : R3→ℂ}
    (hu : IsWeightedH2 t u) (a : ℂ) : IsWeightedH2 t (fun y=>a*u y) := by
  obtain ⟨h1,g,l,h2,h3⟩ := hu
  refine ⟨?_,_,_,h2.clm (ContinuousLinearMap.mul ℝ ℂ a),?_⟩
  · exact (h1.const_mul a).ae_eq (ae_of_all _ fun y=>(mul_smul_comm _ _ _))
  · exact (h3.const_mul a).ae_eq (ae_of_all _ fun y=>(mul_smul_comm _ _ _))

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- A weighted source for the bidegree gives continuous H² values for
every evaluated inner coefficient, with the same weight. -/
theorem SecondExpansion.exists_innerWeightedRepresentative (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (levels : OneElectronLevels) (inverse : ReducedInverse)
    {t : ℝ} (ht : 0≤t) (ht' : t<Real.sqrt (-2*(L+1/2*slow.rate^2))) (J : ℕ)
    (hf : ∀ j l l₀ X U, X∈C → U∈({0}ᶜ:Set (Config 1)) →
      HasWeight t (E.bidegreeSource j J l l₀ X U ∘ oneConfig)) :
    ∀ i : A.FullIndex,∀ l U, U∈({0}ᶜ:Set (Config 1)) →
      ∃ v : R3→ℂ,Continuous v ∧ IsWeightedH2 t v ∧
        (E.F i J).value l U ∘ oneConfig =ᵐ[volume] v := by
  intro i l U hU
  let X := B.direction i.1 i.2
  let v := B.logarithm i.1 i.2
  let l₀ := l-Real.log ‖U‖
  have hX := B.mem i.1 i.2
  have hn : X≠0 := fun hz => (hC.separated X hX).1 ⟨0,hm⟩ (by rw [hz,pos_zero])
  have ha := A.amplitude_pos i.1 v hn
  have hU0 : U≠0 := by simpa using hU
  have hb : 0<E.innerAmplitude i.1 J l₀ U := by
    unfold innerAmplitude
    exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (norm_pos_iff.2 hU0) _)
  let a := A.amplitude i.1 v X * E.innerAmplitude i.1 J l₀ U
  have hne : (a:ℂ)≠0 := Complex.ofReal_ne_zero.2 (mul_pos ha hb).ne'
  have he : E.doubleTerm i.1 J v l₀ X U ∘ oneConfig =
      (a:ℂ) • ((E.F i J).value l U ∘ oneConfig) := by
    funext y
    simp only [Function.comp_apply,Pi.smul_apply]
    rw [E.doubleTerm_selected,E.innerTerm_at,sub_add_cancel,smul_smul]
    rfl
  let f := E.bidegreeSource i.1 J v l₀ X U
  have hfW := hf i.1 v l₀ X U hX hU
  have hfLp : MemLp f 2 volume := by
    have h := hfW.memLp ht
    have h' := h.comp_measurePreserving oneConfig.symm.measurePreserving
    have he' : (f ∘ oneConfig) ∘ oneConfig.symm = f := by
      funext y
      simp only [Function.comp_apply,oneConfig.apply_symm_apply]
    rwa [he'] at h'
  have hu : HasWeight 0 (E.doubleTerm i.1 J v l₀ X U ∘ oneConfig) := by
    unfold HasWeight
    simp only [zero_mul,Real.exp_zero,one_smul]
    exact (E.doubleTerm_memLp i.1 J v l₀ X U).comp_measurePreserving oneConfig.measurePreserving
  obtain ⟨w,hw,hwH2,hweq⟩ := exists_weightedRep_of_oneElectron_source levels inverse mol
    slow.level_neg ht ht' hu hfW (E.bidegree_weak hC hm i.1 J v l₀ hX hU hfLp)
  refine ⟨fun y=>(a:ℂ)⁻¹*w y,hw.const_mul _,weightedH2_const_mul_cartesian hwH2 _,?_⟩
  rw [he] at hweq
  filter_upwards [hweq] with y hy
  change (E.F i J).value l U (oneConfig y)=(a:ℂ)⁻¹*w y
  rw [←hy]
  simp only [Pi.smul_apply,Function.comp_apply,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hne,one_mul]

end PairConeInitial
end MolecularGround
