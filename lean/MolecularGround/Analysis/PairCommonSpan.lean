module
public import MolecularGround.Analysis.PairWeightedRepresentative
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- For every second order, all first-index coefficients lie in one finite
space of functions sharing a strictly positive exponential weight. The
weight is uniform in BOTH indices, not a minimum over infinitely many losses. -/
theorem SecondExpansion.exists_commonWeightedH2Span (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (levels : OneElectronLevels) (inverse : ReducedInverse) :
    ∃ t>0,∀ J : ℕ,∃ N : ℕ,∃ v : Fin N→R3→ℂ,
      (∀ a,HasWeight t (v a)) ∧ E.InInnerSpan J (Submodule.span ℂ (Set.range v)) ∧
      (∀ i : A.FullIndex,∀ l U, U∈({0}ᶜ:Set (Config 1)) →
        ∃ w : R3→ℂ,Continuous w ∧ IsWeightedH2 t w ∧
          (E.F i J).value l U ∘ oneConfig =ᵐ[volume] w) ∧
      (∀ j l l₀ X U,X∈C → U∈({0}ᶜ:Set (Config 1)) →
        HasWeight t (E.bidegreeSource j J l l₀ X U ∘ oneConfig)) := by
  classical
  let b := L+1/2*slow.rate^2
  have hb : b<0 := slow.level_neg
  let c := Real.sqrt (-2*b)/4
  have hc : 0<c := div_pos (Real.sqrt_pos.2 (by linarith)) (by norm_num)
  let t (J : ℕ) : ℝ := c+c/(J+2:ℝ)
  have ht (J : ℕ) : 0≤t J := by dsimp [t]; positivity
  have ht' (J : ℕ) : t J<Real.sqrt (-2*b) := by
    have h2 : c/(J+2:ℝ)≤c := (div_le_iff₀ (by positivity)).2 (by nlinarith [Nat.cast_nonneg (α:=ℝ) J])
    dsimp [t]
    have hc4 : c*4=Real.sqrt (-2*b) := by dsimp [c]; ring
    linarith
  have hmain (J : ℕ) : ∃ N : ℕ,∃ v : Fin N→R3→ℂ,
      (∀ a,HasWeight (t J) (v a)) ∧ E.InInnerSpan J (Submodule.span ℂ (Set.range v)) ∧
        (∀ i : A.FullIndex,∀ l U,U∈({0}ᶜ:Set (Config 1)) →
          ∃ w : R3→ℂ,Continuous w ∧ IsWeightedH2 (t J) w ∧
            (E.F i J).value l U ∘ oneConfig =ᵐ[volume] w) ∧
        (∀ j l l₀ X U,X∈C → U∈({0}ᶜ:Set (Config 1)) →
          HasWeight (t J) (E.bidegreeSource j J l l₀ X U ∘ oneConfig)) := by
    induction J using Nat.strong_induction_on with
    | ind J ih =>
      let T := c+c/(J+1:ℝ)
      have hT : t J<T := by
        dsimp [T,t]
        apply add_lt_add_right
        exact div_lt_div_of_pos_left hc (by positivity) (by linarith)
      have hTs (s : Fin J) : T≤t s := by
        dsimp [T,t]
        apply add_le_add_right
        apply div_le_div_of_nonneg_left hc.le (by positivity)
        exact_mod_cast (show s.val+2≤J+1 by have := s.isLt; omega)
      choose N v hv hprev hrep hsource using fun s : Fin J => ih s s.isLt
      obtain ⟨K,g,hg,hgspan⟩ := exists_weighted_span_union N v (fun s a=>(hv s a).mono (hTs s))
      let ε := T-t J
      have hε : 0<ε := sub_pos.2 hT
      have hg' : ∀ a,HasWeight (t J+ε) (g a) := by
        intro a
        rw [show t J+ε=T by dsimp [ε]; ring]
        exact hg a
      obtain ⟨K₁,g₁,hg₁,hg₁span,hinner⟩ := exists_tagMultipole_span isDirectionCone_single mol J g hε hg'
      obtain ⟨K₂,g₂,hg₂,hg₂span,houter⟩ := exists_tagMultipole_span hC mol J g hε hg'
      let Ns (i : Bool) := if i then K₁ else K₂
      let vs (i : Bool) : Fin (Ns i)→R3→ℂ := by
        cases i
        · exact g₂
        · exact g₁
      have hvs (i : Bool) : ∀ a,HasWeight (t J) (vs i a) := by
        cases i
        · exact hg₂
        · exact hg₁
      obtain ⟨K',g',hg',hgUnion⟩ := exists_weighted_span_union Ns vs hvs
      have h₁ : Submodule.span ℂ (Set.range g₁)≤Submodule.span ℂ (Set.range g') := hgUnion true
      have h₂ : Submodule.span ℂ (Set.range g₂)≤Submodule.span ℂ (Set.range g') := hgUnion false
      let V := Submodule.span ℂ (Set.range g)
      let V' := Submodule.span ℂ (Set.range g')
      have hV : V≤V' := hg₁span.trans h₁
      have hprev' : ∀ s<J,E.InInnerSpan s V := fun s hs=>(hprev ⟨s,hs⟩).mono (hgspan ⟨s,hs⟩)
      have hfs (j : ℕ) (l l₀ : ℝ) {X : Config m} (hX : X∈C) {U : Config 1}
          (hU : U∈({0}ᶜ:Set (Config 1))) :
          (E.bidegreeSource j J l l₀ X U ∘ oneConfig)∈aeSpan V' :=
        E.bidegreeSource_mem_aeSpan hC hm J hV hprev'
          (fun p hp Y hY u hu=>aeSpan_mono h₁ (hinner p hp Y hY u hu))
          (fun p hp Y hY u hu=>aeSpan_mono h₂ (houter p hp Y hY u hu)) j l l₀ hX hU
      obtain ⟨R,w,hw,hsolve⟩ := exists_weighted_weakSolution_span levels inverse mol hb (ht J) (ht' J) g' hg'
      refine ⟨R,w,hw,E.inInnerSpan_of_doubleTerm hC hm J _ ?_,?_,?_⟩
      ·
        intro j l l₀ X U hX hU
        let f := E.bidegreeSource j J l l₀ X U
        have hf := hfs j l l₀ hX hU
        have hfLp : MemLp f 2 volume := by
          have h := (aeSpan_hasWeight hg' hf).memLp (ht J)
          have h' := h.comp_measurePreserving oneConfig.symm.measurePreserving
          have he : (f ∘ oneConfig) ∘ oneConfig.symm = f := by
            funext y
            simp only [Function.comp_apply,oneConfig.apply_symm_apply]
          rwa [he] at h'
        have hu : HasWeight 0 (E.doubleTerm j J l l₀ X U ∘ oneConfig) := by
          unfold HasWeight
          simp only [zero_mul,Real.exp_zero,one_smul]
          exact (E.doubleTerm_memLp j J l l₀ X U).comp_measurePreserving oneConfig.measurePreserving
        exact hsolve _ _ hu hf (E.bidegree_weak hC hm j J l l₀ hX hU hfLp)
      · exact E.exists_innerWeightedRepresentative hC hm levels inverse (ht J) (ht' J) J
          (fun j l l₀ X U hX hU=>aeSpan_hasWeight hg' (hfs j l l₀ hX hU))
      · exact fun j l l₀ X U hX hU=>aeSpan_hasWeight hg' (hfs j l l₀ hX hU)
  refine ⟨c,hc,fun J=>?_⟩
  obtain ⟨N,v,hv,hspan,hrep,hsource⟩ := hmain J
  refine ⟨N,v,fun a=>(hv a).mono (by dsimp [t]; exact le_add_of_nonneg_right (by positivity)),hspan,?_,?_⟩
  · intro i l U hU
    obtain ⟨w,hw,hwH2,he⟩ := hrep i l U hU
    exact ⟨w,hw,hwH2.mono (by dsimp [t]; exact le_add_of_nonneg_right (by positivity)),he⟩
  · intro j l l₀ X U hX hU
    exact (hsource j l l₀ X U hX hU).mono (by dsimp [t]; exact le_add_of_nonneg_right (by positivity))

theorem SecondExpansion.exists_commonWeightedSpan (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (levels : OneElectronLevels) (inverse : ReducedInverse) :
    ∃ t>0,∀ J : ℕ,∃ N : ℕ,∃ v : Fin N→R3→ℂ,
      (∀ a,HasWeight t (v a)) ∧ E.InInnerSpan J (Submodule.span ℂ (Set.range v)) := by
  obtain ⟨t,ht,h⟩ := E.exists_commonWeightedH2Span hC hm levels inverse
  exact ⟨t,ht,fun J=>by obtain ⟨N,v,hv,hs,_⟩ := h J; exact ⟨N,v,hv,hs⟩⟩

end PairConeInitial
end MolecularGround
