module
public import MolecularGround.Analysis.PairLeadingNonparallel
public import MolecularGround.Analysis.PairNonparallelScaling
public import MolecularGround.Analysis.PairAdmissibleSource
open Filter Topology Metric MeasureTheory
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {m : ℕ}

lemma pairUnit_smul_pos {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι)
    {s : ℝ} (hs : 0<s) : pairUnit (s•x)=pairUnit x := by
  rw [pairUnit,pairUnit,norm_smul,Real.norm_eq_abs,abs_of_pos hs,smul_smul,mul_inv_rev]
  congr 1
  calc
    (‖x‖⁻¹*s⁻¹)*s=‖x‖⁻¹*(s⁻¹*s) := by ring
    _=‖x‖⁻¹ := by rw [inv_mul_cancel₀ hs.ne',mul_one]

set_option maxHeartbeats 1000000 in
/-- Unit directions preserve nonempty open independently homogeneous
sets. The compact patch is fixed once and is contained in the original
domain, not merely in its closure. -/
theorem exists_compact_pair_direction_patch {V : Set (Config m×Config 1)}
    (hV : IsOpen V) (ha : ∀ a∈V,a.1≠0 ∧ a.2≠0)
    (hs : ∀ a∈V,∀ s t : ℝ,0<s → 0<t → (s•a.1,t•a.2)∈V)
    {a : Config m×Config 1} (haa : a∈V) :
    ∃ K : Set (Config m×Config 1), IsCompact K ∧ K⊆V ∧
      ∃ V'⊆V,IsOpen V' ∧ a∈V' ∧
        (∀ a∈V',∀ s t : ℝ,0<s → 0<t → (s•a.1,t•a.2)∈V') ∧
        Set.MapsTo (fun a : Config m×Config 1=>(pairUnit a.1,pairUnit a.2)) V' K := by
  let u : Config m×Config 1 → Config m×Config 1 := fun a => (pairUnit a.1,pairUnit a.2)
  have hua : u a∈V := hs a haa _ _ (inv_pos.2 (norm_pos_iff.2 (ha a haa).1))
    (inv_pos.2 (norm_pos_iff.2 (ha a haa).2))
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 hV (u a) hua
  let K := closedBall (u a) (r/2)
  let V' := V∩u⁻¹' ball (u a) (r/2)
  refine ⟨K,isCompact_closedBall _ _,?_,V',Set.inter_subset_left,?_,?_,?_,?_⟩
  · intro b hb
    exact hball (mem_ball.2 ((mem_closedBall.1 hb).trans_lt (by linarith)))
  · have hc : ContinuousOn u V := by
      intro b hb
      have h1 := (pairUnit_analyticAt _ (ha b hb).1).continuousAt.comp continuous_fst.continuousAt
      have h2 := (pairUnit_analyticAt _ (ha b hb).2).continuousAt.comp continuous_snd.continuousAt
      exact (h1.prodMk h2).continuousWithinAt
    exact hc.isOpen_inter_preimage hV isOpen_ball
  · change a ∈ V ∩ u ⁻¹' ball (u a) (r/2)
    refine ⟨haa,?_⟩
    change u a ∈ ball (u a) (r/2)
    exact mem_ball_self (half_pos hr)
  · intro b hb s t hsp htp
    refine ⟨hs b hb.1 s t hsp htp,?_⟩
    change u (s•b.1,t•b.2)∈ball (u a) (r/2)
    have h : u (s•b.1,t•b.2)=u b := by
      dsimp [u]
      rw [pairUnit_smul_pos _ hsp,pairUnit_smul_pos _ htp]
    rw [h]
    exact hb.2
  · intro b hb
    exact ball_subset_closedBall hb.2

namespace PairConeInitial
variable {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- A single compact angular patch retains a nonzero leading
projection. It serves all orders simultaneously: it is chosen from
order zero and does not depend on the subsequent degree bounds. -/
theorem SecondExpansion.exists_compact_nonzeroLeading (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse) :
    ∃ K : Set (Config m×Config 1),IsCompact K ∧
      K⊆((C ×ˢ {0}ᶜ) ∩ pairNonparallel m) ∧
      ∃ V'⊆((C ×ˢ {0}ᶜ) ∩ pairNonparallel m),
        IsOpen V' ∧
        (∀ a∈V',∀ s t : ℝ,0<s → 0<t → (s•a.1,t•a.2)∈V') ∧
        Set.MapsTo (fun a : Config m×Config 1=>(pairUnit a.1,pairUnit a.2)) V' K ∧
        ∃ φ : R3 → ℂ,IsBoundState mol (L+1/2*slow.rate^2) φ ∧
          ∃ τ : ℝ,∃ a∈V',pairLogEval 0 τ (E.shiftedLogPoly φ 0 0 a.1 a.2)≠0 := by
  obtain ⟨φ,hφ,τ,X,U,hX,hU,hne⟩ := E.exists_nonzeroLeadingNonparallel hC hm levels inverse
  let V := (C ×ˢ ({0}ᶜ : Set (Config 1))) ∩ pairNonparallel m
  have hV : IsOpen V := (hC.isOpen.prod isClosed_singleton.isOpen_compl).inter (pairNonparallel_open m)
  have hVne : ∀ a∈V,a.1≠0 ∧ a.2≠0 := fun a ha => ⟨ha.2.1,ha.2.2.1⟩
  have hVs : ∀ a∈V,∀ s t : ℝ,0<s → 0<t → (s•a.1,t•a.2)∈V := by
    intro a ha s t hs ht
    exact ⟨⟨hC.smul_mem s hs a.1 ha.1.1,smul_ne_zero ht.ne' ha.2.2.1⟩,
      pairNonparallel_smul ha.2 hs ht⟩
  have ha : (X,U)∈V := ⟨⟨hX,hU.2.1⟩,hU⟩
  obtain ⟨K,hK,hKV,V',hVV,ho,ha',hs,hu⟩ := exists_compact_pair_direction_patch hV hVne hVs ha
  exact ⟨K,hK,hKV,V',hVV,ho,hs,hu,φ,hφ,τ,(X,U),ha',hne⟩

end PairConeInitial
end MolecularGround
