module
public import MolecularGround.Analysis.PairPrefixWeights
public import MolecularGround.Analysis.PairSourceDegreeFactors
public import MolecularGround.Analysis.ForcedRecordLeading
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
open ExteriorWeight
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)} {A : PairConeInitial mol D L C}

/-- A finite collection of strictly greater marginal rates has one real
rate strictly above d and no greater than any of them. -/
theorem exists_rate_above_finite {ι : Type*} [Finite ι] {d : ℝ} (hd : 0 ≤ d)
    (r : ι → ℝ≥0∞) (hr : ∀ i, ENNReal.ofReal d < r i) :
    ∃ d'>d, ∀ i, ENNReal.ofReal d'≤r i := by
  classical
  have h (i : ι) : ∃ ε>0, ENNReal.ofReal (d+ε) ≤ r i := by
    by_cases hi : r i=⊤
    · exact ⟨1,one_pos,by simp [hi]⟩
    · have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hi).2 (hr i)
      rw [ENNReal.toReal_ofReal hd] at hlt
      refine ⟨(r i).toReal-d,by linarith,?_⟩
      rw [show d+((r i).toReal-d)=(r i).toReal by ring,ENNReal.ofReal_toReal hi]
  choose ε hε hεr using h
  obtain ⟨δ,hδ,hδ_le⟩ := exists_pos_forall_le hε
  refine ⟨d+δ,by linarith,fun i => ?_⟩
  exact (ENNReal.ofReal_le_ofReal (add_le_add_right (hδ_le i) _)).trans (hεr i)

/-- A finite part of the system of coefficients satisfies the hypotheses of the expansion on a cone, if
its functions have a common weight. -/
theorem EvaluationBasis.isConeSystem_prefix (B : EvaluationBasis A)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) {d : ℝ} (hd : 0 < d)
    (hL : L+d^2/2 < 0) (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C)
    {R : ℕ} (hrate : ∀ j ≤ R, ENNReal.ofReal d ≤ (W j).d) :
    IsConeSystem mol pairDivision d (L+1/2*d^2) ({0}ᶜ:Set (Config 1))
      (fun i : A.TruncatedIndex R => i.1.val) A.lowerIndices B.factor
      (fun i => (A.F i.1).space i.2) := by
  obtain ⟨β,hβ,hW⟩ := B.exists_prefix_weights hC hm W hd hL R hrate
  refine ⟨by decide,by decide,hd,fun _ => by linarith,isDirectionCone_single,
    fun i i' hi' => (A.mem_lowerIndices i i').1 hi',?_,?_,?_⟩
  · intro i i' hi' k hk
    exact A.sourceDegree_isFactor hC i.1 i'.1 (B.logarithm _ _) (B.mem _ _) i'.2 k
  · intro i
    have hsol := (hW i.1 (Nat.le_of_lt_succ i.1.isLt) i.2).1
    have he : B.coefficientSource i.1 i.2 = fun y => ∑ i'∈A.lowerIndices i,
        ∑ k∈Finset.range (i.1.val-i'.1.val),
          B.factor i i' k (pairDivision.leaving y) (pairDivision.staying y) *
            (A.F i'.1).space i'.2 y :=
      funext (B.source_component_eq hC hm i)
    rw [he] at hsol
    convert hsol using 1 <;> ring
  · intro i
    have hW' := (hW i.1 (Nat.le_of_lt_succ i.1.isLt) i.2).2
    apply hasStayingWeight_of_joint hβ
    intro t ht
    by_cases ht0 : 0 ≤ t
    · exact hW' t ht0 ht
    · exact memLp_jointWeight_mono (le_of_not_ge ht0) le_rfl (hW' 0 le_rfl hd)

/-- Earlier coefficients in a strict record's finite system are all faster
than d, using one rate d'>d across that finite prefix. -/
theorem EvaluationBasis.fast_before (B : EvaluationBasis A)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) {d d' : ℝ} (hd : 0 < d) (hdd' : d < d')
    (hL' : L+d'^2/2 < 0) (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C)
    {R : ℕ} (hR : 0 < R) (hrate : ∀ j < R, ENNReal.ofReal d'≤(W j).d) :
    ∀ i : A.TruncatedIndex R, i.1.val < R →
      HasFasterDecay pairDivision d ({0}ᶜ:Set (Config 1)) ((A.F i.1).space i.2) := by
  have hd' := hd.trans hdd'
  obtain ⟨β,hβ,hW⟩ := B.exists_prefix_weights hC hm W hd' hL' (R-1)
    (fun j hj => hrate j (by omega))
  let c := min ((d'-d)/2) β
  have hc : 0 < c := lt_min (by linarith) hβ
  have hcd' : d+c < d' := by
    have h := min_le_left ((d'-d)/2) β
    dsimp [c]
    linarith
  intro i hi
  apply hasFasterDecay_of_joint hc
  exact memLp_jointWeight_mono le_rfl (min_le_right _ _)
    ((hW i.1 (by omega) i.2).2 (d+c) (by linarith) hcd')

/-- Every coefficient whose rate is strictly smaller than all rates before it belongs to a negative
level of one electron. The proof uses the finite part of the system up to this coefficient. -/
theorem EvaluationBasis.strict_record_level (B : EvaluationBasis A)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C)
    (hwitness : ∀ j, (W j).d≠⊤ → ∃ a, marginalRate ((A.F j).space a)=(W j).d)
    (expand : ConeExpansion) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hd₀eq : (W 0).d=ENNReal.ofReal d₀) (hL₀ : L+d₀^2/2 < 0)
    (j : ℕ) (hj : 0 < j) (hrec : ∀ i < j, (W j).d < (W i).d) :
    ∃ u, IsBoundState mol (L+1/2*((W j).d.toReal)^2) u := by
  let d := (W j).d.toReal
  have hfin : (W j).d≠⊤ := ne_top_of_lt (hrec 0 hj)
  have hd : 0 < d := ENNReal.toReal_pos (ne_of_gt (W j).positive) hfin
  have hde : ENNReal.ofReal d=(W j).d := ENNReal.ofReal_toReal hfin
  obtain ⟨d',hdd',hrate'⟩ := exists_rate_above_finite hd.le
    (fun i : Fin j => (W i).d) (fun i => by rw [hde]; exact hrec i i.isLt)
  have hrate'0 : ENNReal.ofReal d'≤ENNReal.ofReal d₀ := by
    rw [← hd₀eq]
    exact hrate' ⟨0,hj⟩
  have hd'₀ := (ENNReal.ofReal_le_ofReal_iff hd₀.le).1 hrate'0
  have hd' := hd.trans hdd'
  have hL' : L+d'^2/2 < 0 := by
    nlinarith [pow_le_pow_left₀ hd'.le hd'₀ 2]
  have hd₀' : d ≤ d₀ := hdd'.le.trans hd'₀
  have hL : L+d^2/2 < 0 := by nlinarith [pow_le_pow_left₀ hd.le hd₀' 2]
  have hrate (i : ℕ) (hi : i ≤ j) : ENNReal.ofReal d ≤ (W i).d := by
    rw [hde]
    rcases lt_or_eq_of_le hi with hi|rfl
    · exact (hrec i hi).le
    · exact le_rfl
  let b := L+1/2*d^2
  have hsys := B.isConeSystem_prefix hC hm hd hL W hrate
  obtain ⟨a,ha⟩ := hwitness j hfin
  let i₀ : A.TruncatedIndex j := ⟨⟨j,Nat.lt_succ_self _⟩,a⟩
  have hfast := B.fast_before hC hm hd hdd' hL' W (R:=j) hj
    (fun i hi => hrate' ⟨i,hi⟩)
  have hrate0 : marginalRate ((A.F i₀.1).space i₀.2)=ENNReal.ofReal d := ha.trans hde.symm
  exact forced_record_level expand hsys (rfl : i₀.1.val=j) hfast
    (A.space_memLp j a) hrate0

end PairConeInitial
end MolecularGround
