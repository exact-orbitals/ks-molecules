module
public import MolecularGround.Analysis.PairGrowthRecurrence
public import MolecularGround.Analysis.PairTransportFamilyGrowth
public import MolecularGround.Analysis.PairInverse
open MeasureTheory Filter Topology MvPolynomial
open scoped ENNReal ContDiff
@[expose] public noncomputable section
namespace MolecularGround
local notation "𝓗" => Lp ℂ 2 (volume : Measure R3)

lemma inner_toWeighted_zero {u v : R3→ℂ} (hu : HasWeight 0 u) (hv : HasWeight 0 v) :
    inner ℂ (toWeighted 0 u) (toWeighted 0 v)=∫ y,inner ℂ (u y) (v y) := by
  simpa only [neg_zero] using (inner_toWeighted (t:=0) (by simpa only [neg_zero] using hu) hv)

lemma IsLevelPart.integral_inner_eq_basis {mol : Molecule} {b : ℝ}
    {N : ℕ} (a : Fin N→R3→ℂ) (ha : ∀ j,IsBoundState mol b (a j))
    (hspan : ∀ v, IsInLevel mol b v → v=fun y=>∑ j,(∫ z,inner ℂ (a j z) (v z)) • a j y)
    {u v φ : R3→ℂ} (h : IsLevelPart mol b u v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hφ : MemLp φ 2 volume) :
    (∫ y,inner ℂ (φ y) (v y)) =
      ∑ j,(∫ y,inner ℂ (a j y) (u y))*(∫ y,inner ℂ (φ y) (a j y)) := by
  have he (j : Fin N) : (∫ y,inner ℂ (a j y) (u y))=(∫ y,inner ℂ (a j y) (v y)) := by
    have hz := h.2 (a j) (ha j)
    simp only [inner_sub_right] at hz
    rw [integral_sub (integrable_complex_inner_memLp (ha j).memLp hu)
      (integrable_complex_inner_memLp (ha j).memLp hv)] at hz
    exact sub_eq_zero.1 hz
  have hV := hspan v h.1
  conv_lhs => rw [hV]
  simp only [smul_eq_mul]
  rw [integral_complex_inner_sum Finset.univ φ hφ a (fun j _=>(ha j).memLp)]
  apply Finset.sum_congr rfl
  intro j _
  rw [he j]

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Each projection of the next coefficient is the sum of the part in the level and the pairing of the
transport and the lower source with the reduced inverse of the test function. -/
theorem SecondExpansion.exists_projectionDecomposition_of_lower (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (i : ℕ) {t : ℝ} (ht : 0≤t)
    (hlower : GrowthRepresentation (C ×ˢ ({0}ᶜ:Set (Config 1))) t
      (fun n l₀ l (x : Config m×Config 1) y=>
        E.shiftedLower i n l₀ l (pairUnit x.1) (pairUnit x.2) (oneConfig y)))
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) :
    ∃ N : ℕ,∃ a : Fin N→R3→ℂ,
      (∀ j,IsBoundState mol (L+1/2*slow.rate^2) (a j)) ∧
      ∃ ψ : R3→ℂ,MemLp ψ 2 volume ∧
      ∃ p : ℕ → Config m×Config 1→PairLogPolynomial,
        PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1))) p ∧
        (∀ n l₀ l x,x∈C ×ˢ ({0}ᶜ:Set (Config 1)) →
          pairLogEval l₀ l (p n x)=∫ y,inner ℂ (ψ y)
            (E.shiftedLower i n l₀ l (pairUnit x.1) (pairUnit x.2) (oneConfig y))) ∧
        ∀ n x,x∈C ×ˢ ({0}ᶜ:Set (Config 1)) →
          E.shiftedLogPoly φ (i+1) n x.1 x.2 =
          (∑ j : Fin N,MvPolynomial.C (∫ y,inner ℂ (φ y) (a j y))*E.shiftedLogPoly (a j) (i+1) n x.1 x.2)-
            (E.shiftedTransportPoly ψ i n (pairUnit x.1) (pairUnit x.2)+p n x) := by
  let S := C ×ˢ ({0}ᶜ:Set (Config 1))
  have hS : IsOpen S := hC.isOpen.prod isClosed_singleton.isOpen_compl
  obtain ⟨P,R,hP,hR⟩ := E.exists_shiftedInverse hD hC hm levels inverse
  let ψ := ofWeighted 0 (R.adjoint (toWeighted 0 φ))
  have hψW : HasWeight 0 ψ := hasWeight_ofWeighted _
  have hψ : MemLp ψ 2 volume := hψW.memLp le_rfl
  have hφW : HasWeight 0 φ := hasWeight_zero_iff.2 hφ
  have hψeq : toWeighted 0 ψ=R.adjoint (toWeighted 0 φ) := toWeighted_ofWeighted _
  obtain ⟨p,hp,hpe⟩ := hlower.project hS ht ψ hψ
  obtain ⟨N,a,ha,horth,hspan⟩ := exists_level_basis levels mol slow.level_neg
  have ha' (j : Fin N) : IsBoundState mol (L+1/2*slow.rate^2) (a j) := by
    rcases ha j with hz|hb
    · have h := horth j j
      simp [hz] at h
    · exact hb
  let levelPoly := fun n (x : Config m×Config 1)=>∑ j : Fin N,
      MvPolynomial.C (∫ y,inner ℂ (φ y) (a j y))*E.shiftedLogPoly (a j) (i+1) n x.1 x.2
  refine ⟨N,a,ha',ψ,hψ,p,hp,hpe,?_⟩
  intro n x hx
  apply pairLogEval_injective
  intro l₀ l
  have hX0 := (hC.isOpenCone hm).ne_zero _ hx.1
  have hU0 : x.2≠0 := hx.2
  have hX : pairUnit x.1∈C := hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hX0)) _ hx.1
  have hU : pairUnit x.2∈({0}ᶜ:Set (Config 1)) := by
    intro hh
    have h := pairUnit_norm x.2 hU0
    rw [show pairUnit x.2=0 from hh,norm_zero] at h
    norm_num at h
  let u := E.doubleCoeff (i+1) n l₀ l (pairUnit x.1) (pairUnit x.2) ∘ oneConfig
  let f := fun y=> -(E.shiftedTransport i n l₀ l (pairUnit x.1) (pairUnit x.2) (oneConfig y)+
    E.shiftedLower i n l₀ l (pairUnit x.1) (pairUnit x.2) (oneConfig y))
  obtain ⟨hu,hf,he,_⟩ := hR i n l₀ l _ _ hX hU (pairUnit_norm _ hX0) (pairUnit_norm _ hU0)
  obtain ⟨v,hv,hve⟩ := hP u hu
  have hvW := hv.1.hasWeight levels slow.level_neg (t:=0) (Real.sqrt_pos.2 (by linarith [slow.level_neg]))
  have hsum := hv.integral_inner_eq_basis a ha' hspan (hu.memLp le_rfl) (hvW.memLp le_rfl) hφ
  have hsplit : (∫ y,inner ℂ (φ y) (u y)) =
      (∫ y,inner ℂ (φ y) (v y))+(∫ y,inner ℂ (ψ y) (f y)) := by
    rw [←inner_toWeighted_zero hφW hu,he,inner_add_right,←hve,
      ←ContinuousLinearMap.adjoint_inner_left,←hψeq,inner_toWeighted_zero hφW hvW,inner_toWeighted_zero hψW hf]
  have hLowerMem := E.shiftedLower_memLp hD hC hm levels inverse i n l₀ l hX hU
    (pairUnit_norm _ hX0) (pairUnit_norm _ hU0)
  have hf' : (∫ y,inner ℂ (ψ y) (f y)) =
      -(pairLogEval l₀ l (E.shiftedTransportPoly ψ i n (pairUnit x.1) (pairUnit x.2))+
        pairLogEval l₀ l (p n x)) := by
    unfold f
    simp only [inner_neg_right,integral_neg]
    rw [integral_inner_add hψ (E.shiftedTransport_memLp i n l₀ l _ _) hLowerMem,
      ←E.shiftedTransportPoly_eval ψ hψ,←hpe n l₀ l x hx]
  have hlevel : pairLogEval l₀ l (levelPoly n x)=(∫ y,inner ℂ (φ y) (v y)) := by
    rw [hsum]
    simp only [levelPoly,pairLogEval,map_sum,map_mul,MvPolynomial.eval_C]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    congr 1
    change pairLogEval l₀ l (E.shiftedLogPoly (a j) (i+1) n x.1 x.2)=_
    rw [←E.shiftedLogPoly_unit (a j) (ha' j).memLp _ _ hC hm hx.1 hx.2,
      shiftedLogPoly,E.projectedLogPoly_eval _ (ha' j).memLp]
    rfl
  change pairLogEval l₀ l (E.shiftedLogPoly φ (i+1) n x.1 x.2)=pairLogEval l₀ l (levelPoly n x-(E.shiftedTransportPoly ψ i n (pairUnit x.1) (pairUnit x.2)+p n x))
  rw [←E.shiftedLogPoly_unit φ hφ _ _ hC hm hx.1 hx.2,shiftedLogPoly,E.projectedLogPoly_eval _ hφ]
  change (∫ y,inner ℂ (φ y) (u y))=_
  rw [hsplit,←hlevel,hf']
  simp [pairLogEval,sub_eq_add_neg]

/-- Q coefficient growth needs only the unweighted reduced
inverse adjoint tested against arbitrary L² vectors. The level part
is finite, while the rest consists of exact previous scalar transport
and lower forcing projections. -/
theorem SecondExpansion.nextGrowth_of_level_and_lower (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (i : ℕ) {t : ℝ} (ht : 0≤t)
    (hprev : ∀ φ : R3→ℂ,MemLp φ 2 volume →
      PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1))) (fun n x=>E.shiftedLogPoly φ i n x.1 x.2))
    (hlev : ∀ φ : R3→ℂ,IsBoundState mol (L+1/2*slow.rate^2) φ →
      PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1))) (fun n x=>E.shiftedLogPoly φ (i+1) n x.1 x.2))
    (hlower : GrowthRepresentation (C ×ˢ ({0}ᶜ:Set (Config 1))) t
      (fun n l₀ l (x : Config m×Config 1) y=>
        E.shiftedLower i n l₀ l (pairUnit x.1) (pairUnit x.2) (oneConfig y)))
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) :
    PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1))) (fun n x=>E.shiftedLogPoly φ (i+1) n x.1 x.2) := by
  let S := C ×ˢ ({0}ᶜ:Set (Config 1))
  have hS : IsOpen S := hC.isOpen.prod isClosed_singleton.isOpen_compl
  obtain ⟨N,a,ha,ψ,hψ,p,hp,_,he⟩ :=
    E.exists_projectionDecomposition_of_lower hD hC hm levels inverse i ht hlower φ hφ
  exact ((PairFamilyGrowth.finset_sum hS Finset.univ _
    (fun j _=>(PairFamilyGrowth.constPoly hS _).mul hS (hlev _ (ha j)))).sub hS
      ((E.shiftedTransportPoly_unit_growth hC hm ψ hψ i (hprev ψ hψ)).add hS hp)).congr hS he

end PairConeInitial
end MolecularGround
