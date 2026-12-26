module
public import MolecularGround.Analysis.PairGrowthRepresentation
public import MolecularGround.Analysis.PairFamilyUnit
public import MolecularGround.Analysis.PairTagPolynomial
public import MolecularGround.Analysis.PairWordRecurrence
public import MolecularGround.Analysis.PairProjectedTransport
open MeasureTheory Filter Topology MvPolynomial
open scoped ENNReal ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma PairFamilyGrowth.word_of_bound {U : Set E} (hU : IsOpen U)
    {c : ℕ→E→PairLogPolynomial} (hc : PairFamilyGrowth U c) (K : ℕ)
    (hK : ∀ n x,x∈U → (c n x).totalDegree≤K)
    (x : E) (hx : x∈U) (w : List E) :
    PairGeometric (fun n=>pairLogWord K w (c n) x) := by
  apply PairGeometric.of_coefficients _ K (fun n=>pairLogWord_degree hU K w _ (hK n) x hx)
  intro a b
  convert (hc.coeff hU (pairLogMonomial a b)).2 x hx w using 1
  funext n
  exact pairLogWord_coeff hU K w (c n) (hK n) _ hx

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

lemma SecondExpansion.shiftedTransport_memLp (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) (U : Config 1) :
    MemLp (fun y=>E.shiftedTransport i n l₀ l X U (oneConfig y)) 2 volume := by
  let f (k : ℕ) (y : R3) := E.doubleCoeff i k l₀ l X U (oneConfig y)
  let g (k : ℕ) (y : R3) := E.shiftedInnerDeriv i k l₀ l X U (oneConfig y)
  let h (k : ℕ) (y : R3) := E.shiftedOuterDeriv i k l₀ l X U (oneConfig y)
  have hf : ∀ k,MemLp (f k) 2 volume := fun k=>E.doubleCoeff_memLp i k l₀ l X U
  have hg : ∀ k,MemLp (g k) 2 volume := fun k=>E.shiftedInnerDeriv_memLp i k l₀ l X U
  have hh : ∀ k,MemLp (h k) 2 volume := fun k=>E.shiftedOuterDeriv_memLp i k l₀ l X U
  let p (y : R3) := slow.rate • ((n-(i:ℝ)) • f n y+g n y)
  let q : R3→ℂ := if 0<n then D • ((-((slow.index+n-1:ℕ):ℝ)) • f (n-1)+h (n-1)) else 0
  let r (y : R3) := ∑ k∈Finset.range (n-1), (pairCrossCoeff X U (n-k-1):ℝ) • f k y
  have hp : MemLp p 2 volume := ((hf n).const_smul ((n:ℝ)-i) |>.add (hg n)).const_smul slow.rate
  have hq : MemLp q 2 volume := by
    by_cases hn : 0<n
    · simpa only [q,if_pos hn,Pi.smul_apply,Pi.add_apply] using (((hf (n-1)).const_smul (-((slow.index+n-1:ℕ):ℝ))).add (hh (n-1))).const_smul D
    · simp [q,hn]
  have hr : MemLp r 2 volume := memLp_finsetSum _ fun k _=>(hf k).const_smul (pairCrossCoeff X U (n-k-1))
  have he : (fun y=>E.shiftedTransport i n l₀ l X U (oneConfig y)) = p+q+r := by
    funext y
    have hqpoint (y : R3) : q y = (if 0<n then D • ((-((slow.index+n-1:ℕ):ℝ)) • f (n-1) y+h (n-1) y) else 0) := by by_cases hn : 0<n <;> simp [q,hn]
    unfold shiftedTransport
    rw [Pi.add_apply,Pi.add_apply,hqpoint]
    rfl
  rw [he]
  exact (hp.add hq).add hr

/-- The strictly lower source is square integrable. -/
theorem SecondExpansion.shiftedLower_memLp (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse) (i n : ℕ) (l₀ l : ℝ)
    {X : Config m} {U : Config 1} (hX : X∈C) (hU : U∈({0}ᶜ:Set (Config 1))) (hXn : ‖X‖=1) (hUn : ‖U‖=1) :
    MemLp (fun y=>E.shiftedLower i n l₀ l X U (oneConfig y)) 2 volume := by
  obtain ⟨P,R,_,h⟩ := E.exists_shiftedInverse hD hC hm levels inverse
  obtain ⟨_,hf,_,_⟩ := h i n l₀ l X U hX hU hXn hUn
  refine (memLp_congr_ae (.of_forall fun y=>?_)).1
    ((hf.memLp le_rfl).neg.sub (E.shiftedTransport_memLp i n l₀ l X U))
  simp

/-- The true projected transport recurrence at an arbitrary second
order. Its forcing is obtained by projecting the lower-source
representation, not by assigning a formal recurrence residual. -/
theorem SecondExpansion.levelGrowth_of_lowerRepresentation (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ)
    (i : ℕ) {t : ℝ} (ht : 0≤t)
    (hlower : GrowthRepresentation (C ×ˢ ({0}ᶜ:Set (Config 1))) t
      (fun n l₀ l (x : Config m×Config 1) y=>
        E.shiftedLower i n l₀ l (pairUnit x.1) (pairUnit x.2) (oneConfig y))) :
    PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1))) (fun n x=>E.shiftedLogPoly φ i n x.1 x.2) := by
  let S := C ×ˢ ({0}ᶜ:Set (Config 1))
  have hS : IsOpen S := hC.isOpen.prod isClosed_singleton.isOpen_compl
  obtain ⟨g,hg,hge⟩ := hlower.project hS ht φ hφ.memLp
  let c := fun n (a : Config m×Config 1)=>E.shiftedLogPoly φ i n a.1 a.2
  let u := fun n (a : Config m×Config 1)=>(normalizedCrossCoeff a.1 a.2 n:ℂ)
  let g' := fun n a=> -g n a
  have hg' : PairFamilyGrowth S g' := hg.neg hS
  have hlowerMem (n : ℕ) (l₀ l : ℝ) (a : Config m×Config 1) (ha : a∈S) :
      MemLp (fun y=>E.shiftedLower i n l₀ l (pairUnit a.1) (pairUnit a.2) (oneConfig y)) 2 volume := by
    obtain ⟨ι,hι,v,p,hv,hp,he⟩ := hlower
    exact (memLp_finsetSum Finset.univ (fun j _=>((hv j).memLp ht).const_mul (pairLogEval l₀ l (p j n a)))).ae_eq (he n l₀ l a ha).symm
  have hrec : ∀ n > i,∀ a∈S,
      ((slow.rate:ℂ)*((n:ℂ)-i)) • c n a+(slow.rate:ℂ) • pderiv 0 (c n a) =
      g' n a+(D:ℂ) • (((slow.index+n-1:ℕ):ℂ) • c (n-1) a-pderiv 1 (c (n-1) a)) -
        ∑ k∈Finset.range (n-1),u (n-k-1) a • c k a := by
    intro n hn a ha
    have hX0 := (hC.isOpenCone hm).ne_zero _ ha.1
    have hU0 : a.2≠0 := ha.2
    have hX : pairUnit a.1∈C := hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hX0)) _ ha.1
    have hU : pairUnit a.2∈({0}ᶜ:Set (Config 1)) := by
      intro hh
      have h := pairUnit_norm a.2 hU0
      rw [show pairUnit a.2=0 from hh,norm_zero] at h
      norm_num at h
    have hz : E.shiftedTransportPoly φ i n (pairUnit a.1) (pairUnit a.2)+g n a=0 := by
      apply pairLogEval_injective
      intro l₀ l
      have hh := E.shiftedTransport_projected hD hC hm levels inverse i n l₀ l
        (pairUnit_norm a.1 hX0) (pairUnit_norm a.2 hU0) hX hU hφ
      rw [integral_inner_add hφ.memLp (E.shiftedTransport_memLp i n l₀ l _ _) (hlowerMem n l₀ l a ha)] at hh
      simp only [pairLogEval,map_add,map_zero]
      change pairLogEval l₀ l (E.shiftedTransportPoly φ i n (pairUnit a.1) (pairUnit a.2))+
          pairLogEval l₀ l (g n a)=0
      rw [E.shiftedTransportPoly_eval φ hφ.memLp,hge n l₀ l a ha]
      exact hh
    unfold shiftedTransportPoly at hz
    have hn0 : 0<n := by omega
    simp only [E.shiftedLogPoly_unit φ hφ.memLp _ _ hC hm ha.1 ha.2,if_pos hn0] at hz
    change (slow.rate:ℂ) • (((n:ℂ)-i) • c n a+pderiv 0 (c n a))+
      (D:ℂ) • (-((slow.index+n-1:ℕ):ℂ) • c (n-1) a+pderiv 1 (c (n-1) a))+
      (∑ k∈Finset.range (n-1),u (n-k-1) a • c k a)+g n a=0 at hz
    simp only [smul_add,smul_sub,smul_smul,neg_smul,smul_neg] at hz ⊢
    unfold g'
    apply sub_eq_zero.mp
    convert hz using 1 <;> abel
  obtain ⟨K0,hgs,hgK,hgg⟩ := hg'
  let K := max K0 ((Finset.range (i+1)).sup fun n=>E.projectedLogDegreeBound (slow.index+n) (slow.index+i))
  have hc (n : ℕ) : PairLogSmooth S (c n) := E.projectedLogPoly_smooth φ _ _
  have hgK' (n : ℕ) (a : Config m×Config 1) (ha : a∈S) : (g' n a).totalDegree≤K :=
    (hgK n a ha).trans (le_max_left _ _)
  have hd : (slow.rate:ℂ)≠0 := by exact_mod_cast slow.rate_pos.ne'
  have hcK (n : ℕ) (a : Config m×Config 1) (ha : a∈S) : (c n a).totalDegree≤K := by
    apply pairLogDegree_uniform (fun n=>c n a) (fun n=>g' n a) (slow.rate:ℂ) (D:ℂ) hd slow.index i (fun n=>u n a) K
      (fun n=>hgK' n a ha) ?_ (fun n hn=>hrec n hn a ha) n
    intro n hn
    refine (E.projectedLogPoly_degree φ _ _ _ _).trans ?_
    exact (Finset.le_sup (f:=fun n=>E.projectedLogDegreeBound (slow.index+n) (slow.index+i))
      (Finset.mem_range.2 (by omega : n < i+1))).trans (le_max_right _ _)
  refine ⟨K,hc,hcK,fun a ha w=>?_⟩
  have hu (n : ℕ) : ContDiffOn ℝ ∞ (u n) S := normalizedCrossCoeff_smooth hC hm n
  have hka (n : ℕ) (a : Config m×Config 1) (ha : a∈S) :
      AnalyticAt ℝ (fun z : Config m×Config 1=>normalizedCrossCoeff z.1 z.2 n) a := by
    have hx := (hC.isOpenCone hm).ne_zero _ ha.1
    have hy : a.2≠0 := ha.2
    have hXu : pairUnit a.1∈C := hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hx)) _ ha.1
    exact normalizedCrossCoeff_analyticAt a.1 a.2 hx hy ((hC.separated _ hXu).1) n
  have hgu (v : List (Config m×Config 1)) : ScalarGeometric (fun n=>scalarComplexWord v (u n) a) := by
    have hx := (hC.isOpenCone hm).ne_zero _ ha.1
    have hy : a.2≠0 := ha.2
    have hXu : pairUnit a.1∈C := hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hx)) _ ha.1
    obtain ⟨A,hA,R,hR,h⟩ := normalizedCrossCoeff_angleJet_geometric a.1 a.2 hx hy ((hC.separated _ hXu).1) v
    refine ⟨A,hA,R,hR,fun n=>?_⟩
    change ‖scalarComplexWord v (fun a : Config m×Config 1=>(normalizedCrossCoeff a.1 a.2 n:ℂ)) a‖≤A*R^n
    rw [scalarComplexWord_ofReal hS v (hka n) ha,Complex.norm_real]
    exact h n
  exact pairLogRecurrence_allWord_geometric hS K c g' _ _ hd slow.index i u
    hc hgs hcK hgK' hu hrec ha hgu
      (fun v=>PairFamilyGrowth.word_of_bound hS ⟨K0,hgs,hgK,hgg⟩ K hgK' a ha v) w

end PairConeInitial
end MolecularGround
