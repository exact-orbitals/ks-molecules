module
public import MolecularGround.Analysis.PairFamilyLogTranslate
public import MolecularGround.Analysis.PairFamilyComposition
public import MolecularGround.Analysis.PairWordRecurrence
public import MolecularGround.Analysis.PairUnitRecurrence
public import MolecularGround.Analysis.PairUnitKernelSmooth
public import MolecularGround.Analysis.PairProjectedRecurrence
open Filter Topology MvPolynomial MeasureTheory
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact convolution of a scalar angular kernel with polynomial
coefficients preserves fixed-word geometric growth. The full ordered
Leibniz splitting handles the n-dependent number of convolution terms. -/
theorem PairFamilyGrowth.shiftedConvolution {U : Set E} (hU : IsOpen U)
    {c : ℕ→E→PairLogPolynomial} {u : ℕ→E→ℂ}
    (hc : PairFamilyGrowth U c) (hu : ScalarFamilyGrowth U u) :
    PairFamilyGrowth U (fun n x=>∑ k∈Finset.range (n-1),u (n-k-1) x • c k x) := by
  obtain ⟨K,hcs,hK,hcg⟩ := hc
  let f := fun n x=>∑ k∈Finset.range (n-1),u (n-k-1) x • c k x
  have hfs (n : ℕ) : PairLogSmooth U (f n) :=
    PairLogSmooth.sum _ _ fun k _=>(hcs k).smul (hu.1 _)
  have hfK (n : ℕ) (x : E) (hx : x∈U) : (f n x).totalDegree≤K :=
    totalDegree_finsetSum_le fun k _=>(totalDegree_smul_le _ _).trans (hK k x hx)
  have hword (w : List E) (n : ℕ) :
      Set.EqOn (pairLogWord K w (f n)) (pairMixedSum K u c (allWordSplits w) n) U := by
    induction w with
    | nil=>intro x hx; simp [f,pairLogWord,pairMixedSum,pairMixedTerm,allWordSplits,scalarComplexWord]
    | cons v w ih=>
      intro x hx
      change pairLogDirectional K v (pairLogWord K w (f n)) x=_
      rw [pairLogDirectional_congr hU K v ih hx,
        pairMixedSum_directional hU K u c hu.1 hcs hK _ n v hx]
      rfl
  refine ⟨K,hfs,hfK,fun x hx w=>?_⟩
  convert pairMixedSum_geometric K u c (allWordSplits w) x
    (fun ab _=>hu.2 x hx ab.1) (fun ab _=>hcg x hx ab.2) using 1
  funext n
  exact hword w n hx

/-- Purely scalar transport polynomial in normalized angle
coordinates, valid for every second order including the resonant index. -/
def pairTransportFamily (c : ℕ→E→PairLogPolynomial) (u : ℕ→E→ℂ)
    (d D : ℂ) (r i : ℕ) (n : ℕ) (x : E) : PairLogPolynomial :=
  d • (((n:ℂ)-i) • c n x+pderiv 0 (c n x))+
    (if 0<n then D • (-((r+n-1:ℕ):ℂ) • c (n-1) x+pderiv 1 (c (n-1) x)) else 0)+
    ∑ k∈Finset.range (n-1),u (n-k-1) x • c k x

theorem pairTransportFamily_growth {U : Set E} (hU : IsOpen U)
    {c : ℕ→E→PairLogPolynomial} {u : ℕ→E→ℂ}
    (hc : PairFamilyGrowth U c) (hu : ScalarFamilyGrowth U u)
    (d D : ℂ) (r i : ℕ) :
    PairFamilyGrowth U (pairTransportFamily c u d D r i) := by
  have hi : ScalarGeometric (fun n=>(n:ℂ)-i) := by
    simpa only [sub_eq_add_neg] using ScalarGeometric.natCast.add (ScalarGeometric.const (-(i:ℂ)))
  have hr : ScalarGeometric (fun n=> -((r+n:ℕ):ℂ)) := by
    convert (ScalarGeometric.const (-1)).mul ((ScalarGeometric.const (r:ℂ)).add ScalarGeometric.natCast) using 1
    funext n; simp
  have hg := (PairFamilyGrowth.constPoly hU (MvPolynomial.C d)).mul hU
    (((PairFamilyGrowth.C hU (ScalarFamilyGrowth.index_const hU hi)).mul hU hc).add hU (hc.pderiv hU 0))
  have hh := ((PairFamilyGrowth.constPoly hU (MvPolynomial.C D)).mul hU
    (((PairFamilyGrowth.C hU (ScalarFamilyGrowth.index_const hU hr)).mul hU hc).add hU (hc.pderiv hU 1))).shiftGuard hU 1
  have hsum := (hg.add hU hh).add hU (hc.shiftedConvolution hU hu)
  apply PairFamilyGrowth.congr hU hsum
  intro n x hx
  by_cases hn : 0<n
  · have hnr : r+n-1=r+(n-1) := by omega
    simp [pairTransportFamily,hn,show 1≤n by omega, hnr,MvPolynomial.smul_eq_C_mul,mul_add]
  · have hnr : ¬1≤n := by omega
    simp [pairTransportFamily,hn,hnr,MvPolynomial.smul_eq_C_mul,mul_add]

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

theorem normalizedCrossFamilyGrowth (hC : IsDirectionCone C) (hm : 1 ≤ m) :
    ScalarFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1)))
      (fun n (a : Config m×Config 1)=>(normalizedCrossCoeff a.1 a.2 n:ℂ)) := by
  let S := C ×ˢ ({0}ᶜ:Set (Config 1))
  have hS : IsOpen S := hC.isOpen.prod isClosed_singleton.isOpen_compl
  refine ⟨normalizedCrossCoeff_smooth hC hm,fun a ha w=>?_⟩
  have hka (n : ℕ) (a : Config m×Config 1) (ha : a∈S) :
      AnalyticAt ℝ (fun z : Config m×Config 1=>normalizedCrossCoeff z.1 z.2 n) a := by
    have hx := (hC.isOpenCone hm).ne_zero _ ha.1
    have hy : a.2≠0 := ha.2
    have hXu : pairUnit a.1∈C := hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hx)) _ ha.1
    exact normalizedCrossCoeff_analyticAt a.1 a.2 hx hy ((hC.separated _ hXu).1) n
  have hx := (hC.isOpenCone hm).ne_zero _ ha.1
  have hy : a.2≠0 := ha.2
  have hXu : pairUnit a.1∈C := hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hx)) _ ha.1
  obtain ⟨A,hA,R,hR,h⟩ := normalizedCrossCoeff_angleJet_geometric a.1 a.2 hx hy ((hC.separated _ hXu).1) w
  refine ⟨A,hA,R,hR,fun n=>?_⟩
  change ‖scalarComplexWord w (fun a : Config m×Config 1=>(normalizedCrossCoeff a.1 a.2 n:ℂ)) a‖≤A*R^n
  rw [scalarComplexWord_ofReal hS w (hka n) ha,Complex.norm_real]
  exact h n

theorem SecondExpansion.shiftedTransportPoly_unit_growth (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) (i : ℕ)
    (hc : PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1)))
      (fun n x=>E.shiftedLogPoly φ i n x.1 x.2)) :
    PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1)))
      (fun n x=>E.shiftedTransportPoly φ i n (pairUnit x.1) (pairUnit x.2)) := by
  have hS := hC.isOpen.prod (isClosed_singleton : IsClosed ({0}:Set (Config 1))).isOpen_compl
  have hh := pairTransportFamily_growth hS hc (normalizedCrossFamilyGrowth hC hm)
    (slow.rate:ℂ) (D:ℂ) slow.index i
  apply hh.congr hS
  intro n x hx
  unfold shiftedTransportPoly pairTransportFamily
  simp only [E.shiftedLogPoly_unit φ hφ _ _ hC hm hx.1 hx.2,normalizedCrossCoeff]

end PairConeInitial
end MolecularGround
