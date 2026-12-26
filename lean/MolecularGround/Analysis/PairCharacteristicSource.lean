module
public import MolecularGround.Analysis.PairAllOrderGrowth
open Filter Topology MeasureTheory MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The complete projected formal transport, including its finite
initial block at n≤i, with the forcing projected from the lower
source. The convolution and preceding outer-power term are exact. -/
theorem SecondExpansion.exists_characteristicSource (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ) (i : ℕ) :
    ∃ g : ℕ → (Config m × Config 1) → PairLogPolynomial,
      PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1))) g ∧
      (∀ n l₀ l a,a∈C ×ˢ ({0}ᶜ:Set (Config 1)) →
        pairLogEval l₀ l (g n a)=
          -(∫ y,inner ℂ (φ y) (E.shiftedLower i n l₀ l (pairUnit a.1) (pairUnit a.2) (oneConfig y)))) ∧
      ∀ (n : ℕ) a,a∈C ×ˢ ({0}ᶜ:Set (Config 1)) →
        let c := fun k=>E.shiftedLogPoly φ i k a.1 a.2
        (slow.rate:ℂ) • (((n:ℂ)-i) • c n+pderiv 0 (c n)) =
          g n a+(if 0<n then
            (D:ℂ) • (((slow.index+n-1:ℕ):ℂ) • c (n-1)-pderiv 1 (c (n-1))) else 0) -
            ∑ k∈Finset.range (n-1),(normalizedCrossCoeff a.1 a.2 (n-k-1):ℂ) • c k := by
  let S := C ×ˢ ({0}ᶜ:Set (Config 1))
  have hS : IsOpen S := hC.isOpen.prod isClosed_singleton.isOpen_compl
  obtain ⟨t,ht,h⟩ := E.exists_coordinateLogExpansion hC hm levels inverse
  choose K w hw hcoord using h
  have hlower : GrowthRepresentation S (t/2)
      (fun n l₀ l (x : Config m×Config 1) y=>
        E.shiftedLower i n l₀ l (pairUnit x.1) (pairUnit x.2) (oneConfig y)) :=
    E.shiftedLower_growth_representation hC hm K w hcoord ht hw i
      (fun k hk a=>E.allOrderGrowth hD hC hm levels inverse k (w k a) ((hw k a).memLp ht.le))
  have ht' : 0≤t/2 := by positivity
  obtain ⟨g,hg,hge⟩ := hlower.project hS ht' φ hφ.memLp
  let gp := fun n a=> -g n a
  have hg' : PairFamilyGrowth S gp := hg.neg hS
  refine ⟨gp,hg',?_,?_⟩
  · intro n l₀ l a ha
    simp only [gp,pairLogEval,map_neg]
    exact congrArg Neg.neg (hge n l₀ l a ha)
  · intro n a ha
    have hX0 := (hC.isOpenCone hm).ne_zero _ ha.1
    have hU0 : a.2≠0 := ha.2
    have hX : pairUnit a.1∈C := hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hX0)) _ ha.1
    have hU : pairUnit a.2∈({0}ᶜ:Set (Config 1)) := by
      intro hh
      have h := pairUnit_norm a.2 hU0
      rw [show pairUnit a.2=0 from hh,norm_zero] at h
      norm_num at h
    have hlowerMem (n : ℕ) (l₀ l : ℝ) :
        MemLp (fun y=>E.shiftedLower i n l₀ l (pairUnit a.1) (pairUnit a.2) (oneConfig y)) 2 volume := by
      obtain ⟨ι,hι,v,p,hv,hp,he⟩ := hlower
      exact (memLp_finsetSum Finset.univ (fun j _=>((hv j).memLp ht').const_mul (pairLogEval l₀ l (p j n a)))).ae_eq (he n l₀ l a ha).symm
    have hz : E.shiftedTransportPoly φ i n (pairUnit a.1) (pairUnit a.2)+g n a=0 := by
      apply pairLogEval_injective
      intro l₀ l
      have hh := E.shiftedTransport_projected hD hC hm levels inverse i n l₀ l
        (pairUnit_norm a.1 hX0) (pairUnit_norm a.2 hU0) hX hU hφ
      rw [integral_inner_add hφ.memLp (E.shiftedTransport_memLp i n l₀ l _ _) (hlowerMem n l₀ l)] at hh
      simp only [pairLogEval,map_add,map_zero]
      change pairLogEval l₀ l (E.shiftedTransportPoly φ i n (pairUnit a.1) (pairUnit a.2))+
          pairLogEval l₀ l (g n a)=0
      rw [E.shiftedTransportPoly_eval φ hφ.memLp,hge n l₀ l a ha]
      exact hh
    unfold shiftedTransportPoly at hz
    simp only [E.shiftedLogPoly_unit φ hφ.memLp _ _ hC hm ha.1 ha.2] at hz
    dsimp only
    by_cases hn : 0<n
    · simp only [if_pos hn] at hz ⊢
      simp only [smul_add,smul_sub,smul_smul,neg_smul,smul_neg] at hz ⊢
      unfold gp
      apply sub_eq_zero.mp
      convert hz using 1 <;> abel
    · simp only [if_neg hn] at hz ⊢
      unfold gp
      apply sub_eq_zero.mp
      convert hz using 1 <;> abel

end PairConeInitial
end MolecularGround
