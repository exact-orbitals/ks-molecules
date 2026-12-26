module
public import MolecularGround.Analysis.PairTagGrowthRepresentation
public import MolecularGround.Analysis.PairFamilyUnit
public import MolecularGround.Analysis.PairCoordinateLower
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma GrowthRepresentation.congr {S : Set E} {t : ℝ}
    {f g : ℕ→ℝ→ℝ→E→R3→ℂ} (hf : GrowthRepresentation S t f)
    (he : ∀ n l₀ l x,x∈S → g n l₀ l x=ᵐ[volume] f n l₀ l x) :
    GrowthRepresentation S t g := by
  obtain ⟨ι,hι,v,c,hv,hc,hh⟩ := hf
  exact ⟨ι,hι,v,c,hv,hc,fun n l₀ l x hx=>(he n l₀ l x hx).trans (hh n l₀ l x hx)⟩

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Lower-order forcing has a fixed weighted, all-word geometric
polynomial representation if the earlier coefficients have those
bounds. The number of terms is independent of the first Laurent index. -/
theorem SecondExpansion.shiftedLower_growth_representation (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (K : ℕ→ℕ) (w : ∀ k,Fin (K k)→R3→ℂ)
    (hcoord : ∀ k n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleCoeff k n l₀ l X U ∘ oneConfig)=ᵐ[volume]
        fun y=>∑ a,pairLogEval l₀ l (E.shiftedLogPoly (w k a) k n X U) • w k a y)
    {t : ℝ} (ht : 0<t) (hw : ∀ k a,HasWeight t (w k a))
    (i : ℕ)
    (hgrowth : ∀ k < i,∀ a,PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1)))
      (fun n x=>E.shiftedLogPoly (w k a) k n x.1 x.2)) :
    GrowthRepresentation (C ×ˢ ({0}ᶜ:Set (Config 1))) (t/2)
      (fun n l₀ l (x : Config m×Config 1) y=>
        E.shiftedLower i n l₀ l (pairUnit x.1) (pairUnit x.2) (oneConfig y)) := by
  let S := C ×ˢ ({0}ᶜ:Set (Config 1))
  let u := fun x : Config m×Config 1=>(pairUnit x.1,pairUnit x.2)
  have hS : IsOpen S := hC.isOpen.prod isClosed_singleton.isOpen_compl
  have hu : Set.MapsTo u S S := by
    intro x hx
    have hX : x.1≠0 := (hC.isOpenCone hm).ne_zero _ hx.1
    have hU : x.2≠0 := hx.2
    refine ⟨hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hX)) _ hx.1,?_⟩
    intro he
    have hh := pairUnit_norm x.2 hU
    rw [show pairUnit x.2=0 from he,norm_zero] at hh
    norm_num at hh
  have hugrowth (f : ℕ → Config m×Config 1→PairLogPolynomial)
      (hf : PairFamilyGrowth S f) : PairFamilyGrowth S (fun n x=>f n (u x)) :=
    hf.unit hC hm
  let inner (k : ℕ) (a : Fin (K k)) (n : ℕ) (l₀ l : ℝ) (x : Config m×Config 1) (y : R3) :=
    normalizedHigherTag mol (i+1-k) (pos (oneConfig y)) (tagExponent mol 1 slow.rate)
      ((n:ℤ)-(k:ℤ)) l₀
      (fun r V=>pairLogEval r l (E.shiftedLogPoly (w k a) k n (pairUnit x.1) V)) (pairUnit x.2)*w k a y
  let outer (a : ℕ) (b : Fin (K (i-1-a))) (n : ℕ) (l₀ l : ℝ) (x : Config m×Config 1) (y : R3) :=
    normalizedHigherTag mol (a+2) (pos (oneConfig y)) (tagExponent mol 2 D)
      (-((slow.index+n:ℕ):ℤ)) l
      (fun r V=>pairLogEval l₀ r (E.shiftedLogPoly (w (i-1-a) b) (i-1-a) n V (pairUnit x.2)))
        (pairUnit x.1)*w (i-1-a) b y
  have hin (k : ℕ) (hk : k < i) (a : Fin (K k)) : GrowthRepresentation S (t/2) (inner k a) := by
    let Q := ContinuousLinearMap.snd ℝ (Config m) (Config 1)
    let T := ContinuousLinearMap.inr ℝ (Config m) (Config 1)
    let J := fun n : ℕ=>(n:ℤ)-(k:ℤ)
    have hJ : ScalarGeometric (fun n=>((J n:ℝ):ℂ)) := by
      convert ScalarGeometric.natCast.add (ScalarGeometric.const (-(k:ℂ))) using 1
      funext n
      simp [J]
      ring
    have hs := normalizedHigherTag_growth_representation hS isDirectionCone_single (by decide)
      Q T (fun _=>rfl) (fun x hx=>hx.2) u hu
      (fun x hx=>pairUnit_norm x.2 hx.2) hugrowth mol (i+1-k) (by omega)
      (tagExponent mol 1 slow.rate)
      (isConeExponent_tagExponent mol 1 slow.rate isDirectionCone_single (by decide)).smooth
      0 J hJ (fun n x=>E.shiftedLogPoly (w k a) k n x.1 x.2) (hgrowth k hk a)
      (t:=t/2) (ε:=t/2) (by linarith) (w k a) (by simpa only [add_halves] using hw k a)
    apply hs.congr
    intro n l₀ l x hx
    exact ae_of_all _ fun y=>by
      have he (V : Config 1) : u x-T (Q (u x))+T V=(pairUnit x.1,V) := by
        change (pairUnit x.1-0+0,pairUnit x.2-pairUnit x.2+V)=_
        simp
      simp [inner,J,Q,T,he,u]
  have hout (a : ℕ) (ha : a < i) (b : Fin (K (i-1-a))) :
      GrowthRepresentation S (t/2) (outer a b) := by
    let Q := ContinuousLinearMap.fst ℝ (Config m) (Config 1)
    let T := ContinuousLinearMap.inl ℝ (Config m) (Config 1)
    let J := fun n : ℕ=> -((slow.index+n:ℕ):ℤ)
    have hJ : ScalarGeometric (fun n=>((J n:ℝ):ℂ)) := by
      convert (ScalarGeometric.const (-1)).mul ((ScalarGeometric.const (slow.index:ℂ)).add ScalarGeometric.natCast) using 1
      funext n
      simp [J]
    have hs := normalizedHigherTag_growth_representation hS hC hm
      Q T (fun _=>rfl) (fun x hx=>hx.1) u hu
      (fun x hx=>pairUnit_norm x.1 ((hC.isOpenCone hm).ne_zero _ hx.1)) hugrowth mol (a+2) (by omega)
      (tagExponent mol 2 D) (isConeExponent_tagExponent mol 2 D hC hm).smooth
      1 J hJ (fun n x=>E.shiftedLogPoly (w (i-1-a) b) (i-1-a) n x.1 x.2)
      (hgrowth (i-1-a) (by omega) b) (t:=t/2) (ε:=t/2) (by linarith)
      (w (i-1-a) b) (by simpa only [add_halves] using hw (i-1-a) b)
    apply hs.congr
    intro n l₀ l x hx
    exact ae_of_all _ fun y=>by
      have he (V : Config m) : u x-T (Q (u x))+T V=(V,pairUnit x.2) := by
        change (pairUnit x.1-pairUnit x.1+V,pairUnit x.2-0+0)=_
        simp
      simp [outer,J,Q,T,he,u]
  have h1 := GrowthRepresentation.finset_sum (Finset.range i) _
    (fun k hk=>GrowthRepresentation.finset_sum Finset.univ (inner k)
      (fun a _=>hin k (Finset.mem_range.1 hk) a))
  have h2 := GrowthRepresentation.finset_sum (Finset.range i) _
    (fun a ha=>(GrowthRepresentation.finset_sum Finset.univ (outer a)
      (fun b _=>hout a (Finset.mem_range.1 ha) b)).shiftGuard hS (a+2))
  apply (h1.add h2).congr
  intro n l₀ l x hx
  have hX0 := (hC.isOpenCone hm).ne_zero _ hx.1
  have hU0 : x.2≠0 := hx.2
  have hh := E.shiftedLower_coordinates hC hm K w hcoord i n l₀ l (hu hx).1 (hu hx).2
    (pairUnit_norm _ hX0) (pairUnit_norm _ hU0)
  filter_upwards [hh] with y hy
  change E.shiftedLower i n l₀ l (u x).1 (u x).2 (oneConfig y)=_
  rw [hy]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hn : a+2≤n
  · simp only [ite_eq_left hn,outer,u,show slow.index+n-(a+2)=slow.index+(n-(a+2)) by omega]
  · simp [hn]

end PairConeInitial
end MolecularGround
