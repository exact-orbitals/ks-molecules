module
public import MolecularGround.Analysis.PairProjectedContinuation
public import MolecularGround.Analysis.PairAdmissibleFiniteCombination
open Filter Topology MeasureTheory MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The reduced inverse gives the complete next projection,
including the level part and the orthogonal complement. The previous
order and true strictly lower source must already be continued. -/
theorem SecondExpansion.nextProjectionContinuation (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse) (i : ℕ)
    (hprev : ∀ φ : R3→ℂ,MemLp φ 2 volume → E.HasProjectedContinuation φ i)
    (hlev : ∀ φ : R3→ℂ,IsBoundState mol (L+1/2*slow.rate^2) φ →
      E.HasProjectedContinuation φ (i+1))
    (hsource : ∀ φ : R3→ℂ,MemLp φ 2 volume → E.HasProjectedSourceContinuation φ i)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) :
    E.HasProjectedContinuation φ (i+1) := by
  let S := C ×ˢ ({0}ᶜ : Set (Config 1))
  let V := S∩pairNonparallel m
  obtain ⟨N,a,ha,ψ,hψ,p,hp,hpe,hdecomp⟩ := E.exists_projectionDecomposition hD.ne' hC hm levels inverse i φ hφ
  choose F hF hFe using fun j : Fin N=>hlev (a j) (ha j)
  obtain ⟨P,hP,hPe⟩ := hprev ψ hψ
  obtain ⟨hT,hTe⟩ := E.transportContinuation hD hC hm levels inverse hψ i hP hPe
  obtain ⟨G,hG,g,hge,hGe⟩ := hsource ψ hψ
  have hgp : ∀ n x,x∈S → g n x= -p n x := by
    intro n x hx
    apply pairLogEval_injective
    intro l₀ l
    rw [hge n l₀ l x hx]
    simp only [pairLogEval,map_neg]
    rw [←hpe n l₀ l x hx]
    rfl
  let I := Fin N ⊕ Fin 2
  let f : I→(Config m×Config 1)×ℝ→ℝ→ℂ :=
    Sum.elim F (fun k=>if k=0 then pairReducedTransport D slow.rate slow.index i P else G)
  let c : I→ℕ → Config m×Config 1→PairLogPolynomial :=
    Sum.elim (fun j n x=>E.shiftedLogPoly (a j) (i+1) n x.1 x.2)
      (fun k n x=>if k=0 then E.shiftedTransportPoly ψ i n (pairUnit x.1) (pairUnit x.2) else g n x)
  let z : I→ℂ := Sum.elim (fun j=>∫ y,inner ℂ (φ y) (a j y)) (fun k=>if k=0 then -1 else 1)
  have hclass (v : I) : IsPairAdmissiblePolynomial V (slow.rate/D) (f v) 0 := by
    cases v with
    | inl j => exact hF j
    | inr k => fin_cases k
               · simpa [f] using hT
               · simpa [f] using hG
  have hsum (v : I) : ∀ x∈V,∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D slow.rate x*Real.log (1-D*t/slow.rate)) • f v (x,t) τ=
        pairCharacteristicSum D slow.rate τ (fun n=>c v n x) t := by
    cases v with
    | inl j => exact hFe j
    | inr k =>
      intro x hx
      by_cases hk : k=0
      · simpa only [f,c,Sum.elim_inr,hk,if_pos] using hTe x hx
      · simpa only [f,c,Sum.elim_inr,hk,if_false] using hGe x hx
  have hcoeff (v : I) (x : Config m×Config 1) (hx : x∈V) :
      ∃ K : ℕ,(∀ n,(c v n x).totalDegree≤K) ∧ PairGeometric (fun n=>c v n x) := by
    have haux (d : ℕ → Config m×Config 1→PairLogPolynomial) (hd : PairFamilyGrowth S d) :
        ∃ K : ℕ,(∀ n,(d n x).totalDegree≤K) ∧ PairGeometric (fun n=>d n x) := by
      obtain ⟨K,_,hK,hG⟩ := hd
      exact ⟨K,fun n=>hK n x hx.1,hG x hx.1 []⟩
    cases v with
    | inl j => exact haux _ (E.allOrderGrowth hD.ne' hC hm levels inverse (i+1) (a j) (ha j).memLp)
    | inr k =>
      by_cases hk : k=0
      · simpa only [c,Sum.elim_inr,hk,if_pos] using haux _ (E.shiftedTransportPoly_unit_growth hC hm ψ hψ i
          (E.allOrderGrowth hD.ne' hC hm levels inverse i ψ hψ))
      · obtain ⟨K,hK,hpg⟩ := haux _ hp
        have he : (fun n=>c (Sum.inr k) n x)=fun n=>-p n x := by
          funext n
          simp [c,hk,hgp n x hx.1]
        refine ⟨K,fun n=>?_,?_⟩
        · rw [show c (Sum.inr k) n x= -p n x from congrFun he n]
          simpa using hK n
        · rw [he]
          exact hpg.neg
  obtain ⟨hZ,hZe⟩ := admissibleFiniteCombination D slow.rate c z f hclass hcoeff hsum
  refine ⟨fun q τ=>∑ v,z v*f v q τ,hZ,fun x hx=>?_⟩
  obtain ⟨R,hR,hE⟩ := hZe x hx
  refine ⟨R,hR,fun t ht htR τ=>?_⟩
  rw [hE t ht htR τ]
  congr 1
  funext n
  rw [hdecomp n x hx.1,Fintype.sum_sum_type,Fin.sum_univ_two]
  simp [z,c,hgp n x hx.1]
  ring
end PairConeInitial
end MolecularGround
