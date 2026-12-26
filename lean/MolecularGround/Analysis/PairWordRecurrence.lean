module
public import MolecularGround.Analysis.PairWordJets
open Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pairWordForcing (K : ℕ) (u : ℕ→E→ℂ) (c g : ℕ→E→PairLogPolynomial)
    (w : List E) (n : ℕ) (x : E) : PairLogPolynomial :=
  pairLogWord K w (g n) x-pairMixedSum K u c (properWordSplits w) n x

/-- All derivative words of the true polynomial recurrence, with only
shorter coefficient words in the derivative forcing. -/
theorem pairLogRecurrence_word {U : Set E} (hU : IsOpen U)
    (K : ℕ) (c g : ℕ→E→PairLogPolynomial) (d D : ℂ) (r i : ℕ)
    (u : ℕ→E→ℂ)
    (hc : ∀ n,PairLogSmooth U (c n)) (hg : ∀ n,PairLogSmooth U (g n))
    (hcK : ∀ n x,x∈U → (c n x).totalDegree≤K)
    (hgK : ∀ n x,x∈U → (g n x).totalDegree≤K)
    (hu : ∀ n,ContDiffOn ℝ ∞ (u n) U)
    (hrec : ∀ n > i,∀ x∈U,
      (d*((n:ℂ)-i)) • c n x+d • pderiv 0 (c n x) =
      g n x+D • (((r+n-1:ℕ):ℂ) • c (n-1) x-pderiv 1 (c (n-1) x)) -
        ∑ k∈Finset.range (n-1),u (n-k-1) x • c k x)
    (w : List E) : ∀ n > i,∀ x∈U,
      (d*((n:ℂ)-i)) • pairLogWord K w (c n) x+d • pderiv 0 (pairLogWord K w (c n) x) =
      pairWordForcing K u c g w n x+
        D • (((r+n-1:ℕ):ℂ) • pairLogWord K w (c (n-1)) x-pderiv 1 (pairLogWord K w (c (n-1)) x)) -
        ∑ k∈Finset.range (n-1),u (n-k-1) x • pairLogWord K w (c k) x := by
  induction w with
  | nil=>simpa [pairLogWord,pairWordForcing,pairMixedSum,properWordSplits] using hrec
  | cons v w ih=>
    let cw := fun n=>pairLogWord K w (c n)
    let gw := fun n=>pairWordForcing K u c g w n
    have hcw : ∀ n,PairLogSmooth U (cw n) := fun n=>pairLogWord_smooth hU K w _ (hc n) (hcK n)
    have hgw : ∀ n,PairLogSmooth U (gw n) := fun n=>(pairLogWord_smooth hU K w _ (hg n) (hgK n)).sub
      (pairMixedSum_smooth hU K u c hu hc hcK _ n)
    have hcwK : ∀ n x,x∈U → (cw n x).totalDegree≤K := fun n=>pairLogWord_degree hU K w _ (hcK n)
    have hgwK : ∀ n x,x∈U → (gw n x).totalDegree≤K := fun n x hx=>(totalDegree_sub _ _).trans
      (max_le (pairLogWord_degree hU K w _ (hgK n) x hx) (pairMixedSum_degree hU K u c hcK _ n x hx))
    intro n hn x hx
    have h := pairLogRecurrence_directional hU K cw gw d D r i u hcw hgw hcwK hgwK hu ih v hx n hn
    dsimp only at h
    have hforce : pairLogDirectional K v (gw n) x-
        ∑ k∈Finset.range (n-1),(fderiv ℝ (u (n-k-1)) x v) • cw k x =
          pairWordForcing K u c g (v::w) n x := by
      unfold gw pairWordForcing
      rw [pairLogDirectional_sub hU K v (pairLogWord_smooth hU K w _ (hg n) (hgK n))
        (pairMixedSum_smooth hU K u c hu hc hcK _ n) (pairLogWord_degree hU K w _ (hgK n))
        (pairMixedSum_degree hU K u c hcK _ n) hx,pairMixedSum_directional hU K u c hu hc hcK _ n v hx]
      simp only [properWordSplits,pairMixedSum,List.map_cons,List.sum_cons,pairLogWord]
      have he : pairMixedTerm K u c ([v],w) n x =
          ∑ k∈Finset.range (n-1),(fderiv ℝ (u (n-k-1)) x v) • cw k x := by rfl
      rw [he]
      abel
    rw [hforce] at h
    exact h

/-- Growth of each proper mixed term needs only the shorter coefficient
word and the associated kernel derivative. -/
lemma pairMixedSum_geometric (K : ℕ) (u : ℕ→E→ℂ) (c : ℕ→E→PairLogPolynomial)
    (xs : List (List E×List E)) (x : E)
    (hu : ∀ ab∈xs,ScalarGeometric (fun n=>scalarComplexWord ab.1 (u n) x))
    (hc : ∀ ab∈xs,PairGeometric (fun n=>pairLogWord K ab.2 (c n) x)) :
    PairGeometric (fun n=>pairMixedSum K u c xs n x) := by
  induction xs with
  | nil=>exact PairGeometric.zero
  | cons a xs ih=>
    have ha := (hc a (by simp)).shiftedConvolution (hu a (by simp))
    have hp : PairGeometric (fun n=>pairMixedTerm K u c a n x) := by
      simpa [pairMixedTerm] using ha.neg
    exact hp.add (ih (fun ab hab=>hu ab (by simp [hab])) (fun ab hab=>hc ab (by simp [hab])))

/-- All fixed derivative words have geometric growth. Strong induction
on word length uses the exact differentiated recurrence and a finite
sum of terms whose coefficient derivative words are strictly shorter. -/
theorem pairLogRecurrence_allWord_geometric {U : Set E} (hU : IsOpen U)
    (K : ℕ) (c g : ℕ→E→PairLogPolynomial) (d D : ℂ) (hd : d≠0) (r i : ℕ)
    (u : ℕ→E→ℂ)
    (hc : ∀ n,PairLogSmooth U (c n)) (hg : ∀ n,PairLogSmooth U (g n))
    (hcK : ∀ n x,x∈U → (c n x).totalDegree≤K)
    (hgK : ∀ n x,x∈U → (g n x).totalDegree≤K)
    (hu : ∀ n,ContDiffOn ℝ ∞ (u n) U)
    (hrec : ∀ n > i,∀ x∈U,
      (d*((n:ℂ)-i)) • c n x+d • pderiv 0 (c n x) =
      g n x+D • (((r+n-1:ℕ):ℂ) • c (n-1) x-pderiv 1 (c (n-1) x)) -
        ∑ k∈Finset.range (n-1),u (n-k-1) x • c k x)
    {x : E} (hx : x∈U)
    (hgu : ∀ w : List E,ScalarGeometric (fun n=>scalarComplexWord w (u n) x))
    (hgg : ∀ w : List E,PairGeometric (fun n=>pairLogWord K w (g n) x))
    (w : List E) : PairGeometric (fun n=>pairLogWord K w (c n) x) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind l ih=>
    have hmix := pairMixedSum_geometric K u c (properWordSplits w) x
      (fun ab _=>hgu _) (fun ab hab=>ih ab.2.length (by rw [←hlen]; exact properWordSplits_right_shorter w ab hab) ab.2 rfl)
    have hforce : PairGeometric (fun n=>pairWordForcing K u c g w n x) := (hgg w).sub hmix
    exact pairLogRecurrence_geometric_of_growth _ _ d D hd r i _ K
      (fun n=>pairLogWord_degree hU K w _ (hcK n) x hx) hforce (hgu [])
      (fun n hn=>pairLogRecurrence_word hU K c g d D r i u hc hg hcK hgK hu hrec w n hn x hx)
end MolecularGround
