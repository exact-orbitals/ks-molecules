module
public import MolecularGround.Analysis.PairPolynomialJetLinear
open Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative of the exact regular-singular polynomial recurrence on an
open angular patch. The derivative forcing is the original forcing's
derivative plus one convolution with the derivative of the kernel. -/
theorem pairLogRecurrence_directional {U : Set E} (hU : IsOpen U)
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
    (v : E) {x : E} (hx : x∈U) :
    ∀ n > i,
      let c' := fun n=>pairLogDirectional K v (c n) x
      (d*((n:ℂ)-i)) • c' n+d • pderiv 0 (c' n) =
      (pairLogDirectional K v (g n) x-
        ∑ k∈Finset.range (n-1),(fderiv ℝ (u (n-k-1)) x v) • c k x) +
        D • (((r+n-1:ℕ):ℂ) • c' (n-1)-pderiv 1 (c' (n-1))) -
        ∑ k∈Finset.range (n-1),u (n-k-1) x • c' k := by
  intro n hn
  let a := d*((n:ℂ)-i)
  let b : ℂ := ((r+n-1:ℕ):ℂ)
  let p := fun y=>a • c n y
  let q := fun y=>d • pderiv 0 (c n y)
  let s := fun y=>b • c (n-1) y
  let t := fun y=>pderiv 1 (c (n-1) y)
  let z := fun y=>D • (s y-t y)
  let f := fun k y=>u (n-k-1) y • c k y
  let F := fun y=>∑ k∈Finset.range (n-1),f k y
  have hp : PairLogSmooth U p := (hc n).smul contDiffOn_const
  have hq : PairLogSmooth U q := ((hc n).pderiv 0).smul contDiffOn_const
  have hs : PairLogSmooth U s := (hc (n-1)).smul contDiffOn_const
  have ht : PairLogSmooth U t := (hc (n-1)).pderiv 1
  have hz : PairLogSmooth U z := (hs.sub ht).smul contDiffOn_const
  have hf (k : ℕ) : PairLogSmooth U (f k) := (hc k).smul (hu _)
  have hF : PairLogSmooth U F := PairLogSmooth.sum _ _ (fun k _=>hf k)
  have hpK (y : E) (hy : y∈U) : (p y).totalDegree≤K :=
    (totalDegree_smul_le _ _).trans (hcK n y hy)
  have hqK (y : E) (hy : y∈U) : (q y).totalDegree≤K :=
    (totalDegree_smul_le _ _).trans ((pairPDeriv_degree_le _ _).trans (hcK n y hy))
  have hsK (y : E) (hy : y∈U) : (s y).totalDegree≤K :=
    (totalDegree_smul_le _ _).trans (hcK _ y hy)
  have htK (y : E) (hy : y∈U) : (t y).totalDegree≤K :=
    (pairPDeriv_degree_le _ _).trans (hcK _ y hy)
  have hstK (y : E) (hy : y∈U) : (s y-t y).totalDegree≤K :=
    (totalDegree_sub _ _).trans (max_le (hsK y hy) (htK y hy))
  have hzK (y : E) (hy : y∈U) : (z y).totalDegree≤K :=
    (totalDegree_smul_le _ _).trans (hstK y hy)
  have hfK (k : ℕ) (y : E) (hy : y∈U) : (f k y).totalDegree≤K :=
    (totalDegree_smul_le _ _).trans (hcK _ y hy)
  have hFK (y : E) (hy : y∈U) : (F y).totalDegree≤K :=
    totalDegree_finsetSum_le fun k _=>hfK k y hy
  have hgzK (y : E) (hy : y∈U) : (g n y+z y).totalDegree≤K :=
    (totalDegree_add _ _).trans (max_le (hgK n y hy) (hzK y hy))
  have he : Set.EqOn (fun y=>p y+q y) (fun y=>g n y+z y-F y) U :=
    fun y hy=>hrec n hn y hy
  have h := pairLogDirectional_congr hU K v he hx
  rw [pairLogDirectional_add hU K v hp hq hpK hqK hx,
    pairLogDirectional_sub hU K v ((hg n).add hz) hF hgzK hFK hx,
    pairLogDirectional_add hU K v (hg n) hz (hgK n) hzK hx] at h
  have hp' := pairLogDirectional_const_smul hU K v (hc n) a (hcK n) hx
  have hq' := pairLogDirectional_const_smul hU K v ((hc n).pderiv 0) d
    (fun y hy=>(pairPDeriv_degree_le _ _).trans (hcK n y hy)) hx
  rw [pairLogDirectional_pderiv hU K v (hc n) (hcK n) 0 hx] at hq'
  have hz' := pairLogDirectional_const_smul hU K v (hs.sub ht) D hstK hx
  rw [pairLogDirectional_sub hU K v hs ht hsK htK hx] at hz'
  have hs' := pairLogDirectional_const_smul hU K v (hc (n-1)) b (hcK (n-1)) hx
  have ht' := pairLogDirectional_pderiv hU K v (hc (n-1)) (hcK (n-1)) 1 hx
  change pairLogDirectional K v z x=D • (pairLogDirectional K v s x-pairLogDirectional K v t x) at hz'
  rw [show pairLogDirectional K v s x=b • pairLogDirectional K v (c (n-1)) x from hs',
    show pairLogDirectional K v t x=pderiv 1 (pairLogDirectional K v (c (n-1)) x) from ht'] at hz'
  have hF' := pairLogDirectional_sum hU K v (Finset.range (n-1)) f (fun k _=>hf k)
    (fun k _=>hfK k) hx
  have hf' (k : ℕ) : pairLogDirectional K v (f k) x =
      u (n-k-1) x • pairLogDirectional K v (c k) x+
      (fderiv ℝ (u (n-k-1)) x v) • c k x :=
    pairLogDirectional_smul hU K v (hc k) (hu _) (hcK k) hx
  rw [Finset.sum_congr rfl (fun k _=>hf' k),Finset.sum_add_distrib] at hF'
  change pairLogDirectional K v p x+pairLogDirectional K v q x=
    pairLogDirectional K v (g n) x+pairLogDirectional K v z x-pairLogDirectional K v F x at h
  rw [show pairLogDirectional K v p x=a • pairLogDirectional K v (c n) x from hp',
    show pairLogDirectional K v q x=d • pderiv 0 (pairLogDirectional K v (c n) x) from hq',
    hz',show pairLogDirectional K v F x=_ from hF'] at h
  dsimp only [a,b] at h ⊢
  rw [h]
  abel

end MolecularGround
