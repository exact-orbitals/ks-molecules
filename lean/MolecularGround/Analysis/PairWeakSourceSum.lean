module
public import MolecularGround.Analysis.PairWeakProjectionSum
open MeasureTheory Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround.PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

lemma hasSum_shift_mul {b : ℕ→ℂ} {s : ℂ} (h : HasSum b s) (t : ℝ) (p : ℕ)
    (c : ℕ→ℂ) (hc : ∀ n, b n=(t^n:ℝ) • c n) :
    HasSum (fun n=>(t^n:ℝ) • (if p ≤ n then c (n-p) else 0))
      ((t^p:ℝ) • s) := by
  refine ((add_left_injective p).hasSum_iff fun n hn=>?_).1 ?_
  · rw [ite_eq_right fun h=>hn ⟨n-p,Nat.sub_add_cancel h⟩,smul_zero]
  · refine (congrArg (HasSum · _) (funext fun n=>?_)).mpr (h.const_smul (t^p))
    simp only [Function.comp_apply,Nat.le_add_left,ite_true,Nat.add_sub_cancel,hc,smul_smul,pow_add,mul_comm]

theorem SecondExpansion.projected_source_sum (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (i : ℕ) (K : ℕ→ℕ) (w : ∀ k,Fin (K k)→R3→ℂ)
    (hco : ∀ k n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleCoeff k n l₀ l X U ∘ oneConfig)=ᵐ[volume]
        fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w k j) k n X U) • w k j y)
    {s : ℝ} (hs : 0<s) (hw : ∀ k j,HasWeight s (w k j))
    {φ : R3→ℂ} (hφ : MemLp φ 2 volume)
    {V : Set (Config m×Config 1)} (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    (hVC : ∀ a∈V,a.1∈C)
    (F : ∀ k,Fin (K k)→(Config m×Config 1)×ℝ→ℝ→ℂ)
    (hF : ∀ k j,IsPairAdmissiblePolynomial V (slow.rate/D) (F k j) 0)
    (hFc : ∀ k j,HasPairExpansion V D slow.rate (F k j) (fun n a=>E.shiftedLogPoly (w k j) k n a.1 a.2))
    {a : Config m×Config 1} (ha : a∈V) (hX : ‖a.1‖=1) (hU : ‖a.2‖=1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ τ,
      HasSum (fun n : ℕ=>(t^n:ℝ) • ∫ y,inner ℂ (φ y)
        (E.shiftedLower i n (pairCharacteristicInnerLog D slow.rate τ t)
          (pairCharacteristicOuterLog D slow.rate τ t) a.1 a.2 (oneConfig y)))
      (Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) •
        ∫ y,inner ℂ (φ y) (pairSource mol D slow.rate slow.index w F i (a,t) τ y)) := by
  let d := slow.rate
  have hd := slow.rate_pos
  have hi (k : Fin i) (j : Fin (K k)) := (hFc k j).innerTag_projectedSum (mol:=mol)
    hD hd hV hV' (show 2 ≤ i + 1 - (k : ℕ) by omega) (-(k:ℤ)) (hF k j) hφ hs (hw k j) ha hU
  have ho (k : Fin i) (j : Fin (K (i-1-k))) := (hFc _ j).outerTag_projectedSum (mol:=mol)
    hC hD hd hV hV' hVC (show 2 ≤ (k : ℕ) + 2 by omega) (-(slow.index:ℤ)) (hF _ j)
    hφ hs (hw _ j) ha hX
  have hi' : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ k : Fin i,∀ j : Fin (K k),_ :=
    eventually_all.2 fun k=>eventually_all.2 (hi k)
  have ho' : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ k : Fin i,∀ j : Fin (K (i-1-k)),_ :=
    eventually_all.2 fun k=>eventually_all.2 (ho k)
  filter_upwards [hi',ho',Ioo_mem_nhdsGT (div_pos hd hD)] with t hit hot ht τ
  let l₀ := pairCharacteristicInnerLog D d τ t
  let l := pairCharacteristicOuterLog D d τ t
  let P := Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d))
  let I (k : Fin i) (j : Fin (K k)) (n : ℕ) :=
    ∫ y,inner ℂ (φ y) (normalizedHigherTag mol (i+1-k) (pos (oneConfig y))
      (tagExponent mol 1 d) ((n:ℤ)-(k:ℤ)) l₀
      (fun z U=>pairLogEval z l (E.shiftedLogPoly (w k j) k n a.1 U)) a.2*w k j y)
  let O (k : Fin i) (j : Fin (K (i-1-k))) (n : ℕ) :=
    ∫ y,inner ℂ (φ y) (normalizedHigherTag mol (k+2) (pos (oneConfig y))
      (tagExponent mol 2 D) (-(slow.index:ℤ)-n) l
      (fun z X=>pairLogEval l₀ z (E.shiftedLogPoly (w (i-1-k) j) (i-1-k) n X a.2)) a.1*w (i-1-k) j y)
  let I₀ (k : Fin i) (j : Fin (K k)) :=
    ∫ y,inner ℂ (φ y) (pairInnerTag mol D d (i+1-k) (fun _ : Fin 1=>y)
      (tagExponent mol 1 d) (-(k:ℤ)) (F k j) (a,t) τ*w k j y)
  let O₀ (k : Fin i) (j : Fin (K (i-1-k))) :=
    ∫ y,inner ℂ (φ y) (pairOuterTag mol D d (k+2) (fun _ : Fin 1=>y)
      (tagExponent mol 2 D) (-(slow.index:ℤ)) (F (i-1-k) j) (a,t) τ*w (i-1-k) j y)
  have hI k j : HasSum (fun n : ℕ=>(t^n:ℝ) • I k j n) (P • I₀ k j) := by
    simpa only [I,I₀,P,l₀,l,d,pos_oneConfig_eq,sub_eq_add_neg] using hit k j τ
  have hO k j : HasSum (fun n : ℕ=>(t^n:ℝ) • O k j n) (P • O₀ k j) := by
    simpa only [O,O₀,P,l₀,l,d,pos_oneConfig_eq] using hot k j τ
  have hO' k j := hasSum_shift_mul (hO k j) t (k+2) (O k j) (fun _=>rfl)
  have hsumI := LaurentLogSeries.hasSum_finset Finset.univ
    (fun k n=>∑ j,(t^n:ℝ) • I k j n) (fun k=>∑ j,P • I₀ k j)
    (fun k _=>LaurentLogSeries.hasSum_finset Finset.univ _ _ (fun j _=>hI k j))
  have hsumO := LaurentLogSeries.hasSum_finset Finset.univ
    (fun (k : Fin i) n=>∑ j,(t^n:ℝ) • (if (k:ℕ)+2 ≤ n then O k j (n-(k+2)) else 0))
    (fun (k : Fin i)=>∑ j,(t^((k:ℕ)+2):ℝ) • (P • O₀ k j))
    (fun k _=>LaurentLogSeries.hasSum_finset Finset.univ _ _ (fun j _=>hO' k j))
  have hsum := hsumI.add hsumO
  convert hsum using 1
  · funext n
    have hco' := E.shiftedLower_coordinates hC hm K w hco i n l₀ l (hVC _ ha)
      (hV' ha).2.1 hX hU
    rw [integral_congr_ae (hco'.mono fun y hy=>congrArg (inner ℂ (φ y)) hy)]
    have hInt {k : ℕ} {C' : Set (Config k)} (hC' : IsDirectionCone C') {X : Config k} (hX : X∈C')
        {h : ℕ} (hh : 2 ≤ h) (γ : Config k → ℝ) (j : ℤ) (l : ℝ) (b : ℝ → Config k → ℂ)
        {J : ℕ} (e : Fin (K J)) : Integrable (fun y : R3=>inner ℂ (φ y)
          (normalizedHigherTag mol h (pos (oneConfig y)) γ j l b X*w J e y)) :=
      (integral_inner_affine hφ hs (hw J e) (tagMultipole_growth mol hC' hX (by omega))
        (u := fun y=>normalizedHigherTag mol h (pos y) γ j l b X)
        fun y=>normalizedHigherTag_sub mol h (pos y) (pos 0) γ j l b X).1
    have h1 (k : Fin i) (j : Fin (K k)) := hInt isDirectionCone_single (hV' ha).2.1
      (show 2 ≤ i + 1 - (k : ℕ) by omega) (tagExponent mol 1 d) ((n:ℤ)-(k:ℤ)) l₀
      (fun z U=>pairLogEval z l (E.shiftedLogPoly (w k j) k n a.1 U)) j
    have h2 (k : Fin i) (j : Fin (K (i-1-k))) := hInt hC (hVC _ ha)
      (show 2 ≤ (k : ℕ) + 2 by omega) (tagExponent mol 2 D) (-((slow.index+n-(k+2):ℕ):ℤ)) l
      (fun z X=>pairLogEval l₀ z (E.shiftedLogPoly (w (i-1-k) j) (i-1-k) (n-(k+2)) X a.2)) j
    have h3 (k : Fin i) : Integrable (fun y : R3=>if (k:ℕ)+2 ≤ n then ∑ j,
      inner ℂ (φ y) (normalizedHigherTag mol (k+2) (pos (oneConfig y))
        (tagExponent mol 2 D) (-((slow.index+n-(k+2):ℕ):ℤ)) l
        (fun z X=>pairLogEval l₀ z (E.shiftedLogPoly (w (i-1-k) j) (i-1-k) (n-(k+2)) X a.2)) a.1*w (i-1-k) j y)
      else 0) := by
      split_ifs
      · exact integrable_finsetSum _ fun j _=>h2 k j
      · exact integrable_zero _ _ _
    simp only [Finset.sum_range,inner_add_right,inner_sum,apply_ite (inner ℂ (φ _)),inner_zero_right]
    rw [integral_add (integrable_finsetSum _ fun k _=>integrable_finsetSum _ fun j _=>h1 k j)
      (integrable_finsetSum _ fun k _=>h3 k),integral_finsetSum _ fun k _=>integrable_finsetSum _ fun j _=>h1 k j,
      integral_finsetSum _ fun k _=>h3 k]
    simp only [smul_add,Finset.smul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [integral_finsetSum _ fun j _=>h1 k j,Finset.smul_sum]
    · apply Finset.sum_congr rfl
      intro k _
      split_ifs with hk
      · rw [integral_finsetSum _ fun j _=>h2 k j]
        have hh : -((slow.index+n-(k+2):ℕ):ℤ)=-(slow.index:ℤ)-(n-(k+2):ℕ) := by omega
        simp only [hh,O,Finset.smul_sum]
      · simp
  · rw [(integral_inner_pairSource hC hD hd hV hV' hVC hs (fun k _ j=>hw k j)
      (fun k _ j=>hF k j) slow.index hφ).2 a ha t ht τ]
    simp only [Finset.sum_range,smul_add,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm _ _ _

end MolecularGround.PairConeInitial
