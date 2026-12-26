module
public import MolecularGround.Analysis.PairProjectedIdentity
open MeasureTheory Filter Topology MvPolynomial Set
@[expose] public noncomputable section
namespace MolecularGround.PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The arbitrary-test projection decomposition holds throughout
the real ratio interval. The inverse/level tests are fixed before
the angles and ratios, and no coordinate span invariance is assumed. -/
theorem SecondExpansion.exists_projectionIdentity (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (K : ℕ→ℕ) (w : ∀ k,Fin (K k)→R3→ℂ)
    (hco : ∀ k n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleCoeff k n l₀ l X U ∘ oneConfig)=ᵐ[volume]
        fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w k j) k n X U) • w k j y)
    {s : ℝ} (hs : 0<s) (hw : ∀ k j,HasWeight s (w k j))
    {V : Set (Config m×Config 1)} (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    (hVC : ∀ a∈V,a.1∈C)
    (F : ∀ k,Fin (K k)→(Config m×Config 1)×ℝ→ℝ→ℂ)
    (hF : ∀ k j,IsPairAdmissiblePolynomial V (slow.rate/D) (F k j) 0)
    (hFc : ∀ k j,HasPairExpansion V D slow.rate (F k j) (fun n a=>E.shiftedLogPoly (w k j) k n a.1 a.2))
    (i : ℕ) (φ : R3→ℂ) (hφ : MemLp φ 2 volume) :
    ∃ N : ℕ,∃ a : Fin N→R3→ℂ,(∀ j,IsBoundState mol (L+1/2*slow.rate^2) (a j)) ∧
      ∃ ψ : R3→ℂ,MemLp ψ 2 volume ∧
      ∀ b∈V,‖b.1‖=1 → ‖b.2‖=1 → ∀ t∈Ioo 0 (slow.rate/D),∀ τ,
        pairProjection w F (i+1) φ (b,t) τ =
          (∑ j,(∫ y,inner ℂ (φ y) (a j y))*pairProjection w F (i+1) (a j) (b,t) τ) -
          (pairTransport D slow.rate slow.index i (pairProjection w F i ψ) (b,t) τ+
            ∫ y,inner ℂ (ψ y) (pairSource mol D slow.rate slow.index w F i (b,t) τ y)) := by
  obtain ⟨N,a,ha,ψ,hψ,p,hp,hpe,hdecomp⟩ := E.exists_projectionDecomposition hD.ne' hC hm levels inverse i φ hφ
  refine ⟨N,a,ha,ψ,hψ,?_⟩
  intro b hb hX hU t ht τ
  let d := slow.rate
  let z := fun j=>∫ y,inner ℂ (φ y) (a j y)
  let P := fun p τ=>∑ j,z j*pairProjection w F (i+1) (a j) p τ
  let Q := pairProjection w F i ψ
  let U := pairProjection w F (i+1) φ
  let S := fun p τ=>∫ y,inner ℂ (ψ y) (pairSource mol D d slow.index w F i p τ y)
  have hwLp k j := (hw k j).memLp hs.le
  have hproj (φ : R3→ℂ) (hφ : MemLp φ 2 volume) :=
    E.projected_coordinate_sum (i+1) (w (i+1)) (hwLp (i+1)) φ hφ (F (i+1)) (hFc (i+1)) hb
      (fun n l₀ l=>hco (i+1) n l₀ l b.1 b.2 (hV' hb).2.1)
  have hP := eventually_all.2 (fun j : Fin N=>hproj (a j) (ha j).memLp)
  have hU' := hproj φ hφ
  have hQ := E.projected_transport_sum hD hC hm levels inverse i (w i) (hwLp i) ψ hψ hV hV' hVC
    (F i) (hF i) (hFc i) hb hX hU (fun n l₀ l=>hco i n l₀ l b.1 b.2 (hV' hb).2.1)
  have hS := E.projected_source_sum hD hC hm i K w hco hs hw hψ hV hV' hVC F hF hFc hb hX hU
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ τ,U (b,t) τ=P (b,t) τ-
      (pairTransport D d slow.index i Q (b,t) τ+S (b,t) τ) := by
    filter_upwards [hP,hU',hQ,hS,Ioo_mem_nhdsGT (div_pos slow.rate_pos hD)] with t hP hU0 hQ hS ht τ
    let l₀ := pairCharacteristicInnerLog D d τ t
    let l := pairCharacteristicOuterLog D d τ t
    let e := Real.exp (pairPhaseResidue D d b*Real.log (1-D*t/d))
    have hPL := LaurentLogSeries.hasSum_finset Finset.univ
      (fun j n=>z j*pairCharacteristicTerm D d τ (fun n=>E.shiftedLogPoly (a j) (i+1) n b.1 b.2) n t)
      (fun j=>z j*(e • pairProjection w F (i+1) (a j) (b,t) τ))
      (fun j _=>(hP j τ).mul_left (z j))
    have hs' := hPL.sub ((hQ τ).add (hS τ))
    have hterm (n : ℕ) : pairCharacteristicTerm D d τ (fun n=>E.shiftedLogPoly φ (i+1) n b.1 b.2) n t =
        (∑ j,z j*pairCharacteristicTerm D d τ (fun n=>E.shiftedLogPoly (a j) (i+1) n b.1 b.2) n t)-
        ((t^n:ℝ) • (∫ y,inner ℂ (ψ y) (E.shiftedTransport i n l₀ l b.1 b.2 (oneConfig y)))+
         (t^n:ℝ) • (∫ y,inner ℂ (ψ y) (E.shiftedLower i n l₀ l b.1 b.2 (oneConfig y)))) := by
      have hh := congrArg (pairLogEval l₀ l)
        (hdecomp n b ⟨hVC _ hb,(hV' hb).2.1⟩)
      simp only [pairLogEval,map_sub,map_sum,map_mul,MvPolynomial.eval_C,map_add,pairUnit_eq_self _ hX,pairUnit_eq_self _ hU] at hh
      change pairLogEval l₀ l (E.shiftedLogPoly φ (i+1) n b.1 b.2) = _ at hh
      have ht1 := E.shiftedTransportPoly_eval ψ hψ i n l₀ l b.1 b.2
      have ht2 := hpe n l₀ l b ⟨hVC _ hb,(hV' hb).2.1⟩
      rw [pairUnit_eq_self _ hX,pairUnit_eq_self _ hU] at ht2
      -- Reexpress the evaluation before using its exact source identities.
      change _ = (∑ j,z j*pairLogEval l₀ l (E.shiftedLogPoly (a j) (i+1) n b.1 b.2))-
        (pairLogEval l₀ l (E.shiftedTransportPoly ψ i n b.1 b.2)+pairLogEval l₀ l (p n b)) at hh
      rw [ht1,ht2] at hh
      simp only [pairCharacteristicTerm]
      change (t:ℂ)^n*pairLogEval l₀ l (E.shiftedLogPoly φ (i+1) n b.1 b.2)=_
      rw [hh,mul_sub,mul_add,Finset.mul_sum]
      simp only [Complex.real_smul,Complex.ofReal_pow]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    have heq := (hU0 τ).unique (show HasSum _ _ from by rwa [funext hterm])
    have hlin := pairTransport_linear_combination D d slow.index i
      (fun j=>∫ y,inner ℂ (ψ y) (w i j y)) (F i) b t τ
      (fun j=>((hF i j).analyticAt_radial hb ht τ).differentiableAt)
    have hval : e • U (b,t) τ=e • (P (b,t) τ-(pairTransport D d slow.index i Q (b,t) τ+S (b,t) τ)) := by
      rw [smul_sub,smul_add,show Q=fun p τ=>∑ j,(∫ y,inner ℂ (ψ y) (w i j y))*F i j p τ from rfl,hlin]
      simp only [P,U,pairProjection,e,Finset.smul_sum,Complex.real_smul,Finset.mul_sum] at heq ⊢
      convert heq using 1 <;> try rfl
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    exact (smul_right_injective ℂ (Real.exp_ne_zero _)) hval
  obtain ⟨R,hR,hzero⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hnear
  have hUad := pairProjection_admissible w F hF (i+1) φ
  have hPad : IsPairAdmissiblePolynomial V (d/D) P 0 :=
    .sum fun j=>(pairProjection_admissible w F hF (i+1) (a j)).const_mul (z j)
  have hQad : IsPairAdmissiblePolynomial V (d/D) (pairTransport D d slow.index i Q) 0 :=
    ((pairProjection_admissible w F hF i ψ).reducedTransport hD slow.rate_pos slow.index i hV hV').congr
      fun a ha t ht τ=>pairTransport_eq_reduced hD slow.rate_pos _ _ _ _ ht.2 _
  have hSad := (integral_inner_pairSource (mol:=mol) (i:=i) (w:=w) (F:=F) hC hD slow.rate_pos
    hV hV' hVC hs (fun k _ j=>hw k j) (fun k _ j=>hF k j) slow.index hψ).1
  have hAdm : IsPairAdmissiblePolynomial V (d/D) (fun p τ=>P p τ-(pairTransport D d slow.index i Q p τ+S p τ)) 0 := by
    simpa only [sub_eq_add_neg,neg_one_mul] using hPad.add ((hQad.add hSad).const_mul (-1:ℂ))
  let p₀ := min R (d/D)/2
  have hmin : 0 < min R (d/D) := lt_min hR (div_pos slow.rate_pos hD)
  have hp₀ : p₀∈Ioo 0 (d/D) := by dsimp [p₀];exact ⟨by linarith,by linarith [min_le_right R (d/D)]⟩
  have hpR : p₀<R := by dsimp [p₀];linarith [min_le_left R (d/D)]
  have hvan : (fun t=>U (b,t) τ)=ᶠ[𝓝 p₀] fun t=>P (b,t) τ-(pairTransport D d slow.index i Q (b,t) τ+S (b,t) τ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show p₀∈Ioo 0 R from ⟨hp₀.1,hpR⟩)] with t ht
    exact hzero ht τ
  exact (show AnalyticOnNhd ℝ (fun t=>U (b,t) τ) (Ioo 0 (d/D)) from
    fun t ht=>hUad.analyticAt_radial hb ht τ).eqOn_of_preconnected_of_eventuallyEq
    (fun _ ht=>hAdm.analyticAt_radial hb ht τ) isPreconnected_Ioo hp₀ hvan ht

end MolecularGround.PairConeInitial
