module
public import MolecularGround.Analysis.PairGlobalAlgebra
open MeasureTheory Filter Topology Set
@[expose] public noncomputable section
namespace MolecularGround.PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}
local notation "𝓐" => Config m×Config 1

lemma pairProjection_bounded {K : ℕ→ℕ} (w : ∀ k,Fin (K k)→R3→ℂ)
    {V : Set 𝓐} {T : ℝ} (F : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ)
    (hF : ∀ k j,IsPairBoundedAdmissiblePolynomial V T (F k j) 0) (i : ℕ) (φ : R3→ℂ) :
    IsPairBoundedAdmissiblePolynomial V T (pairProjection w F i φ) 0 :=
  .sum fun j=>(hF i j).const_mul _

lemma pairProjection_homogeneous {K : ℕ→ℕ} (w : ∀ k,Fin (K k)→R3→ℂ)
    (F : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ)
    (hF : ∀ k j (s t : ℝ),0<s → 0<t → ∀ a r τ,F k j ((s•a.1,t•a.2),r) τ=F k j (a,r) τ)
    (i : ℕ) (φ : R3→ℂ) :
    ∀ s t : ℝ,0<s → 0<t → ∀ a r τ,
      pairProjection w F i φ ((s•a.1,t•a.2),r) τ=pairProjection w F i φ (a,r) τ := by
  intro s t hs ht a r τ
  simp only [pairProjection,hF _ _ s t hs ht]

theorem SecondExpansion.coordinate_eq_projection (E : SecondExpansion B W slow)
    (hD : 0<D) {K : ℕ→ℕ} (w : ∀ k,Fin (K k)→R3→ℂ)
    (hw : ∀ k j,MemLp (w k j) 2 volume)
    {V : Set 𝓐} (hV' : V⊆pairNonparallel m)
    (F : ∀ k,Fin (K k)→𝓐×ℝ→ℝ→ℂ)
    (hF : ∀ k j,IsPairAdmissiblePolynomial V (slow.rate/D) (F k j) 0)
    (hFc : ∀ k j,HasPairExpansion V D slow.rate (F k j) (fun n a=>E.shiftedLogPoly (w k j) k n a.1 a.2))
    (hco : ∀ k n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleCoeff k n l₀ l X U ∘ oneConfig)=ᵐ[volume]
        fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w k j) k n X U) • w k j y)
    (i : ℕ) (j : Fin (K i)) (a : 𝓐) (ha : a∈V) (t : ℝ) (ht : t∈Ioo 0 (slow.rate/D)) (τ : ℝ) :
    F i j (a,t) τ=pairProjection w F i (w i j) (a,t) τ := by
  have hproj := E.projected_coordinate_sum i (w i) (hw i) (w i j) (hw i j) (F i) (hFc i) ha
    (fun n l₀ l=>hco i n l₀ l a.1 a.2 (hV' ha).2.1)
  have hf := (hFc i j).eventually_hasSum ha
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ τ,F i j (a,t) τ=pairProjection w F i (w i j) (a,t) τ := by
    filter_upwards [hproj,hf] with t hP hF τ
    exact (smul_right_injective ℂ (Real.exp_ne_zero _)) ((hF τ).unique (by simpa only [pairCharacteristicTerm,Complex.real_smul,Complex.ofReal_pow,pairProjection] using hP τ))
  obtain ⟨R,hR,hzero⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hnear
  let p₀ := min R (slow.rate/D)/2
  have hmin : 0 < min R (slow.rate/D) := lt_min hR (div_pos slow.rate_pos hD)
  have hp₀ : p₀∈Ioo 0 (slow.rate/D) := by dsimp [p₀];exact ⟨by linarith,by linarith [min_le_right R (slow.rate/D)]⟩
  have hpR : p₀ < R := by dsimp [p₀];linarith [min_le_left R (slow.rate/D)]
  have hvan : (fun t=>F i j (a,t) τ)=ᶠ[𝓝 p₀] fun t=>pairProjection w F i (w i j) (a,t) τ := by
    filter_upwards [isOpen_Ioo.mem_nhds (show p₀∈Ioo 0 R from ⟨hp₀.1,hpR⟩)] with t ht
    exact hzero ht τ
  exact (show AnalyticOnNhd ℝ (fun t=>F i j (a,t) τ) (Ioo 0 (slow.rate/D)) from
    fun t ht=>(hF i j).analyticAt_radial ha ht τ).eqOn_of_preconnected_of_eventuallyEq
      (fun _ ht=>(pairProjection_admissible w F hF i (w i j)).analyticAt_radial ha ht τ)
      isPreconnected_Ioo hp₀ hvan ht

end MolecularGround.PairConeInitial
