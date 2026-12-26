module

public import MolecularGround.Analysis.ConeFamily
public import MolecularGround.Analysis.SmoothComponents
public import MolecularGround.Analysis.SystemBounds
public import MolecularGround.Analysis.SystemWeight

/-!
# The expansion of the averages of a system

The averages of the functions `uᵢ` of a system on a cone have the order given by the grade of `i`
and expansions down to every exponent (`IsConeSystem.expansion`). The proof is the recursion of
`Analysis/Recursion.lean`, by induction on the grade.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {𝒞 : Set (Config m)} {e : Division n m q} {γ : Config m → ℝ} {D L : ℝ}

/-! ## Sums of averages -/

namespace Division

lemma IsAveraged.zero : e.IsAveraged 𝒞 (fun _ => 0) ∧
    ∀ b : OpenTest 𝒞, e.avg (fun _ => 0) b = 0 := by
  have h0 : ∀ b : OpenTest 𝒞, e.average b (fun _ => 0) =ᵐ[volume] (0 : Decaying q).toFun :=
    fun b => by
      filter_upwards [Decaying.zero_ae (q := q)] with y hy
      rw [hy]
      simp [average]
  exact ⟨⟨fun b => by simp, fun b => (avg_eq (h0 b)).1⟩, fun b => (avg_eq (h0 b)).2⟩

lemma IsAveraged.sum {κ : Type*} {s : Finset κ} {v : κ → Config n → ℂ}
    (h : ∀ j ∈ s, e.IsAveraged 𝒞 (v j)) : e.IsAveraged 𝒞 (fun x => ∑ j ∈ s, v j x) ∧
      ∀ b : OpenTest 𝒞, e.avg (fun x => ∑ j ∈ s, v j x) b = ∑ j ∈ s, e.avg (v j) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsAveraged.zero
  | insert j s hj ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨h3, h4⟩ := (h j (Finset.mem_insert_self _ _)).add h1
    simp only [Finset.sum_insert hj]
    exact ⟨h3, fun b => by rw [h4, h2]⟩

end Division

/-! ## The space of the localized solutions -/

/-- The common weight in terms of `N`. If no electron stays, every weight is constant. -/
lemma CommonWeight.exists_hasSolutionWeight (hC : CommonWeight) (mol : Molecule) (hq : q ≤ 2)
    (hL : 0 < q → L < 0) : ∃ b > 0, HasSolutionWeight mol q L b := by
  rcases q.eq_zero_or_pos with rfl | hq0
  · refine ⟨1, one_pos, fun w hw => ?_⟩
    obtain ⟨g, hg⟩ := hw.memH1
    refine (hg.memLp.const_smul (Real.exp (1 * quarticNorm (0 : Config 0)))).ae_eq
      (ae_of_all _ fun y => ?_)
    rw [Subsingleton.elim y 0, Pi.smul_apply]
  obtain ⟨b, hb, h⟩ := hC mol q L hq (hL hq0)
  refine ⟨b, hb, fun w hw => ?_⟩
  obtain ⟨g, hg⟩ := hw.memH1
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((continuous_expWeight b).aestronglyMeasurable.smul hg.memLp.aestronglyMeasurable)
    (g := fun y => Real.exp (b * ‖y‖) • w y) (c := Real.exp b) (ae_of_all _ fun y => ?_) 2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h w hw))
  simp only [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← mul_assoc, ← Real.exp_add]
  gcongr
  nlinarith [quarticNorm_le y]

/-! ## The recursion for a system -/

namespace IsConeSystem

variable {mol : Molecule} {ι : Type} {grade : ι → ℕ} {lower : ι → Finset ι}
  {S : ι → ι → ℕ → Config m → Config q → ℂ} {u : ι → Config n → ℂ}

/-- The averages satisfy the hypotheses of the recursion. -/
lemma isAverageFamily (hWI : WeightedIdentity) (hS : StayingEstimate)
    (h : IsConeSystem mol e D L 𝒞 grade lower S u) (hγ : IsConeExponent 𝒞 γ)
    {T : KernelScale (decayScale q)}
    (hT : ∀ j, ∃ b : Lp ℂ 2 (volume : Measure (Config q)), T.comp j = innerWith b) (i : ι) :
    IsAverageFamily T (OpenTest.divergence hγ.cone) (OpenTest.mulNorm hγ.cone)
      (e.family hγ D (u i)) := by
  have hu := h.isConeFunction hWI hS i
  obtain ⟨g, hg⟩ := hu.memH1
  have hu' := hu.isAveraged hγ mol
  refine ⟨OpenTest.isTestOp_divergence _, OpenTest.isTestOp_mulNorm _, fun K hK𝒞 hK =>
    hu.exists_order hγ mol hK hK𝒞, fun j a l _ => ?_,
    fun j A Φ hA => ?_⟩
  · obtain ⟨b, hb⟩ := hT j
    rw [hb]
    exact Division.hasDerivAt_family hγ hg.memLp hu' b a l
  · obtain ⟨b, hb⟩ := hT j
    simp only [hb] at hA
    exact Division.exists_smooth_component hγ hg.memLp hu' hu.bound
      (fun P hP hP𝒞 hP1 => h.exists_hasBounds_of_isCompact hWI i hP hP𝒞 hP1) b Φ hA

/-- The averages of the sources. -/
lemma avg_source (hWI : WeightedIdentity) (hS : StayingEstimate)
    (h : IsConeSystem mol e D L 𝒞 grade lower S u) (hγ : IsConeExponent 𝒞 γ) (i : ι) :
    let f := fun x => ∑ i' ∈ lower i, ∑ k ∈ Finset.range (grade i - grade i'),
      S i i' k (e.leaving x) (e.staying x) * u i' x
    e.IsAveraged 𝒞 f ∧ ∀ l a, e.family hγ D f l a =
      ∑ i' ∈ lower i, ∑ k ∈ Finset.range (grade i - grade i'),
        e.family hγ D (fun x => S i i' k (e.leaving x) (e.staying x) * u i' x) l a := by
  intro f
  have h2 : ∀ i' ∈ lower i, ∀ k ∈ Finset.range (grade i - grade i'),
      e.IsAveraged 𝒞 fun x => S i i' k (e.leaving x) (e.staying x) * u i' x := by
    intro i' hi' k hk
    obtain ⟨_, _, _, _, _, _, h3, _⟩ := Division.family_split (D := D) hγ
      ((h.isConeFunction hWI hS i').isAveraged hγ mol)
      (.of_isSourceFactor (h.factor i i' hi' k (Finset.mem_range.1 hk)))
    exact h3
  have h3 : ∀ i' ∈ lower i, _ := fun i' hi' => Division.IsAveraged.sum (h2 i' hi')
  obtain ⟨h4, h5⟩ := Division.IsAveraged.sum fun i' hi' => (h3 i' hi').1
  exact ⟨h4, fun l a => (h5 _).trans (Finset.sum_congr rfl fun i' hi' => (h3 i' hi').2 _)⟩

/-- The order and the expansions of the sources come from the functions of lower grade. -/
lemma source (hWI : WeightedIdentity) (hS : StayingEstimate)
    (h : IsConeSystem mol e D L 𝒞 grade lower S u) (hγ : IsConeExponent 𝒞 γ) (i : ι)
    (hi : ∀ i' ∈ lower i, HasOrder (decayScale q) 𝒞 (e.family hγ D (u i')) (grade i') ∧
      ∀ τ, HasExpansionTo (decayScale q) (e.family hγ D (u i')) τ) :
    let f := fun x => ∑ i' ∈ lower i, ∑ k ∈ Finset.range (grade i - grade i'),
      S i i' k (e.leaving x) (e.staying x) * u i' x
    HasOrder (decayScale q) 𝒞 (e.family hγ D f) (grade i - 1) ∧
      ∀ τ, HasExpansionTo (decayScale q) (e.family hγ D f) τ := by
  intro f
  have h0 : ∀ i', e.IsAveraged 𝒞 (u i') := fun i' =>
    (h.isConeFunction hWI hS i').isAveraged hγ mol
  have h1 : ∀ i' ∈ lower i, ∀ k ∈ Finset.range (grade i - grade i'),
      IsSplit 𝒞 k (S i i' k) := fun i' hi' k hk =>
    .of_isSourceFactor (h.factor i i' hi' k (Finset.mem_range.1 hk))
  have h6 := (h.avg_source hWI hS hγ i).2
  refine ⟨(HasOrder.sum fun i' hi' => HasOrder.sum fun k hk => ?_).congr fun l _ a => h6 l a,
    fun τ => (HasExpansionTo.sum fun i' hi' => HasExpansionTo.sum fun k hk => ?_).congr
      fun l _ a => h6 l a⟩
  · refine (Division.family_split_order subset_rfl (h0 i') (h1 i' hi' k hk) (hi i' hi').1).mono ?_
    have h7 := h.grade_lt i i' hi'
    have h8 := Finset.mem_range.1 hk
    have h9 : grade i' + k + 1 ≤ grade i := by omega
    have h10 : ((grade i' + k + 1 : ℕ) : ℝ) ≤ grade i := by exact_mod_cast h9
    push_cast at h10
    linarith
  · have h7 := Division.family_split_expansion (h0 i') (κ := (k : ℤ)) (τ := τ - k)
      (by exact_mod_cast h1 i' hi' k hk) ((hi i' hi').2 (τ - k))
    simpa only [sub_add_cancel] using h7

/-- **The expansion of the averages.** -/
theorem expansion (hWI : WeightedIdentity) (hS : StayingEstimate)
    (h : IsConeSystem mol e D L 𝒞 grade lower S u) {T : KernelScale (decayScale q)}
    (hTg : T.graph = shiftedGraph mol q L)
    (hT : ∀ j, ∃ b : Lp ℂ 2 (volume : Measure (Config q)), T.comp j = innerWith b) (i : ι) :
    let hγ := isConeExponent_tagExponent mol q D h.cone h.leaving_pos
    HasOrder (decayScale q) 𝒞 (e.family hγ D (u i)) (grade i) ∧
      ∀ τ, HasExpansionTo (decayScale q) (e.family hγ D (u i)) τ := by
  intro hγ
  induction hN : grade i using Nat.strong_induction_on generalizing i with
  | _ N ih =>
    subst hN
    obtain ⟨h2, h3⟩ := h.source hWI hS hγ i fun i' hi' =>
      ih (grade i') (h.grade_lt i i' hi') i' rfl
    have hu := h.isConeFunction hWI hS i
    refine (h.isAverageFamily hWI hS hγ hT i).expansion h.rate_pos (fun l _ a => ?_)
      (fun K hK𝒞 hK σ hσ => hu.rest_order (mol := mol) hγ h.cone h.leaving_pos h2
        hK𝒞 hK σ hσ)
      fun hσ τ hτ => hu.rest_expansion hγ h.cone h.leaving_pos h3 hσ τ hτ
    rw [hTg]
    exact hu.family_equation h.cone h.leaving_pos h.rate_pos.ne' (h.equation i)
      (h.avg_source hWI hS hγ i).1 l a

end IsConeSystem

end MolecularGround
