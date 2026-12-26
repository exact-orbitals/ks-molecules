module

public import MolecularGround.Analysis.FasterDecay
public import MolecularGround.Analysis.SystemRelations
public import MolecularGround.Analysis.ZeroExpansion
public import MolecularGround.Proofs.ExponentialGain

/-!
# The expansion on a cone

The solutions of a system on a cone have an expansion (`coneExpansion`). The coefficients come from
the recursion for the averages of the solutions. If the expansions vanish up to some grade in the
directions of an open cone, then the solutions up to this grade decay faster there: the averages are
smaller than every power of `|X|`, so the solutions are, and the flat estimate gives an exponential
gain (`IsConeSystem.hasFasterDecay_of_isZeroOn`).
-/

open MeasureTheory Filter Topology

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {mol : Molecule} {e : Division n m q} {D L : ℝ} {𝒞 𝒰 : Set (Config m)}

/-- The localized solutions have a finite family of real functions that spans them. -/
lemma KernelEstimate.exists_isSolutionBasis (hK : KernelEstimate) (hC : CommonWeight) (hq : q ≤ 2)
    (hL : 0 < q → L < 0) :
    ∃ (N : ℕ) (φ : Fin N ⊕ Fin N → Config q → ℝ), IsSolutionBasis mol L φ := by
  obtain ⟨b₀, hb₀, h1⟩ := hC.exists_hasSolutionWeight mol hq hL
  obtain ⟨⟨N, w, hw, hspan⟩, -⟩ := hK mol q L b₀ hb₀ h1
  exact ⟨N, MolecularGround.exists_isSolutionBasis hw hspan⟩

namespace IsConeSystem

variable {ι : Type} {grade : ι → ℕ} {lower : ι → Finset ι}
  {S : ι → ι → ℕ → Config m → Config q → ℂ} {u : ι → Config n → ℂ}

/-- **A zero expansion gives faster decay.** -/
theorem hasFasterDecay_of_isZeroOn (hWI : WeightedIdentity) (hLC : LocalCompactness)
    (hS : StayingEstimate) (hV : SlowVariation) (hC : CommonWeight) (hK : KernelEstimate)
    (h : IsConeSystem mol e D L 𝒞 grade lower S u) (hγ : IsConeExponent 𝒞 (tagExponent mol q D))
    {Φ : ι → ℤ → ℝ → OpenTest 𝒞 → Decaying q} (hΦ : HasSystemSeries e hγ D grade u Φ)
    (C : ∀ i t, SeriesCoefficient (Φ i t)) (h𝒰 : IsDirectionCone 𝒰) (h𝒰𝒞 : 𝒰 ⊆ 𝒞) {N : ℕ}
    (h0 : ∀ i, grade i ≤ N → ∀ s : ℕ, (C i (grade i - s)).toLog.IsZeroOn 𝒰) (i : ι)
    (hi : grade i ≤ N) : HasFasterDecay e D 𝒰 (u i) := by
  obtain ⟨M, φ, hφ⟩ := hK.exists_isSolutionBasis (mol := mol) hC h.staying_le h.energy_neg
  have hL : L = L - 1 / 2 * D ^ 2 + 1 / 2 * D ^ 2 := by ring
  rw [hL] at hφ
  induction hg : grade i using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hg
    have hu := h.isConeFunction hWI hS i
    have hf : HasFasterDecay e D 𝒰 fun x => ∑ i' ∈ lower i,
        ∑ k ∈ Finset.range (grade i - grade i'),
          S i i' k (e.leaving x) (e.staying x) * u i' x :=
      HasFasterDecay.sum fun i' hi' => HasFasterDecay.sum fun k hk =>
        HasFasterDecay.sourceFactor hγ.cone h𝒰𝒞 (h.factor i i' hi' k (Finset.mem_range.1 hk))
          (ih (grade i') (h.grade_lt i i' hi') i' ((h.grade_lt i i' hi').le.trans hi) rfl)
    exact exists_fasterDecay hS hV hLC h.leaving_pos h.rate_pos h𝒰 hφ (h.equation i)
      (fun K hK𝒰 hK B => Division.exists_polynomialBound_of_averages hWI h.cone h𝒰 h𝒰𝒞 hγ
        h.rate_pos h.leaving_pos (h.equation i) hu
        (hu.isAveraged hγ mol)
        (fun P hP𝒞 hP hP1 => h.exists_hasBounds_of_isCompact hWI i hP hP𝒞 hP1)
        (hasOrder_of_isZeroOn hΦ C h𝒰𝒞 (h0 i hi)) hf hK𝒰 hK B)
      (fun K hK𝒰 hK => hu.bound K (hK𝒰.trans h𝒰𝒞) hK)
      (fun K hK𝒰 hK => h.weight i K (hK𝒰.trans h𝒰𝒞) hK) hf

end IsConeSystem

/-- **The expansion on a cone.** -/
theorem coneExpansion (hWI : WeightedIdentity) (hLC : LocalCompactness) (hS : StayingEstimate)
    (hV : SlowVariation) (hC : CommonWeight) (hK : KernelEstimate) : ConeExpansion := by
  intro mol n m q e D L 𝒞 ι grade lower S u h
  obtain ⟨Φ, hΦ⟩ := h.exists_series hWI hS hC hK
  set hγ := isConeExponent_tagExponent mol q D h.cone h.leaving_pos
  have C : ∀ i t, SeriesCoefficient (Φ i t) := fun i t =>
    (nonempty_seriesCoefficient h.cone.isOpen ((hΦ.series i).mem t)).some
  refine ⟨fun i s => (C i (grade i - s)).toLog, fun i s => h.isRegular_toLog hWI hS hγ hΦ i _,
    h.solvesFormally hWI hS hγ hΦ C, fun i j p hu s t => h.vanishesWhen_vec hWI hS hγ hΦ hu _ t,
    fun i π ε hu s t => h.vec_permute hWI hS hγ hΦ hu _ t,
    fun i hi => h.leading_toLog hWI hS hγ hΦ C i hi, fun 𝒰 h𝒰𝒞 h𝒰 N => ⟨fun h0 i hi =>
      h.hasFasterDecay_of_isZeroOn hWI hLC hS hV hC hK hγ hΦ C h𝒰 h𝒰𝒞 h0 i hi, fun h0 i hi s =>
      h.isZeroOn_of_hasFasterDecay hγ hΦ (h𝒰.isOpenCone h.leaving_pos) h𝒰𝒞 (h0 i hi) _⟩,
    h.respectsRelations hWI hS hγ hΦ C⟩

end MolecularGround
