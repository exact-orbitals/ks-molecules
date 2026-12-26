module

public import MolecularGround.Analysis.NearlyIon
public import MolecularGround.Analysis.SystemRegular

/-!
# Relations between the functions of a system

If a sum `∑ⱼ Tⱼ u_{i(j)}` with homogeneous factors `Tⱼ` is zero on the cone, then the sum of the
expansions is zero, order by order (`IsConeSystem.relation`). So the expansions depend only on the
functions.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {𝒞 : Set (Config m)} {e : Division n m q} {D L : ℝ} {mol : Molecule}
  {ι : Type} {grade : ι → ℕ} {lower : ι → Finset ι} {S : ι → ι → ℕ → Config m → Config q → ℂ}
  {u : ι → Config n → ℂ}

/-- The averages of a function that is zero on the cone. -/
lemma Division.family_eq_zero {γ : Config m → ℝ} (hγ : IsConeExponent 𝒞 γ) {v : Config n → ℂ}
    (hv : ∀ᵐ x, e.leaving x ∈ 𝒞 → v x = 0) (l : ℝ) (a : OpenTest 𝒞) : e.family hγ D v l a = 0 := by
  refine (avg_eq ?_).2
  filter_upwards [e.ae_join hv, Decaying.zero_ae (q := q)] with y h1 h2
  rw [h2, Division.average]
  refine integral_eq_zero_of_ae (h1.mono fun X hX => ?_)
  rw [e.leaving_join] at hX
  by_cases h3 : X ∈ 𝒞
  · simp only [hX h3, smul_zero, Pi.zero_apply]
  · simp only [(hγ.scaled D l a).eq_zero X fun h => h3 ((hγ.scaled D l a).2.2 h), zero_smul,
      Pi.zero_apply]

namespace IsConeSystem

variable (hWI : WeightedIdentity) (hS : StayingEstimate)
  (h : IsConeSystem mol e D L 𝒞 grade lower S u) (hγ : IsConeExponent 𝒞 (tagExponent mol q D))
  {Φ : ι → ℤ → ℝ → OpenTest 𝒞 → Decaying q} (hΦ : HasSystemSeries e hγ D grade u Φ)

include hWI hS h hΦ

/-- **Relations.** A linear relation with homogeneous factors between the functions of a system is a
relation between the terms of their expansions, for every power of `|X|`. -/
theorem relation (C : ∀ i t, SeriesCoefficient (Φ i t)) {κ : Type*} (s : Finset κ) (i : κ → ι)
    (k : κ → ℕ) (T : κ → Config m → Config q → ℂ) (hT : ∀ j ∈ s, IsSourceFactor 𝒞 (k j) (T j))
    (h0 : ∀ᵐ x, e.leaving x ∈ 𝒞 → ∑ j ∈ s, T j (e.leaving x) (e.staying x) * u (i j) x = 0) (t : ℤ)
    (l : ℝ) {X : Config m} (hX : X ∈ 𝒞) :
    ∀ᵐ y, ∑ j ∈ s, T j X y * (C (i j) (t - k j)).term (tagExponent mol q D) l y X = 0 := by
  have hav : ∀ i, e.IsAveraged 𝒞 (u i) := fun i =>
    (h.isConeFunction hWI hS i).isAveraged hγ mol
  have hsp : ∀ j ∈ s, IsSplit 𝒞 ((k j : ℤ) : ℝ) (T j) := fun j hj => by
    exact_mod_cast IsSplit.of_isSourceFactor (hT j hj)
  have h1 : ∀ l a, ∑ j ∈ s, e.family hγ D
      (fun x => T j (e.leaving x) (e.staying x) * u (i j) x) l a = 0 := fun l a => by
    have h2 : ∀ j ∈ s, e.IsAveraged 𝒞 fun x => T j (e.leaving x) (e.staying x) * u (i j) x := by
      intro j hj
      obtain ⟨_, _, _, _, _, _, h3, _⟩ := Division.family_split (D := D) hγ (hav (i j)) (hsp j hj)
      exact h3
    exact ((Division.IsAveraged.sum h2).2 _).symm.trans (Division.family_eq_zero hγ h0 l a)
  have hc : ∀ j ∈ s, Continuous (T j X) := fun j hj => by
    obtain ⟨ν, _, f, g, -, hg, h2⟩ := hsp j hj
    rw [show T j X = fun y => ∑ i, f i X • g i y from funext (h2 X hX)]
    exact continuous_finsetSum _ fun i _ => by
      have h3 := (hg i).1
      fun_prop
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun η hη hη' => ?_
  · refine locallyIntegrable_finsetSum _ fun j hj => locallyIntegrable_iff.2 fun K hK => ?_
    refine IntegrableOn.continuousOn_mul (hc j hj).continuousOn ?_ hK
    simp only [SeriesCoefficient.term, SeriesCoefficient.pair_apply]
    exact integrable_finsetSum _ fun a _ => ((((C (i j) (t - k j)).vec a).memLp.locallyIntegrable
      (by norm_num)).integrableOn_isCompact hK).const_mul _
  · have hη₀ : IsTest η := ⟨hη, hη'⟩
    have h2 := fun j (hj : j ∈ s) => (hΦ.series (i j)).hasDensities_split hη₀.memLp hγ (hav (i j))
      (C (i j)) (hsp j hj)
    have h3 := (HasDensities.sum hγ.cone.isOpen fun j hj => (h2 j hj).2).eq_zero_of_order
      hγ.cone.isOpen (τ := t - 1) ((HasOrder.zero _).congr fun l _ a => ?_) (sub_one_lt t) l X hX
    swap
    · rw [← map_sum, h1, map_zero]
    have h4 := IntegralIs.sum (s := s) fun j hj => (C (i j) (t - k j)).integralIs_mul_term
      (φ := η) ((h2 j hj).1 (t - k j) X hX) (tagExponent mol q D) l
    refine (h4.congr (d := 0) (fun y => ?_) ?_).2
    · rw [Finset.smul_sum]
    · simp only [componentMul, ← Finset.smul_sum, h3, smul_zero]

/-- The coefficients respect all relations between the functions. -/
theorem respectsRelations (C : ∀ i t, SeriesCoefficient (Φ i t)) :
    RespectsRelations e (tagExponent mol q D) 𝒞 grade u fun i s => (C i (grade i - s)).toLog := by
  intro N i k T hT h0 g J l X hX
  filter_upwards [h.relation hWI hS hγ hΦ C Finset.univ i k T (fun j _ => hT j) h0 (g - J) l hX]
    with y hy
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hy
  split_ifs with h1
  · exact congrArg (T j X y * ·) (hΦ.seriesTerm_eq C (i := i j) (s := grade (i j) + J + k j - g)
      (t := g - J - k j) (by omega) l y hX)
  · rw [(C _ _).term_eq_zero ((C _ _).size_eq_zero (hΦ.eq_zero (by omega))), mul_zero]

end IsConeSystem

end MolecularGround
