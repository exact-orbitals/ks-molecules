module

public import MolecularGround.Analysis.LeadingRelations

/-!
# Relations that hold for all words

Let all words have no moments of an order below `N`. A linear relation between the leading
coefficients of the order `N` that holds for all words holds for all words again after one more
factor `ξ` in every monomial (`WordsVanishBelow.closed`), and the leading coefficient of the source
is zero for every word (`WordsVanishBelow.balance`). So the order `N` can be raised as long as these
relations have no common solution.
-/

open MeasureTheory Filter Topology Set Asymptotics

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r : ℝ} {V : R3 → ℝ} {v w : ℕ → ℕ → ℕ → ℂ} {N : ℕ → ℕ} {mol : Molecule}
  {A G S : R3 → ℂ} {cb : ℕ → ℝ}

/-- No word has moments of an order below `N`. -/
def WordsVanishBelow (mol : Molecule) (𝓕 : Frame) (r : ℝ) (N : ℕ → ℕ) (A : R3 → ℂ) : Prop :=
  ∀ G, IsWord mol 𝓕.ζ A G → VanishesBelow 𝓕 r N G

namespace WordsVanishBelow

variable (hC : Continuum) (hO : OneElectronLevels) (hR : ReducedInverse)
  (hmol : 0 < mol.numNuclei)
  (hE : HasNucleusExpansion mol 𝓕 r V v S w cb) (hA : ∃ b < 0, IsInLevel mol b A)
  (h : WordsVanishBelow mol 𝓕 r N A) (hN : IsWeight N) (hG : IsWord mol 𝓕.ζ A G)
include hE hA h hG

lemma isLevelZero : ∃ b < 0, IsLevelZero mol 𝓕 r mol.originCharge V N b G := by
  obtain ⟨b, hb, h1⟩ := hG.isInLevel hA
  exact ⟨b, hb, h1, by simpa using (isWeakSolution_level h1).solvesNear hE.potential, h G hG⟩

include hN in
lemma tendsto_limitSum {s : Finset (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ → ℂ}
    (hs : ∀ x ∈ s, 2 * x.2.1 + x.2.2 = N x.2.2) : Tendsto (limitSum 𝓕 r s a G) atTop
      (𝓝 (∑ x ∈ s, a x * leadingMoment 𝓕 r N G x.1 x.2.1 x.2.2 0)) := by
  obtain ⟨b, -, h1⟩ := h.isLevelZero hE hA hG
  refine tendsto_finsetSum _ fun x hx => Tendsto.const_mul _ ?_
  refine (h1.tendsto_leadingMoment hE.expansion hN x.1 x.2.1 x.2.2 0).congr fun κ => ?_
  have h2 := hs x hx
  rw [show 2 * ((x.1 : ℝ) + x.2.1 + x.2.2 + 1) = (momentExponent N x.1 x.2.2 0 : ℕ) by
    rw [momentExponent, ← h2]; push_cast; ring, Real.rpow_natCast, Complex.real_smul,
    Complex.ofReal_pow]

include hC hO hR hmol hN

theorem exists_derivativeFamily : ∃ b D c₁ W, IsDerivativeFamily mol 𝓕 r V N b G D c₁ W ∧
    ∀ (s : Finset (ℕ × ℕ × ℕ)) (a : ℕ × ℕ × ℕ → ℂ), (∀ x ∈ s, 2 * x.2.1 + x.2.2 = N x.2.2) →
      (∀ G, IsWord mol 𝓕.ζ A G → Tendsto (limitSum 𝓕 r s a G) atTop (𝓝 0)) →
        ∀ c ≥ c₁, Tendsto (limitSum 𝓕 r s a (W c)) atTop (𝓝 0) := by
  obtain ⟨b, hb, h1⟩ := h.isLevelZero hE hA hG
  obtain ⟨g, hg⟩ := h1.level.exists_gradient
  obtain ⟨c₁, hc₁, h2⟩ := exists_word_resolvent hC hO hR hmol hA hE.potential hE.expansion
  obtain ⟨W, hW, h3⟩ := h2 G g hG hg
  obtain ⟨h4, h5⟩ := h3 N hN h
  have hy := memLp_coord_mul hO hb h1.level
  refine ⟨b, nullDerivative 𝓕 g, c₁, W, ⟨h1, memLp_ξ_mul hy, memLp_nullDerivative hg, ?_, ?_, hc₁,
    fun c hc => ⟨?_, (hW c hc).2.1, (hW c hc).2.2, h4 c hc⟩⟩, h5⟩
  · convert (h1.level.isWeakSolution_ξ_mul (𝓕 := 𝓕) hg hy b).solvesNear hE.potential using 2
    ring
  · exact (h1.level.isWeakSolution_nullDerivative hg).solvesNear hE.potential
  · simpa using (hW c hc).1.solvesNear hE.potential

/-- **One more factor `ξ`** in a relation that holds for all words. -/
theorem closed {s : Finset (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ → ℂ}
    (hs : ∀ x ∈ s, 2 * x.2.1 + x.2.2 = N x.2.2) (ha : ∀ G, IsWord mol 𝓕.ζ A G →
      ∑ x ∈ s, a x * leadingMoment 𝓕 r N G x.1 x.2.1 x.2.2 0 = 0) :
    ∑ x ∈ s, a x * (leadingMoment 𝓕 r N G (x.1 + 1) x.2.1 x.2.2 0 /
      (2 * (x.1 + x.2.1 + x.2.2 + 1))) = 0 := by
  obtain ⟨b, D, c₁, W, h1, h2⟩ := h.exists_derivativeFamily hC hO hR hmol hE hA hN hG
  exact h1.leadingMoment_closed hE hN hs (h2 s a hs fun G hG => by
    rw [← ha G hG]; exact h.tendsto_limitSum hE hA hN hG hs)

/-- **The leading coefficient of the source is zero.** -/
theorem balance (m : ℕ) {k : ℕ} (hk : k < 2) (hkN : k < N k) {K : ℕ}
    (hK : momentExponent N m k 1 ≤ K) : ∑ b ∈ Finset.range K, ∑ d ∈ Finset.range K,
      (if N (k + d) + d = N k then w 0 b d * leadingMoment 𝓕 r N G m b (k + d) 1 else 0) = 0 := by
  obtain ⟨b, D, c₁, W, h1, -⟩ := h.exists_derivativeFamily hC hO hR hmol hE hA hN hG
  exact h1.leadingMoment_balance hE hN m hk hkN hK

end WordsVanishBelow

end MolecularGround
