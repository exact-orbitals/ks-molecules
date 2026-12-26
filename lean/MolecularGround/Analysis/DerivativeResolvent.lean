module

public import MolecularGround.Analysis.DerivativeMoments

/-!
# The resolvent of a derivative

Let `G` be an eigenfunction at the level `b` and `D = ζ · ∇G`. The equation `(h + c) W = D` has the
solution `W = (b + c) (h + c)⁻¹ (ξ G) - ξ G` (`exists_derivative_resolvent`). It has an exponential
weight, although `D` is only known to be in `L²`.

So an order of vanishing at the nucleus that all words have is an order of vanishing of these `W`
(`exists_word_resolvent`). The same holds for linear relations between the homogeneous parts of the
first order that is not zero.
-/

open MeasureTheory Filter Topology Set Asymptotics
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {b : ℝ} {𝓕 : Frame} {G D : R3 → ℂ} {g : Fin 3 → R3 → ℂ}

lemma IsWeakSolution.add_mul {L : ℂ} {u u' f f' : R3 → ℂ} (h : IsWeakSolution mol L u f)
    (h' : IsWeakSolution mol L u' f') (hu : MemLp u 2 volume) (hu' : MemLp u' 2 volume)
    (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume) (c : ℂ) :
    IsWeakSolution mol L (fun y => u y + c * u' y) fun y => f y + c * f' y := fun η hη => by
  have key : ∀ {w : R3 → ℝ} {f g : R3 → ℂ}, MemLp w 2 volume → MemLp f 2 volume →
      MemLp g 2 volume → ∫ y, w y • (f y + c * g y) = (∫ y, w y • f y) + c * ∫ y, w y • g y :=
    fun {w f g} hw hf hg => by
      rw [← integral_const_mul, ← integral_add (L2Limit.integrable_smul hw hf)
        ((L2Limit.integrable_smul hw hg).const_mul c)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [Complex.real_smul]
      ring
  have h1 := key (f := fun y => f y + L • u y) (g := fun y => f' y + L • u' y) hη.memLp
    (hf.add (hu.const_smul L)) (hf'.add (hu'.const_smul L))
  rw [key (by simpa using hη.oneElectron_memLp mol 0) hu hu', h η hη, h' η hη, ← h1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul]
  ring_nf

/-- The derivative along the null vector `ζ`. -/
def nullDerivative (𝓕 : Frame) (g : Fin 3 → R3 → ℂ) (y : R3) : ℂ := ∑ a, 𝓕.ζ a * g a y

lemma memLp_nullDerivative (hg : HasH1Gradient G g) : MemLp (nullDerivative 𝓕 g) 2 volume :=
  memLp_finsetSum _ fun a _ => (hg.memLp_gradient a).const_mul _

/-- The equation for `ξ G` at the energy `b'`. -/
theorem IsInLevel.isWeakSolution_ξ_mul (hu : IsInLevel mol b G) (hg : HasH1Gradient G g)
    (hy : ∀ a : Fin 3, MemLp (fun y => (y a : ℂ) * G y) 2 volume) (b' : ℝ) :
    IsWeakSolution mol b' (fun y => 𝓕.ξ y * G y)
      fun y => ((b : ℂ) - b') * (𝓕.ξ y * G y) + (-1) * nullDerivative 𝓕 g y := by
  have h1 := fun a => hu.isWeakSolution_coord_mul hg b' a
  have h2 : ∀ a, MemLp (fun y => ((b : ℂ) - b') * (y a * G y) - g a y) 2 volume := fun a =>
    ((hy a).const_mul _).sub (hg.memLp_gradient a)
  have h3 := (((h1 0).add_mul (h1 0) (hy 0) (hy 0) (h2 0) (h2 0) (𝓕.ζ 0 - 1)).add_mul (h1 1)
    ((hy 0).add ((hy 0).const_mul _)) (hy 1) ((h2 0).add ((h2 0).const_mul _)) (h2 1)
    (𝓕.ζ 1)).add_mul (h1 2) (((hy 0).add ((hy 0).const_mul _)).add ((hy 1).const_mul _)) (hy 2)
    (((h2 0).add ((h2 0).const_mul _)).add ((h2 1).const_mul _)) (h2 2) (𝓕.ζ 2)
  refine h3.congr (ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · simp only [Frame.ξ, linearForm, Fin.sum_univ_three]; ring
  · simp only [Frame.ξ, linearForm, nullDerivative, Fin.sum_univ_three]; ring

lemma memLp_coord_mul (hO : OneElectronLevels) (hb : b < 0) (hu : IsInLevel mol b G) (a : Fin 3) :
    MemLp (fun y => (y a : ℂ) * G y) 2 volume := by
  simpa [mulPolynomial, evalAt] using memLp_of_mem_expDecaying (mulPolynomial (MvPolynomial.X a)
    ⟨G, fastDecaying_le hb (hu.mem_fastDecaying hO hb)⟩).2

lemma memLp_ξ_mul (hy : ∀ a : Fin 3, MemLp (fun y => (y a : ℂ) * G y) 2 volume) :
    MemLp (fun y => 𝓕.ξ y * G y) 2 volume := by
  refine (memLp_finsetSum Finset.univ fun a _ => (hy a).const_mul (𝓕.ζ a)).ae_eq
    (ae_of_all _ fun y => ?_)
  simp only [Frame.ξ, linearForm, Finset.sum_mul, mul_assoc]

/-- The solutions of `(h + c) W = ζ · ∇G`. -/
theorem exists_derivative_resolvent (hO : OneElectronLevels) (hR : ReducedInverse)
    (mol : Molecule) (𝓕 : Frame) : ∃ c₁ > 0, (∀ c ≥ c₁, ∀ b, (∃ u, IsBoundState mol b u) →
      0 < b + c) ∧ ∀ b < 0, ∀ G g, IsInLevel mol b G → HasH1Gradient G g → ∃ W : ℝ → R3 → ℂ,
        ∀ c ≥ c₁, IsWeakSolution mol (-c : ℝ) (W c) (nullDerivative 𝓕 g) ∧
          (∃ t > 0, HasWeight t (W c)) ∧ l2Norm (W c) ≤ 2 / c * l2Norm (nullDerivative 𝓕 g) := by
  obtain ⟨c₁, hc₁, h⟩ := exists_isShiftedInverse mol
  have hpos : ∀ c ≥ c₁, ∀ b, (∃ u, IsBoundState mol b u) → 0 < b + c := fun c hc b ⟨u, hu⟩ => by
    obtain ⟨B, hB⟩ := h c hc
    exact hu.shifted_pos hB
  refine ⟨c₁, hc₁, hpos, fun b hb G g hG hg => ?_⟩
  suffices h1 : ∀ c ≥ c₁, ∃ W : R3 → ℂ, IsWeakSolution mol (-c : ℝ) W (nullDerivative 𝓕 g) ∧
      (∃ t > 0, HasWeight t W) ∧ l2Norm W ≤ 2 / c * l2Norm (nullDerivative 𝓕 g) by
    choose! W hW using h1
    exact ⟨W, hW⟩
  intro c hc
  have hc0 : 0 < c := hc₁.trans_le hc
  obtain ⟨B, hB⟩ := h c hc
  obtain ⟨P, S, hP⟩ := exists_isReducedPair hO hR mol (neg_lt_zero.2 hc0)
  let f : expDecaying := mulPolynomial (linearFactor 𝓕.ζ)
    ⟨G, fastDecaying_le hb (hG.mem_fastDecaying hO hb)⟩
  have hf : ∀ y, 𝓕.ξ y * G y = f.1 y := fun y => by
    change _ = evalAt (linearFactor 𝓕.ζ) y * G y
    rw [evalAt_linearFactor]; rfl
  have hP0 : ∀ f, P f = 0 := fun f => by
    refine Subtype.ext ((hP.isInLevel f).resolve_right fun h2 => ?_)
    have := hpos c hc _ ⟨_, h2⟩
    linarith
  have h1 : IsWeakSolution mol (-c : ℝ) (S f).1 f.1 := by
    rw [hP.isWeakSolution_iff, hP0, hP0, sub_zero, zero_add]
  have h2 := hG.isWeakSolution_ξ_mul (𝓕 := 𝓕) hg (memLp_coord_mul hO hb hG) (-c)
  have hD := memLp_nullDerivative (𝓕 := 𝓕) hg
  have hfL := memLp_of_mem_expDecaying f.2
  have hSL := memLp_of_mem_expDecaying (S f).2
  let w : expDecaying := ((b : ℂ) + c) • S f - f
  have hwL := memLp_of_mem_expDecaying w.2
  have h3 : IsWeakSolution mol (-c : ℝ) w.1 (nullDerivative 𝓕 g) := by
    simp only [hf] at h2
    have h4 : MemLp (fun y => ((b : ℂ) - (-c : ℝ)) * f.1 y + (-1) * nullDerivative 𝓕 g y) 2
      volume := (hfL.const_mul _).add (hD.const_mul _)
    refine ((h1.add_mul h1 hSL hSL hfL hfL ((b : ℂ) + c - 1)).add_mul h2
      (hSL.add (hSL.const_mul _)) hfL (hfL.add (hfL.const_mul _)) h4 (-1)).congr
      (ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · change _ = ((b : ℂ) + c) * (S f).1 y - f.1 y
      ring
    · simp only [Complex.ofReal_neg]
      ring
  refine ⟨w.1, h3, w.2.2, ?_⟩
  have h5 := hB.eq_of_isWeakSolution hwL hD h3
  rw [Complex.ofReal_neg, neg_add_cancel, zero_smul, add_zero] at h5
  have h6 := (B.le_opNorm (hD.toLp _)).trans
    (mul_le_mul_of_nonneg_right hB.norm_le (norm_nonneg _))
  rwa [h5, Lp.norm_toLp, Lp.norm_toLp] at h6

/-! ### Words -/

variable {A : R3 → ℂ} {r Z : ℝ} {V : R3 → ℝ} {v : ℕ → ℕ → ℕ → ℂ} {N : ℕ → ℕ}

lemma IsWord.isInLevel (hA : ∃ b < 0, IsInLevel mol b A) (h : IsWord mol 𝓕.ζ A G) :
    ∃ b < 0, IsInLevel mol b G := by
  cases h with
  | base => exact hA
  | step b u _ g hb _ _ hv => exact ⟨b, hb, hv.1⟩

lemma IsInLevel.exists_gradient (h : IsInLevel mol b G) : ∃ g, HasH1Gradient G g := by
  obtain ⟨c, -, hc⟩ := exists_isShiftedInverse mol
  obtain ⟨B, hB⟩ := hc c le_rfl
  obtain ⟨g, hg⟩ := h.hasH2_of_inverse hB
  exact ⟨g, hg.hasH1Gradient⟩

/-- The moments of the derivative of a word. -/
theorem IsInLevel.hasDerivativeSize (hO : OneElectronLevels) (hb : b < 0) (hG : IsInLevel mol b G)
    (hg : HasH1Gradient G g)
    (hpot : ∀ y, ‖y‖ ≤ r → y ≠ 0 → mol.potential y = Z / ‖y‖ + V y)
    (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N) (h : VanishesBelow 𝓕 r N G) :
    HasDerivativeSize 𝓕 r N (nullDerivative 𝓕 g) := by
  have hy := memLp_coord_mul hO hb hG
  have h1 := (isWeakSolution_level hG).solvesNear hpot
  have h2 := (hG.isWeakSolution_ξ_mul (𝓕 := 𝓕) hg hy b).solvesNear hpot
  refine hasDerivativeSize_derivative (b := b) hV hN hG.memLp (memLp_ξ_mul hy)
    (memLp_nullDerivative hg) (by simpa using h1) ?_ h
  convert h2 using 2
  ring

/-- **What the words do not see, the resolvent of their derivatives does not see.** -/
theorem exists_word_resolvent (hC : Continuum) (hO : OneElectronLevels) (hR : ReducedInverse)
    (hmol : 0 < mol.numNuclei) (hA : ∃ b < 0, IsInLevel mol b A)
    (hpot : ∀ y, ‖y‖ ≤ r → y ≠ 0 → mol.potential y = Z / ‖y‖ + V y)
    (hV : HasMonomialExpansion 𝓕 r V v) : ∃ c₁ > 0, ∀ G g, IsWord mol 𝓕.ζ A G →
      HasH1Gradient G g → ∃ W : ℝ → R3 → ℂ, (∀ c ≥ c₁,
        IsWeakSolution mol (-c : ℝ) (W c) (nullDerivative 𝓕 g) ∧ MemLp (W c) 2 volume ∧
          l2Norm (W c) ≤ 2 / c * l2Norm (nullDerivative 𝓕 g)) ∧
        ∀ N, IsWeight N → (∀ G, IsWord mol 𝓕.ζ A G → VanishesBelow 𝓕 r N G) →
          (∀ c ≥ c₁, VanishesBelow 𝓕 r N (W c)) ∧
          ∀ (s : Finset (ℕ × ℕ × ℕ)) (a : ℕ × ℕ × ℕ → ℂ),
            (∀ x ∈ s, 2 * x.2.1 + x.2.2 = N x.2.2) →
            (∀ G, IsWord mol 𝓕.ζ A G → Tendsto (limitSum 𝓕 r s a G) atTop (𝓝 0)) →
            ∀ c ≥ c₁, Tendsto (limitSum 𝓕 r s a (W c)) atTop (𝓝 0) := by
  obtain ⟨c₁, hc₁, hc, h⟩ := exists_derivative_resolvent hO hR mol 𝓕
  refine ⟨c₁, hc₁, fun G g hG hg => ?_⟩
  obtain ⟨b, hb, hGb⟩ := hG.isInLevel hA
  obtain ⟨W, hW⟩ := h b hb G g hGb hg
  have hWL : ∀ c ≥ c₁, MemLp (W c) 2 volume := fun c hc => by
    obtain ⟨t, ht, h⟩ := (hW c hc).2.1
    exact h.memLp ht.le
  refine ⟨W, fun c hc => ⟨(hW c hc).1, hWL c hc, (hW c hc).2.2⟩, fun N hN hS => ?_⟩
  have hD := memLp_nullDerivative (𝓕 := 𝓕) hg
  have hDs := hGb.hasDerivativeSize hO hb hg hpot hV hN (hS G hG)
  have h1 := vanishesBelow_resolvent hC hO hmol hpot hV hN hD hDs
    (fun b' hb' w hw => hS w (.step b' G w g hb' hG hg hw)) hc₁ hc hW
  refine ⟨h1, fun s a hs ha => limitSum_resolvent hC hO hmol hpot hV hN hs hD
    (fun b' hb' w hw => ⟨hS w (.step b' G w g hb' hG hg hw),
      ha w (.step b' G w g hb' hG hg hw)⟩) hc
    (fun c hc => ⟨(hW c hc).1, (hW c hc).2.1, h1 c hc⟩) fun ε hε => ?_⟩
  have h2 : ∀ x ∈ s, ∃ c₂, ∀ c ≥ c₂, ∃ T : ℂ, Tendsto (fun κ : ℝ =>
      κ ^ (2 * ((x.1 : ℝ) + x.2.1 + x.2.2 + 1)) • moment 𝓕 r (W c) x.1 x.2.1 x.2.2 0 κ) atTop
        (𝓝 T) ∧ ‖T‖ ≤ ε / (∑ x ∈ s, ‖a x‖ + 1) := fun x hx =>
    exists_resolvent_limit hpot hV hN hD hDs hc₁ (fun c hc => ⟨(hW c hc).1, hWL c hc,
      (hW c hc).2.2, h1 c hc⟩) (hs x hx) (by positivity)
  choose! c₂ h2 using h2
  refine ⟨∑ x ∈ s, |c₂ x|, fun c hc => ?_⟩
  have h3 : ∀ x ∈ s, c ≥ c₂ x := fun x hx => (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun x => |c₂ x|) (fun _ _ => abs_nonneg _) hx).trans hc)
  choose! T hT hTn using fun x (hx : x ∈ s) => h2 x hx c (h3 x hx)
  refine ⟨∑ x ∈ s, a x * T x, tendsto_finsetSum _ fun x hx => (hT x hx).const_mul _, ?_⟩
  calc _ ≤ ∑ x ∈ s, ‖a x‖ * (ε / (∑ x ∈ s, ‖a x‖ + 1)) := norm_sum_le_of_le _ fun x hx => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hTn x hx) (norm_nonneg _)
    _ = (∑ x ∈ s, ‖a x‖) / (∑ x ∈ s, ‖a x‖ + 1) * ε := by rw [← Finset.sum_mul]; ring
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity)).2 (by linarith)) hε.le
    _ = ε := one_mul ε

end MolecularGround
