module

public import MolecularGround.Analysis.SpreadFromLevels

/-!
# The moments of a derivative

Let `G` be an eigenfunction and `D = ζ · ∇G`. Then `h (ξ G) = b ξ G - D`, since `ζ` is a null
vector. The equations for the moments of `G` and of `ξ G` have the same terms but one, and their
difference gives the moments of `D` (`moment_derivative`). So the moments of `D` have the size that
belongs to the order of vanishing of `G` (`hasDerivativeSize_derivative`).
-/

open MeasureTheory Filter Topology Set Asymptotics
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r Z b : ℝ} {V : R3 → ℝ} {v : ℕ → ℕ → ℕ → ℂ} {N : ℕ → ℕ} {G D u : R3 → ℂ}

lemma moment_ξ_mul (i j k q : ℕ) :
    moment 𝓕 r (fun y => 𝓕.ξ y * u y) i j k q = moment 𝓕 r u (i + 1) j k q := by
  funext κ
  rw [moment, moment]
  congr 1
  funext y
  simp only [momentKernel, Frame.mono, pow_succ]
  ring

/-- **The moments of a derivative.** -/
theorem moment_derivative (hV : HasMonomialExpansion 𝓕 r V v) (hG : MemLp G 2 volume)
    (hξ : MemLp (fun y => 𝓕.ξ y * G y) 2 volume) (hD : MemLp D 2 volume)
    (h1 : SolvesNear Z V r G fun y => b * G y)
    (h2 : SolvesNear Z V r (fun y => 𝓕.ξ y * G y) fun y => b * (𝓕.ξ y * G y) + (-1) * D y)
    (i j k q : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    moment 𝓕 r D i j k (q + 1) κ = κ * moment 𝓕 r G (i + 1) j k q κ -
      q * moment 𝓕 r G (i + 1) j k (q - 1) κ - 2 * j * moment 𝓕 r G i (j - 1) k (q + 1) κ +
      cutoffError 𝓕 r (fun y => 𝓕.ξ y * G y) i j k q κ - cutoffError 𝓕 r G (i + 1) j k q κ := by
  obtain ⟨B, hB⟩ := hV.bounded
  have e1 := (isMomentSystem_moment (𝓕 := 𝓕) (P := Unit) (κc := fun _ => κ) (fun _ => h1) hV.pos
    hV.measurable hB (fun _ => hG) (fun _ => integrableOn_ball (hG.const_mul _)) fun _ => hκ).eq ()
      (i + 1) j k q κ le_rfl
  have e2 := (isMomentSystem_moment (𝓕 := 𝓕) (P := Unit) (κc := fun _ => κ) (fun _ => h2) hV.pos
    hV.measurable hB (fun _ => hξ) (fun _ => integrableOn_ball
      ((hξ.const_mul _).add (hD.const_mul _)))
      fun _ => hκ).eq () i j k q κ le_rfl
  have h3 : moment 𝓕 r (fun y => V y * (𝓕.ξ y * G y)) i j k (q + 1) =
      moment 𝓕 r (fun y => V y * G y) (i + 1) j k (q + 1) := by
    rw [← moment_ξ_mul]
    congr 1
    funext y
    ring
  have h4 : (i * j : ℂ) * moment 𝓕 r G (i - 1 + 1) (j - 1) k (q + 1) κ =
      i * j * moment 𝓕 r G i (j - 1) k (q + 1) κ := by
    rcases i with _ | i
    · simp
    · rfl
  simp only [momentSource, h3, moment_ξ_mul, moment_const_mul,
    moment_add_mul hV.pos (hξ.const_mul _) hD, Nat.add_sub_cancel] at e1 e2
  simp only [sub_self, zero_div, zero_smul, zero_add, Complex.real_smul] at e1 e2
  push_cast at e1 e2
  linear_combination e2 - e1 + 2 * h4

/-- The size of the moments of a derivative. -/
theorem hasDerivativeSize_derivative (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N)
    (hG : MemLp G 2 volume) (hξ : MemLp (fun y => 𝓕.ξ y * G y) 2 volume) (hD : MemLp D 2 volume)
    (h1 : SolvesNear Z V r G fun y => b * G y)
    (h2 : SolvesNear Z V r (fun y => 𝓕.ξ y * G y) fun y => b * (𝓕.ξ y * G y) + (-1) * D y)
    (hT : VanishesBelow 𝓕 r N G) : HasDerivativeSize 𝓕 r N D := by
  intro i j k q
  set E := naturalSize N i k q + 3 / 4 with hE
  have hM := moment_isBigO hV hN hG h1 hT
  have a1 : (fun κ : ℝ => (κ : ℂ) * moment 𝓕 r G (i + 1) j k q κ) =O[atTop]
      fun κ : ℝ => κ ^ (-E) := by
    have h3 : (fun κ : ℝ => (κ : ℂ)) =O[atTop] fun κ : ℝ => κ :=
      IsBigO.of_bound 1 (by simp)
    refine (h3.mul (hM (i + 1) j k q)).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop 0] with κ hκ
    nth_rw 1 [← Real.rpow_one κ]
    rw [← Real.rpow_add hκ, hE]
    simp only [naturalSize]
    push_cast
    ring_nf
  have a2 : (fun κ : ℝ => (q : ℂ) * moment 𝓕 r G (i + 1) j k (q - 1) κ) =O[atTop]
      fun κ : ℝ => κ ^ (-E) := by
    rcases q with _ | q
    · simpa using isBigO_zero _ _
    · refine ((hM (i + 1) j k q).const_mul_left _).congr_right fun κ => ?_
      rw [hE]
      simp only [naturalSize]
      push_cast
      ring_nf
  have a3 : (fun κ : ℝ => (2 * j : ℂ) * moment 𝓕 r G i (j - 1) k (q + 1) κ) =O[atTop]
      fun κ : ℝ => κ ^ (-E) := by
    refine ((hM i (j - 1) k (q + 1)).const_mul_left _).congr_right fun κ => ?_
    rw [hE]
    simp only [naturalSize]
    push_cast
    ring_nf
  refine ((((a1.sub a2).sub a3).add (cutoffError_isBigO (𝓕 := 𝓕) hV.pos hξ i j k q E)).sub
    (cutoffError_isBigO (𝓕 := 𝓕) hV.pos hG (i + 1) j k q E)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with κ hκ
  exact (moment_derivative hV hG hξ hD h1 h2 i j k q hκ).symm

end MolecularGround
