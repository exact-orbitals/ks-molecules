module

public import MolecularGround.Fractional.TrimerDirichletSignCutoff
public import MolecularGround.Fractional.TrimerOddAbsoluteForm
public import MolecularGround.Fractional.TrimerOddAbsoluteWeak
public import MolecularGround.Fractional.TrimerPositiveOddGenerator

/-! The actual zero-energy odd solution gives a positive Dirichlet
orbital of the very same mirror-even inverse potential. -/

open Filter MeasureTheory Metric
open scoped ContDiff InnerProductSpace Laplacian ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

private theorem mirrorSign_reflected (x : R3) : g.mirrorSign (g.reflect x) = -g.mirrorSign x := by
  have he : g.signedMirrorDistance (g.reflect x) = -g.signedMirrorDistance x := by
    rw [signedMirrorDistance, g.mirrorHeight_reflect, neg_div]
    rfl
  unfold mirrorSign
  rw [he]
  rcases lt_trichotomy 0 (g.signedMirrorDistance x) with hp | hz | hn
  · simp [hp, not_lt_of_ge hp.le]
  · simp [← hz]
  · simp [hn, not_lt_of_ge hn.le]

private theorem mirrorSign_sq_of_nonzero {u : R3 → ℝ}
    (hOdd : ∀ x, u (g.reflect x) = -u x) {x : R3} (hu : u x ≠ 0) : g.mirrorSign x ^ 2 = 1 := by
  have hN : g.signedMirrorDistance x ≠ 0 := by
    intro hz
    have hH : g.mirrorHeight x = 0 :=
      (div_eq_zero_iff.mp hz).resolve_right (norm_ne_zero_iff.mpr g.mirrorAxis_ne_zero)
    have he := hOdd x
    rw [g.reflect_eq_self_of_mirrorHeight_zero hH] at he
    exact hu (by linarith)
  unfold mirrorSign
  rcases lt_or_gt_of_ne hN with hn | hp
  · simp [hn, not_lt_of_ge hn.le]
  · simp [hp]

/-- The signed absolute value of the actual real odd state satisfies the
same distributional zero equation on the whole mirror-symmetric space. -/
theorem oddAbs_preserves_zero_equation {v u : R3 → ℝ} {du : Fin 3 → R3 → ℝ}
    (hv : v ∘ g.reflect =ᵐ[volume] v) (hV : LocallyIntegrable v volume)
    (h : IsOrbitalSolution v u du 0) (hOdd : ∀ x, u (g.reflect x) = -u x)
    (hFloor : ∀ (a : R3 → ℝ) (da : Fin 3 → R3 → ℝ),
      IsLocalH1 Set.univ a da → HasCompactSupport a → (∀ᵐ x, a (g.reflect x) = -a x) →
      0 ≤ 1 / 2 * (∫ x, ∑ i, da i x ^ 2) + ∫ x, v x * a x ^ 2) :
    IsWeakLaplacian (fun x => g.mirrorSign x * ‖u x‖)
      (fun x => 2 * (v x * (g.mirrorSign x * ‖u x‖))) := by
  let w : R3 → ℝ := fun x => g.mirrorSign x * ‖u x‖
  let dw (i : Fin 3) (x : R3) := g.mirrorSign x * (‖u x‖⁻¹ * ⟪u x, du i x⟫_ℝ)
  have hw : HasH1Gradient w dw := g.oddAbs_hasH1Gradient h.hasH1Gradient hOdd
  have hwo (x : R3) : w (g.reflect x) = -w x := by
    simp only [w, g.mirrorSign_reflected, hOdd, norm_neg, neg_mul]
  have hSq (x : R3) : w x ^ 2 = u x ^ 2 := by
    by_cases hx : u x = 0
    · simp [w, hx]
    · simp only [w, mul_pow, g.mirrorSign_sq_of_nonzero hOdd hx, one_mul, Real.norm_eq_abs, sq_abs]
  have hwb : LocallyMemLp Set.univ w ∞ := by
    intro K hK hc
    refine ((h.bounded K hK hc).norm).mono' hw.memLp.aestronglyMeasurable.restrict
      (ae_of_all _ fun x => ?_)
    change ‖w x‖ ≤ ‖u x‖
    have he : ‖w x‖ ^ 2 = ‖u x‖ ^ 2 := by simpa only [Real.norm_eq_abs, sq_abs] using hSq x
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) he.le
  have hCross (i : Fin 3) (x : R3) : w x * dw i x = u x * du i x := by
    by_cases hx : u x = 0
    · simp [w, dw, hx]
    · have hS := g.mirrorSign_sq_of_nonzero hOdd hx
      have hn : ‖u x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      simp only [w, dw, Real.inner_apply]
      calc
        _ = g.mirrorSign x ^ 2 * (‖u x‖ * ‖u x‖⁻¹) * (u x * du i x) := by ring
        _ = _ := by rw [hS, mul_inv_cancel₀ hn, one_mul, one_mul]
  have hGrad (i : Fin 3) (x : R3) : dw i x ^ 2 ≤ du i x ^ 2 := by
    by_cases hx : u x = 0
    · simpa [dw, hx] using sq_nonneg (du i x)
    · have hs : ‖u x‖ ^ 2 = u x ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      simp only [dw, Real.inner_apply, mul_pow, inv_pow, g.mirrorSign_sq_of_nonzero hOdd hx, one_mul, hs]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hx), one_mul]
  exact g.weakLaplacian_of_odd_zero_pairing hv hV hw hwb hwo (fun η hη hηOdd =>
    g.odd_form_pairing_zero_of_modulus h hV (IsLocalH1.of_hasH1Gradient hw hwb) hwo hSq hCross
      hGrad hFloor (IsLocalH1.of_contDiff hη.smooth) hη.compact (ae_of_all _ hηOdd))

/-- A nonzero odd zero mode and the actual odd-sector form floor give a
positive-side Dirichlet zero orbital with the same local potential. -/
theorem positive_odd_generator_of_zero_mode {N T : ℝ} {ρ v u : R3 → ℝ}
    {X : DensityMatrix ℝ N} {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ}
    (h : SolvesLocalPotentialEquations ρ v X T d F ε)
    (hρ : Continuous ρ) (hN : 2 < N) (hN' : N < 4) (hv : v ∘ g.reflect =ᵐ[volume] v)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C)
    {du : Fin 3 → R3 → ℝ} (hSol : IsOrbitalSolution v u du 0)
    (hOdd : ∀ x, u (g.reflect x) = -u x) (hNe : ¬ u =ᵐ[volume] 0) :
    ∃ H : R3 → ℝ, H = g.positiveMirrorHalf.indicator (fun x => |u x|) ∧
      (∃ dH : Fin 3 → R3 → ℝ, HasH1Gradient H dH) ∧
      HasWeakLaplacianIn g.positiveMirrorHalf H (fun x => 2 * (v x * H x)) ∧
      ∀ a ∈ g.positiveMirrorHalf, ∃ R > 0, ∃ m > 0, ∀ᵐ x, x ∈ ball a R → m ≤ H x := by
  have hLap := g.oddAbs_preserves_zero_equation hv h.locallyIntegrable hSol hOdd
    (fun _ _ ha hc hOddA => g.odd_compact_form_nonneg h hρ hN hN' hv hvb ha hc hOddA)
  let W : R3 → ℝ := fun x => g.mirrorSign x * ‖u x‖
  have heq (x : R3) (hx : x ∈ g.positiveMirrorHalf) : |u x| = W x := by
    have hp : 0 < g.mirrorHeight x := hx
    have hs : 0 < g.signedMirrorDistance x := div_pos hp (norm_pos_iff.mpr g.mirrorAxis_ne_zero)
    simp [W, mirrorSign, hs, Real.norm_eq_abs]
  have hRest : HasWeakLaplacianIn g.positiveMirrorHalf W (fun x => 2 * (v x * W x)) := by
    intro η hη _
    have hz : (∫ x, W x * Δ η x) = ∫ x, (2 * (v x * W x)) * η x := hLap.weak η hη
    calc
      _ = ∫ x, W x * Δ η x := integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      _ = ∫ x, (2 * (v x * W x)) * η x := hz
      _ = _ := integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have hAbs : HasWeakLaplacianIn g.positiveMirrorHalf (fun x => |u x|) (fun x => 2 * (v x * |u x|)) :=
    hRest.congr_on heq (fun x hx => by
      change 2 * (v x * |u x|) = 2 * (v x * W x)
      rw [heq x hx])
  obtain ⟨H, hHE, hHLap, hHPos⟩ :=
    g.positive_odd_generator_of_abs_equation hSol h.locallyIntegrable hvb hOdd hNe hAbs
  refine ⟨H, hHE, ?_, hHLap, hHPos⟩
  have hW := g.oddAbs_hasH1Gradient hSol.hasH1Gradient hOdd
  have hH := (hW.add hW.norm).const_smul (1 / 2 : ℝ)
  have he : (fun x => (1 / 2 : ℝ) • (W x + ‖W x‖)) = H := by
    funext x
    rw [hHE]
    rcases lt_trichotomy 0 (g.signedMirrorDistance x) with hp | hz | hn
    · have hx : x ∈ g.positiveMirrorHalf :=
        (div_pos_iff_of_pos_right (norm_pos_iff.mpr g.mirrorAxis_ne_zero)).mp hp
      rw [Set.indicator_of_mem hx, ← heq x hx]
      simp only [Real.norm_eq_abs, abs_abs, smul_eq_mul]
      ring
    · have hx : x ∉ g.positiveMirrorHalf := fun hx => by
        have hp' : 0 < g.signedMirrorDistance x :=
          div_pos (show 0 < g.mirrorHeight x from hx) (norm_pos_iff.mpr g.mirrorAxis_ne_zero)
        linarith
      rw [Set.indicator_of_notMem hx]
      simp [W, mirrorSign, ← hz]
    · have hx : x ∉ g.positiveMirrorHalf := fun hx =>
        hn.not_gt (div_pos (show 0 < g.mirrorHeight x from hx) (norm_pos_iff.mpr g.mirrorAxis_ne_zero))
      rw [Set.indicator_of_notMem hx]
      simp [W, mirrorSign, hn, not_lt_of_ge hn.le]
  exact ⟨_, he ▸ hH⟩

end MolecularGround.Fractional.EquilateralTrimer
