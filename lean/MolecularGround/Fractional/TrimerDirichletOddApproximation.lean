module

public import MolecularGround.Fractional.TrimerOddDirichlet

/-! Smooth odd approximants for the actual real Sobolev orbital. -/

open Filter MeasureTheory Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

private theorem L2Limit_congr_univ {u w : ℕ → R3 → ℝ} {f z : R3 → ℝ}
    (h : L2Limit Set.univ u f) (hu : ∀ k, u k =ᵐ[volume] w k) (hf : f =ᵐ[volume] z) :
    L2Limit Set.univ w z := by
  refine L2Limit.of_integral_sq_sub (fun k => (h.memLp k).ae_eq (hu k))
    (h.memLp_limit.ae_eq hf) (h.tendsto_integral_sq_sub.congr fun k => ?_)
  exact integral_congr_ae ((hu k).mp (hf.mono fun x hx hx' => by
    change ‖u k x - f x‖ ^ 2 = ‖w k x - z x‖ ^ 2
    rw [hx, hx']))

private theorem L2Limit_mirror {u : ℕ → R3 → ℝ} {f : R3 → ℝ}
    (h : L2Limit Set.univ u f) :
    L2Limit Set.univ (fun k x => u k (g.reflect x)) (fun x => f (g.reflect x)) := by
  let mp := g.oneBodyMirror_measurePreserving
  refine L2Limit.of_integral_sq_sub (fun k => (h.memLp k).comp_measurePreserving mp)
    (h.memLp_limit.comp_measurePreserving mp) (h.tendsto_integral_sq_sub.congr fun k => ?_)
  exact (mp.integral_comp g.oneBodyMirror.toHomeomorph.measurableEmbedding
    (fun x => ‖u k x - f x‖ ^ 2)).symm

private theorem partialDeriv_mirror {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (x : R3) :
    partialDeriv i (f ∘ g.reflect) x = g.mirrorGradient (fun j => partialDeriv j f) i x := by
  have hr : HasFDerivAt g.reflect (g.mirrorDirection : R3 →L[ℝ] R3) x := by
    have h : g.reflect = fun y => g.mirrorDirection y + (g.position 2 - g.mirrorDirection (g.position 1)) := by
      funext y
      rw [g.reflect_affine_forGradient, map_sub]
      abel
    rw [h]
    exact (g.mirrorDirection : R3 →L[ℝ] R3).hasFDerivAt.add_const _
  have hd := ((hf.differentiable (by simp) (g.reflect x)).hasFDerivAt.comp x hr).fderiv
  rw [partialDeriv, hd, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (g.reflect x) (g.mirrorDirection (EuclideanSpace.single i 1)) = _
  simpa only [mirrorGradient, smul_eq_mul] using
    fderiv_apply_eq_sum f (g.reflect x) (g.mirrorDirection (EuclideanSpace.single i 1))

/-- Reflection averaging of usual smooth Sobolev approximants produces
pointwise odd approximants, with all weak-gradient components converging
strongly. -/
theorem exists_smooth_odd_approximation {u : R3 → ℝ} {du : Fin 3 → R3 → ℝ}
    (h : HasH1Gradient u du) (hOdd : ∀ x, u (g.reflect x) = -u x) :
    ∃ f : ℕ → R3 → ℝ, (∀ k, ContDiff ℝ ∞ (f k)) ∧
      (∀ k x, f k (g.reflect x) = -f k x) ∧ L2Limit Set.univ f u ∧
      ∀ i, L2Limit Set.univ (fun k => partialDeriv i (f k)) (du i) := by
  obtain ⟨a, ha, hL, hD, _, _, _, _⟩ := h.exists_smoothing
  let f (k : ℕ) : R3 → ℝ := (1 / 2 : ℝ) • (a k - a k ∘ g.reflect)
  have hL' : L2Limit Set.univ a u := hL.mono_univ
  have hD' (i : Fin 3) : L2Limit Set.univ (fun k => partialDeriv i (a k)) (du i) := (hD i).mono_univ
  have hr := g.L2Limit_mirror hL'
  have hsum := (hL'.add (hr.const_smul (-1))).const_smul (1 / 2)
  have hGR := g.hasH1Gradient_mirror h
  have hGRe (i : Fin 3) : g.mirrorGradient du i =ᵐ[volume] fun x => -du i x :=
    (hGR.gradient_ae_eq (h.const_smul (-1)) (ae_of_all _ fun x => by simp [hOdd]) i).mono
      (fun x hx => hx.trans (neg_one_smul ℝ _))
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro k
    change ContDiff ℝ ∞ (fun x => (1 / 2 : ℝ) • (a k x - (a k ∘ g.reflect) x))
    exact ((ha k).sub ((ha k).comp g.mirror_contDiff)).const_smul (1 / 2 : ℝ)
  · intro k x
    simp only [f, Pi.smul_apply, Pi.sub_apply, Function.comp_apply, g.reflect_involutive, smul_eq_mul]
    ring
  · refine L2Limit_congr_univ hsum (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · simp only [smul_eq_mul, f, Pi.smul_apply, Pi.sub_apply, Function.comp_apply]
      ring
    · simp only [smul_eq_mul, hOdd]
      ring
  · intro i
    have hMir : L2Limit Set.univ (fun k x => g.mirrorGradient (fun j => partialDeriv j (a k)) i x)
        (g.mirrorGradient du i) := by
      unfold mirrorGradient
      simpa only [smul_eq_mul] using L2Limit.sum (s := Finset.univ)
        (fun j _ => (g.L2Limit_mirror (hD' j)).const_smul
          (g.mirrorDirection (EuclideanSpace.single i 1) j))
    have ht := ((hD' i).add (hMir.const_smul (-1))).const_smul (1 / 2)
    refine L2Limit_congr_univ ht (fun k => ae_of_all _ fun x => ?_) (hGRe i |>.mono fun x hx => ?_)
    · have hd := ((ha k).differentiable (by simp) x).hasFDerivAt.sub
        (((ha k).comp g.mirror_contDiff).differentiable (by simp) x).hasFDerivAt
      have hh := hd.const_smul (1 / 2 : ℝ)
      change _ = partialDeriv i ((1 / 2 : ℝ) • (a k - a k ∘ g.reflect)) x
      rw [partialDeriv, hh.fderiv, smul_apply, sub_apply,
        ← partialDeriv, ← partialDeriv, g.partialDeriv_mirror (ha k)]
      simp only [smul_eq_mul]
      ring
    · simp only [smul_eq_mul, hx]
      ring

end MolecularGround.Fractional.EquilateralTrimer
