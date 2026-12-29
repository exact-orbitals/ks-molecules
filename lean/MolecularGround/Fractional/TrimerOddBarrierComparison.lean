module

public import MolecularGround.Fractional.TrimerSmoothGaugeComparison

/-! Exterior comparison between the positive odd ratio and the scalar
crossing barrier in the physical density weight. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem gaugeDrift_scaled_sub {Ω : Set R3} (hΩ : IsOpen Ω) {A b r : R3 → ℝ}
    (hb : ContDiffOn ℝ ∞ b Ω) (hr : ContDiffOn ℝ ∞ r Ω) (c : ℝ) {x : R3} (hx : x ∈ Ω) :
    gaugeDrift A (fun y => c * b y - r y) x = c * gaugeDrift A b x - gaugeDrift A r x := by
  have hb' := hb.contDiffAt (hΩ.mem_nhds hx)
  have hr' := hr.contDiffAt (hΩ.mem_nhds hx)
  have hcb' : ContDiffAt ℝ ∞ (fun y => c * b y) x := contDiffAt_const.mul hb'
  have hd (i : Fin 3) : partialDeriv i (fun y => c * b y - r y) x =
      c * partialDeriv i b x - partialDeriv i r x := by
    unfold partialDeriv
    rw [fderiv_fun_sub (hcb'.differentiableAt (by simp)) (hr'.differentiableAt (by simp))]
    change (fderiv ℝ (c • b) x) (EuclideanSpace.single i 1) - _ = _
    rw [fderiv_const_smul (hb'.differentiableAt (by simp))]
    rfl
  have hLap : Δ (fun y => c * b y - r y) x = c * Δ b x - Δ r x := by
    have he : Δ (fun y => c * b y - r y) x = Δ (fun y => c * b y) x - Δ r x :=
      (hcb'.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).laplacian_sub (hr'.of_le (by simp))
    rw [he]
    change Δ (c • b) x - Δ r x = _
    rw [InnerProductSpace.laplacian_smul c (hb'.of_le (by simp))]
    rfl
  have hTerm :
      (∑ i, (partialDeriv i A x / A x) * partialDeriv i (fun y => c * b y - r y) x) =
        c * (∑ i, (partialDeriv i A x / A x) * partialDeriv i b x) -
          ∑ i, (partialDeriv i A x / A x) * partialDeriv i r x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd]
    ring
  simp only [gaugeDrift, smul_eq_mul, hLap, hTerm]
  ring

/-- A bounded scalar barrier lies under a positive odd supersolution
once it does so near the finite radial and lateral boundary. The
comparison has no hypothesis about values at infinity. -/
theorem scaledBarrier_le_positiveRatio {Ω : Set R3} (hΩ : IsOpen Ω)
    {A b r ρ : R3 → ℝ} (hρ : Continuous ρ) (hρP : ∀ x, 0 < ρ x) (hρI : Integrable ρ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hAsq : ∀ x ∈ Ω, A x ^ 2 = ρ x)
    (hb : ContDiffOn ℝ ∞ b Ω) (hr : ContDiffOn ℝ ∞ r Ω)
    (hrP : ∀ x ∈ Ω, 0 < r x) (hrSup : ∀ x ∈ Ω, gaugeDrift A r x ≤ 0)
    (hbSub : ∀ x ∈ Ω, 0 < b x → 0 ≤ gaugeDrift A b x)
    {B c : ℝ} (hc : 0 < c) (hbB : ∀ x ∈ Ω, b x ≤ B)
    (hSupp : closure {x ∈ Ω | r x < c * b x} ⊆ Ω)
    (hOutside : Ωᶜ.Nonempty) : ∀ x ∈ Ω, c * b x ≤ r x := by
  classical
  let u : R3 → ℝ := Ω.indicator (fun x => c * b x - r x)
  have huEq : EqOn u (fun x => c * b x - r x) Ω := fun x hx => Set.indicator_of_mem hx _
  have hu : ContDiffOn ℝ ∞ u Ω := ((contDiffOn_const.mul hb).sub hr).congr huEq
  have hSupp' : tsupport (gaugePositive ∘ u) ⊆ Ω := by
    refine (closure_mono ?_).trans hSupp
    intro x hx
    have hxP : 0 < u x := by
      apply lt_of_not_ge
      intro hn
      apply hx
      change gaugePositive (u x) = 0
      rw [gaugePositive, intervalIntegral.integral_symm]
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun y hy => ?_)]
      · simp
      · rw [uIcc_of_le hn] at hy
        exact expNegInvGlue.zero_of_nonpos hy.2
    have hxΩ : x ∈ Ω := by
      by_contra hn
      simp [u, Set.indicator_of_notMem hn] at hxP
    exact ⟨hxΩ, by simpa [huEq hxΩ, sub_pos] using hxP⟩
  have hM : ∀ x, u x ≤ max (c * B) 0 := by
    intro x
    by_cases hx : x ∈ Ω
    · rw [huEq hx]
      exact ((sub_le_self _ (hrP x hx).le).trans (mul_le_mul_of_nonneg_left (hbB x hx) hc.le)).trans
        (le_max_left _ _)
    · simp [u, Set.indicator_of_notMem hx]
  have hSub (x : R3) (hx : x ∈ Ω) (hP : 0 < u x) : 0 ≤ gaugeDrift A u x := by
    have hLocal : u =ᶠ[𝓝 x] (fun y => c * b y - r y) :=
      Filter.Eventually.mono (hΩ.mem_nhds hx : Ω ∈ 𝓝 x) huEq
    have heLap := (InnerProductSpace.laplacian_congr_nhds hLocal).eq_of_nhds
    have heGrad (i : Fin 3) := congrArg (fun L : R3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hLocal.fderiv_eq
    have he : gaugeDrift A u x = gaugeDrift A (fun y => c * b y - r y) x := by
      simp only [gaugeDrift, heLap, partialDeriv, heGrad]
    have hP' : r x < c * b x := by
      rw [huEq hx] at hP
      exact sub_pos.mp hP
    have hbP : 0 < b x := pos_of_mul_pos_right ((hrP x hx).trans hP') hc.le
    rw [he, gaugeDrift_scaled_sub hΩ hb hr c hx]
    exact sub_nonneg.mpr ((hrSup x hx).trans (mul_nonneg hc.le (hbSub x hx hbP)))
  obtain ⟨x₀, hx₀⟩ := hOutside
  have hZero : u x₀ ≤ 0 := by simp [u, Set.indicator_of_notMem hx₀]
  have hCompare := smoothGaugeComparison hΩ hρ hρP hρI hA hAsq hu hSupp' hM hSub hZero
  intro x hx
  have h := hCompare x
  rw [huEq hx] at h
  exact sub_nonpos.mp h

end MolecularGround.Fractional.ReciprocalCrossing
