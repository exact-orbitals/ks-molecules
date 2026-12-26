module

public import MolecularGround.Analysis.EscapeWeight
public import MolecularGround.Analysis.Slices

/-!
# The cutoff to a cone of directions

A cutoff `φ = ψ²` that is zero outside `coneRegion`, where `|x| ≥ R` and `x` is almost parallel to
the direction `ν` of the electrons that leave, and one on the smaller set `coneInterior`
(`exists_isCutoff`). It depends only on `|x|` and on the positions of the electrons that leave.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- A cutoff `φ = ψ²` with bounded derivatives, zero outside `Ω` and one on `T`. -/
structure IsCutoff (Ω T : Set (Config n)) (C : ℝ) (ψ φ : Config n → ℝ) : Prop where
  smooth_root : ContDiff ℝ ∞ ψ
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ x, 0 ≤ φ x
  le_one : ∀ x, φ x ≤ 1
  root_le : ∀ x, |ψ x| ≤ C
  root_deriv_le : ∀ i x, |partialDeriv i ψ x| ≤ C
  deriv_le : ∀ i x, |partialDeriv i φ x| ≤ C * |ψ x|
  laplacian_le : ∀ x, |Δ φ x| ≤ C
  root_eq_zero : ∀ x ∉ Ω, ψ x = 0
  root_deriv_eq_zero : ∀ i, ∀ x ∉ Ω, partialDeriv i ψ x = 0
  eq_zero : ∀ x ∉ Ω, φ x = 0
  eq_one : ∀ x ∈ T, φ x = 1
  deriv_eq_zero : ∀ i x, x ∉ Ω ∨ x ∈ T → partialDeriv i φ x = 0
  laplacian_eq_zero : ∀ x, x ∉ Ω ∨ x ∈ T → Δ φ x = 0

/-- The support of the cutoff to large distances and to directions near `ν`. -/
def coneRegion (e : Division n m q) (ν : Config m) (κ R : ℝ) : Set (Config n) :=
  {x | R ≤ ‖x‖ ∧ (1 - κ) * ‖x‖ ≤ ⟪ν, e.leaving x⟫_ℝ}

/-- The region where the cutoff is one. -/
def coneInterior (e : Division n m q) (ν : Config m) (κ R : ℝ) : Set (Config n) :=
  {x | 2 * R < ‖x‖ ∧ (1 - κ / 2) * ‖x‖ < ⟪ν, e.leaving x⟫_ℝ}

lemma isClosed_coneRegion (e : Division n m q) (ν : Config m) (κ R : ℝ) :
    IsClosed (coneRegion e ν κ R) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le
    (continuous_const.mul continuous_norm) (continuous_const.inner e.continuous_leaving))

lemma isOpen_coneInterior (e : Division n m q) (ν : Config m) (κ R : ℝ) :
    IsOpen (coneInterior e ν κ R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt
    (continuous_const.mul continuous_norm) (continuous_const.inner e.continuous_leaving))

lemma abs_partialDeriv_le {F : Config n → ℝ} (hF : ContDiff ℝ ∞ F) (i : Fin n × Fin 3)
    (x : Config n) : |partialDeriv i F x| ≤ ‖iteratedFDeriv ℝ 1 F x‖ := by
  have h1 := norm_iteratedFDeriv_partialDeriv_le hF i 0 x
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1

/-- **The cutoff.** -/
lemma exists_isCutoff (e : Division n m q) (ν : Config m) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    ∃ (ψ φ : Config n → ℝ) (C : ℝ), 0 ≤ C ∧
      IsCutoff (coneRegion e ν κ R) (coneInterior e ν κ R) C ψ φ ∧
      ∀ x x', ‖x'‖ = ‖x‖ → e.leaving x' = e.leaving x → φ x' = φ x := by
  obtain ⟨ψ, hψ, hψ0, hψ1, hψ2, hψ3, hψ4⟩ := exists_coneCutoff (e.join ν 0) hκ hR
  obtain ⟨C₁, hC₁⟩ := hψ4 1
  obtain ⟨C₂, hC₂⟩ := hψ4 2
  simp only [e.inner_join_zero] at hψ1 hψ2 hψ3
  set N : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have hφ : ContDiff ℝ ∞ fun x => ψ x * ψ x := hψ.mul hψ
  have hd : ∀ i x, |partialDeriv i ψ x| ≤ C₁ := fun i x =>
    (abs_partialDeriv_le hψ i x).trans (hC₁ x)
  have hψa : ∀ x, |ψ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hψ0 x).1]
    exact (hψ0 x).2
  have h0 : ∀ x ∉ coneRegion e ν κ R, ψ x = 0 := fun x hx => by_contra fun h => hx (hψ1 x h)
  have h1 : ∀ x ∈ coneInterior e ν κ R, ψ x * ψ x = 1 := fun x hx => by
    rw [hψ2 x hx.1.le hx.2.le, one_mul]
  have h2 : ∀ x, x ∉ coneRegion e ν κ R ∨ x ∈ coneInterior e ν κ R →
      ∃ c : ℝ, (fun x => ψ x * ψ x) =ᶠ[𝓝 x] fun _ => c := by
    rintro x (hx | hx)
    · refine ⟨0, ?_⟩
      filter_upwards [(isClosed_coneRegion e ν κ R).isOpen_compl.mem_nhds hx] with y hy
      rw [h0 y hy, zero_mul]
    · refine ⟨1, ?_⟩
      filter_upwards [(isOpen_coneInterior e ν κ R).mem_nhds hx] with y hy using h1 y hy
  have hd2 : ∀ i x, partialDeriv i (fun x => ψ x * ψ x) x = 2 * (partialDeriv i ψ x * ψ x) :=
    fun i x => by
      rw [partialDeriv_mul (hψ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
      ring
  refine ⟨ψ, fun x => ψ x * ψ x, 1 + 2 * C₁ + 2 * N * (C₂ + C₁ ^ 2), by positivity,
    ⟨hψ, hφ, fun x => mul_self_nonneg _, fun x => ?_, fun x => (hψa x).trans ?_, fun i x =>
      (hd i x).trans ?_, fun i x => ?_, fun x => ?_, h0,
      fun i => partialDeriv_eq_zero_of_notMem (isClosed_coneRegion e ν κ R) h0 i,
      fun x hx => by rw [h0 x hx, zero_mul], h1, fun i x hx => ?_, fun x hx => ?_⟩,
    fun x x' h h' => ?_⟩
  · nlinarith [(hψ0 x).1, (hψ0 x).2]
  · have : 0 ≤ 2 * C₁ + 2 * N * (C₂ + C₁ ^ 2) := by positivity
    linarith
  · have : 0 ≤ 1 + C₁ + 2 * N * (C₂ + C₁ ^ 2) := by positivity
    linarith
  · rw [hd2, abs_mul, abs_mul, abs_two, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have : 0 ≤ 1 + 2 * N * (C₂ + C₁ ^ 2) := by positivity
    linarith [hd i x]
  · have h3 : ∀ i, |partialDeriv i (partialDeriv i fun x => ψ x * ψ x) x| ≤
        2 * (C₂ + C₁ ^ 2) := by
      intro i
      have h4 : partialDeriv i (fun x => ψ x * ψ x) =
          fun x => (2 * partialDeriv i ψ x) * ψ x := funext fun x => by rw [hd2, mul_assoc]
      have h5 := contDiff_partialDeriv hψ i
      have h6 : partialDeriv i (fun x => 2 * partialDeriv i ψ x) x = 2 * hessian ψ i i x :=
        partialDeriv_const_mul h5 2 i x
      rw [h4, partialDeriv_mul ((contDiff_const.mul h5).differentiable (by simp) x)
        (hψ.differentiable (by simp) x), h6]
      have h7 := (abs_hessian_le hψ i i x).trans (hC₂ x)
      have h8 : |hessian ψ i i x| * |ψ x| ≤ C₂ * 1 :=
        mul_le_mul h7 (hψa x) (abs_nonneg _) hC₂0
      have h9 : |partialDeriv i ψ x| ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hd i x) 2
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
      nlinarith
    rw [laplacian_eq_sum_partialDeriv hφ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h3 i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
    linarith
  · obtain ⟨c, hc⟩ := h2 x hx
    rw [partialDeriv, hc.fderiv_eq]
    simp
  · obtain ⟨c, hc⟩ := h2 x hx
    rw [(InnerProductSpace.laplacian_congr_nhds hc).self_of_nhds]
    simp
  · simp only [hψ3 x x' h (by rw [h'])]

end MolecularGround
