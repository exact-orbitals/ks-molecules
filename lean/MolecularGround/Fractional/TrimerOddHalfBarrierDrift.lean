module

public import MolecularGround.Fractional.TrimerOddBarrierComparison
public import MolecularGround.Fractional.TrimerOddHalfBarrierAlgebra

/-! The scalar half-power odd barrier, with the physical differential
inequality exposed as its analytic input. -/

open Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Dot product and Euclidean norm of the three physical derivatives. -/
def oddBarrierGradDot (u z : R3 → ℝ) (x : R3) : ℝ :=
  ∑ i : Fin 3, partialDeriv i u x * partialDeriv i z x

def oddBarrierGrad (u : R3 → ℝ) (x : R3) : ℝ :=
  Real.sqrt (∑ i : Fin 3, partialDeriv i u x ^ 2)

private theorem gradDot_bound (u z : R3 → ℝ) (x : R3) :
    |oddBarrierGradDot u z x| ≤ oddBarrierGrad u x * oddBarrierGrad z x := by
  rw [abs_le]
  constructor
  · have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i : Fin 3 => -partialDeriv i u x) (fun i : Fin 3 => partialDeriv i z x)
    simp only [neg_mul,Finset.sum_neg_distrib,neg_sq] at h
    exact neg_le.mp h
  · exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _

private theorem oddHalfBarrier_drift_identity {Ω : Set R3} (hΩ : IsOpen Ω) {x : R3} (hx : x ∈ Ω)
    {A w z u α : R3 → ℝ} (hAeq : EqOn A (fun y => w y * z y ^ 2) Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hz : ContDiffOn ℝ ∞ z Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hα : ContDiffOn ℝ ∞ α Ω) (hw0 : w x ≠ 0) (hz0 : z x ≠ 0) (hu0 : u x ≠ 0)
    (hRad : oddBarrierGradDot w α x = 0) :
    gaugeDrift A (fun y => 1 + u y * z y - α y) x =
      u x * gaugeDrift A z x + z x * gaugeDrift w u x +
        6 * oddBarrierGradDot u z x - Δ α x - (4 / z x) * oddBarrierGradDot α z x := by
  have hN := hΩ.mem_nhds hx
  have hwD := (hw.contDiffAt hN).differentiableAt (by simp)
  have hzD := (hz.contDiffAt hN).differentiableAt (by simp)
  have huD := (hu.contDiffAt hN).differentiableAt (by simp)
  have hαD := (hα.contDiffAt hN).differentiableAt (by simp)
  have hDer (i : Fin 3) : partialDeriv i A x / A x =
      partialDeriv i w x / w x + 2 * partialDeriv i z x / z x := by
    have he : A =ᶠ[𝓝 x] fun y => w y * z y ^ 2 := Filter.Eventually.mono hN hAeq
    unfold partialDeriv
    rw [he.fderiv_eq,he.eq_of_nhds]
    change (fderiv ℝ (fun y => w y * (z ^ 2) y) x) (EuclideanSpace.single i 1) /
      (w x * z x ^ 2) = _
    rw [fderiv_fun_mul hwD (hzD.pow 2),fderiv_pow 2 hzD]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.pow_apply]
    field_simp [hw0,hz0]
    ring
  have hProd (i : Fin 3) : partialDeriv i (fun y => 1 + u y * z y - α y) x =
      partialDeriv i u x * z x + u x * partialDeriv i z x - partialDeriv i α x := by
    have hProdD : DifferentiableAt ℝ (fun y => u y * z y) x := huD.mul hzD
    have hOneD : DifferentiableAt ℝ (fun _ : R3 => (1 : ℝ)) x := differentiableAt_const 1
    have hSumD : DifferentiableAt ℝ (fun y => 1 + u y * z y) x := hOneD.add hProdD
    unfold partialDeriv
    rw [fderiv_fun_sub hSumD hαD,fderiv_fun_add hOneD hProdD,fderiv_fun_mul huD hzD]
    simp [smul_eq_mul]
    ring
  have hΔProd :
      Δ (fun y => u y * z y) x =
        u x * Δ z x + z x * Δ u x + 2 * oddBarrierGradDot u z x := by
    have H := tagged_gauge_conjugation hΩ hx hu hz hu0
    have h := congrArg (u x * ·) H
    change u x * ((u x)⁻¹ * Δ (fun y => u y * z y) x) = _ at h
    rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul] at h
    rw [h]
    simp only [gaugeDrift,smul_eq_mul,oddBarrierGradDot]
    have hSum : u x * (∑ i : Fin 3, partialDeriv i u x / u x * partialDeriv i z x) =
        ∑ i : Fin 3, partialDeriv i u x * partialDeriv i z x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by field_simp [hu0]
    rw [mul_add,mul_add,mul_left_comm (u x) 2,hSum]
    field_simp [hu0]
    ring
  have hL : Δ (fun y => 1 + u y * z y - α y) x =
      u x * Δ z x + z x * Δ u x + 2 * oddBarrierGradDot u z x - Δ α x := by
    have hP := ((hu.mul hz).contDiffAt hN).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    have hα' := (hα.contDiffAt hN).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    have h1 : ContDiffAt ℝ 2 (fun _ : R3 => (1 : ℝ)) x := contDiffAt_const
    have hSub : Δ (fun y => 1 + u y * z y - α y) x =
        Δ (fun y => 1 + u y * z y) x - Δ α x := (h1.add hP).laplacian_sub hα'
    have hAdd : Δ (fun y => 1 + u y * z y) x = Δ (fun _ : R3 => (1 : ℝ)) x + Δ (fun y => u y * z y) x :=
      h1.laplacian_add hP
    rw [hSub,hAdd,InnerProductSpace.laplacian_const,hΔProd]
    simp only [Pi.zero_apply,zero_add]
  have hRad' : (∑ i : Fin 3, partialDeriv i w x / w x * partialDeriv i α x) = 0 := by
    have he : (∑ i : Fin 3, partialDeriv i w x / w x * partialDeriv i α x) =
        (oddBarrierGradDot w α x) / w x := by
      unfold oddBarrierGradDot
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he,hRad,zero_div]
  rw [gaugeDrift,hL]
  simp only [hProd,hDer,smul_eq_mul]
  have hSum :
      (∑ i : Fin 3, (partialDeriv i w x / w x + 2 * partialDeriv i z x / z x) *
        (partialDeriv i u x * z x + u x * partialDeriv i z x - partialDeriv i α x)) =
      u x * (∑ i : Fin 3, partialDeriv i A x / A x * partialDeriv i z x) +
      z x * (∑ i : Fin 3, partialDeriv i w x / w x * partialDeriv i u x) +
      2 * oddBarrierGradDot u z x - (2 / z x) * oddBarrierGradDot α z x := by
    rw [show (∑ i : Fin 3, (partialDeriv i w x / w x + 2 * partialDeriv i z x / z x) *
        (partialDeriv i u x * z x + u x * partialDeriv i z x - partialDeriv i α x)) =
      u x * (∑ i : Fin 3, partialDeriv i A x / A x * partialDeriv i z x) +
      z x * (∑ i : Fin 3, partialDeriv i w x / w x * partialDeriv i u x) +
      2 * oddBarrierGradDot u z x - (2 / z x) * oddBarrierGradDot α z x -
      (∑ i : Fin 3, partialDeriv i w x / w x * partialDeriv i α x) by
        simp only [oddBarrierGradDot, hDer, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hz0]
        ring]
    rw [hRad',sub_zero]
  rw [hSum]
  simp only [gaugeDrift,smul_eq_mul]
  ring


/-- The exact scalar barrier has nonnegative odd ratio drift once the
physical half-power differential input and radial/angular bounds hold. -/
theorem exists_oddHalfBarrier_nonnegDrift {c C Z J J₀ κ : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hJ : 0 ≤ J) (hJ₀ : 0 ≤ J₀) (hκ : 0 < κ) :
    ∃ K R : ℝ, 0 < K ∧ 0 < R ∧ K ≤ R ∧
      ∀ {Ω : Set R3}, IsOpen Ω → ∀ {A w z u α : R3 → ℝ},
      EqOn A (fun y => w y * z y ^ 2) Ω →
      ContDiffOn ℝ ∞ w Ω → ContDiffOn ℝ ∞ z Ω →
      ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ α Ω →
      ∀ x ∈ Ω, R ≤ ‖x‖ → 0 < w x → 0 < z x → z x ≤ Z →
      1 ≤ u x → u x ≤ 2 →
      (c / z x ^ 3 - C * z x) / ‖x‖ ^ 2 + oddBarrierGrad z x ^ 2 / z x ≤ gaugeDrift A z x →
      (K * κ / 2) / ‖x‖ ^ 2 ≤ gaugeDrift w u x →
      oddBarrierGrad u x ≤ K / ‖x‖ ^ 2 →
      Δ α x ≤ J₀ / ‖x‖ ^ 2 → oddBarrierGrad α x ≤ J / ‖x‖ →
      oddBarrierGradDot w α x = 0 →
      0 ≤ gaugeDrift A (fun y => 1 + u y * z y - α y) x := by
  obtain ⟨K,R,hK,hR,hKR,hParam⟩ := exists_oddHalfBarrier_parameters
    (Q := 16 * J ^ 2) (C := 2 * C * Z + J₀) hc (by positivity) (by positivity) hκ
  refine ⟨K,R,hK,hR,hKR,?_⟩
  intro Ω hΩ A w z u α hAeq hw hz hu hα x hx hxR hw0 hz0 hzZ hu1 hu2 hzEq huEq huGrad hαLap hαGrad hRad
  let r := ‖x‖
  let g := oddBarrierGrad z x
  have hr : 0 < r := hR.trans_le hxR
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hu0 : 0 < u x := by linarith
  have hZEq : (c / z x ^ 3 - 2 * C * Z) / r ^ 2 + g ^ 2 / z x ≤ u x * gaugeDrift A z x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hzEq hu0.le)
    have hA : c / z x ^ 3 ≤ u x * (c / z x ^ 3) :=
      le_mul_of_one_le_left (by positivity) hu1
    have hG : g ^ 2 / z x ≤ u x * (g ^ 2 / z x) :=
      le_mul_of_one_le_left (by positivity) hu1
    have hB : u x * (C * z x) ≤ 2 * C * Z := by
      calc
        _ ≤ 2 * (C * Z) := mul_le_mul hu2 (mul_le_mul_of_nonneg_left hzZ hC) (by positivity) (by norm_num)
        _ = _ := by ring
    have hD := div_le_div_of_nonneg_right (sub_le_sub hA hB) (sq_nonneg r)
    rw [show u x * ((c / z x ^ 3 - C * z x) / r ^ 2 + g ^ 2 / z x) =
        (u x * (c / z x ^ 3) - u x * (C * z x)) / r ^ 2 + u x * (g ^ 2 / z x) by ring]
    exact add_le_add hD hG
  have hUEq := mul_le_mul_of_nonneg_left huEq hz0.le
  have hDotU : -(K / r ^ 2 * g) ≤ oddBarrierGradDot u z x :=
    (neg_le_neg (mul_le_mul_of_nonneg_right huGrad hg)).trans (abs_le.mp (gradDot_bound u z x)).1
  have hDotA : oddBarrierGradDot α z x ≤ J / r * g :=
    (abs_le.mp (gradDot_bound α z x)).2.trans (mul_le_mul_of_nonneg_right hαGrad hg)
  have hDotA' := mul_le_mul_of_nonneg_left hDotA (by positivity : 0 ≤ 4 / z x)
  have hYoung := oddHalfBarrier_young hK.le hJ hr hz0 (g := g)
  have hYoung' :
      6 * (K / r ^ 2 * g) + (4 / z x) * (J / r * g) ≤
        g ^ 2 / (2 * z x) + 36 * K ^ 2 * z x / r ^ 4 + 16 * J ^ 2 / (r ^ 2 * z x) := by
    convert hYoung using 1 <;> ring
  have hP := div_nonneg (hParam r hxR (z x) hz0) (sq_nonneg r)
  have hP' :
      0 ≤ (c / z x ^ 3 - 2 * C * Z) / r ^ 2 + z x * ((K * κ / 2) / r ^ 2) -
        J₀ / r ^ 2 - 36 * K ^ 2 * z x / r ^ 4 - 16 * J ^ 2 / (r ^ 2 * z x) := by
    convert hP using 1
    field_simp [hr.ne',hz0.ne']
    <;> ring
  have hLeft : 0 ≤ u x * gaugeDrift A z x + z x * gaugeDrift w u x +
      6 * oddBarrierGradDot u z x - Δ α x - (4 / z x) * oddBarrierGradDot α z x := by
    have he : g ^ 2 / (2 * z x) ≤ g ^ 2 / z x := by
      have H : 0 ≤ g ^ 2 / z x := by positivity
      rw [show g ^ 2 / (2 * z x) = (g ^ 2 / z x) / 2 by ring]
      linarith
    linarith only [hZEq,hUEq,hDotU,hDotA',hαLap,hYoung',hP',he]
  rwa [oddHalfBarrier_drift_identity hΩ hx hAeq hw hz hu hα hw0.ne' hz0.ne' hu0.ne' hRad]

end MolecularGround.Fractional.ReciprocalCrossing
