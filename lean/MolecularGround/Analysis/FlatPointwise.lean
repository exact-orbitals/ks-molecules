module

public import MolecularGround.Analysis.FreeFlatAlgebra

/-!
# Two algebraic inequalities

The square of the first-order term bounds the negative part of the gradient term. A gradient splits
into its part along a unit vector and the rest.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround

/-- The negative radial part of the gradient term is bounded by the square of the first-order term
and by the tangential part. The variables are norms of vectors. -/
lemma flat_drift_absorption {D c L K r δ p t v A : ℝ}
    (hD : 0 < D) (hc : 0 < c) (hL : 0 < L) (_hK : 0 ≤ K)
    (hr : 0 < r) (hrlarge : 4*L ≤ D^2*r) (_hδ : 0 ≤ δ)
    (hδsmall : 4*L*δ^2 ≤ c*D^2) (hp : 0 ≤ p) (_ht : 0 ≤ t) (_hv : 0 ≤ v) (_hA : 0 ≤ A)
    (hbound : D*p ≤ A + δ*t + K/r*v) :
    -(4*L*K^2/(D^2*r^3))*v^2 ≤ A^2 - (L/r)*p^2 + (c/r)*t^2 := by
  have hsq : D^2*p^2 ≤ 3*(A^2 + δ^2*t^2 + (K/r*v)^2) := by
    have hh := pow_le_pow_left₀ (mul_nonneg hD.le hp) hbound 2
    nlinarith [sq_nonneg (A-δ*t),sq_nonneg (A-K/r*v),sq_nonneg (δ*t-K/r*v)]
  have hscale := mul_le_mul_of_nonneg_left hsq (show 0 ≤ L/(D^2*r) by positivity)
  have hAcoef : 3*L/(D^2*r) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have htcoef : 3*L*δ^2/(D^2*r) ≤ c/r := by
    apply (div_le_iff₀ (by positivity)).2
    have he : c/r*(D^2*r)=c*D^2 := by field_simp
    rw [he]
    linarith [mul_nonneg (show 0 ≤ L from hL.le) (sq_nonneg δ)]
  have h1 := mul_le_mul_of_nonneg_right hAcoef (sq_nonneg A)
  have h2 := mul_le_mul_of_nonneg_right htcoef (sq_nonneg t)
  have h3 : 3*L/(D^2*r)*(K/r*v)^2 ≤ 4*L*K^2/(D^2*r^3)*v^2 := by
    have he : 3*L/(D^2*r)*(K/r*v)^2 = 3*L*K^2/(D^2*r^3)*v^2 := by field_simp
    rw [he]
    calc 3*L*K^2/(D^2*r^3)*v^2 = 3*(L*K^2/(D^2*r^3)*v^2) := by ring
      _ ≤ 4*(L*K^2/(D^2*r^3)*v^2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have he : L/(D^2*r)*(D^2*p^2) = L/r*p^2 := by field_simp
  rw [he] at hscale
  have hsum : L/(D^2*r)*(3*(A^2 + δ^2*t^2 + (K/r*v)^2)) =
      (3*L/(D^2*r))*A^2+(3*L*δ^2/(D^2*r))*t^2+3*L/(D^2*r)*(K/r*v)^2 := by ring
  rw [hsum] at hscale
  linarith

/-- The parts of a gradient along a unit vector `n` and orthogonal to it. The part along `n` is a
vector of `H`. -/
lemma radial_tangential_split {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ι → ℝ) (hn : ∑ i,n i^2 = 1) (g : ι → H) :
    let p := ∑ i,n i • g i
    let t := fun i => g i - n i • p
    (∑ i,n i • t i) = (0:H) ∧ (∑ i, ‖g i‖^2) = ‖p‖^2 + ∑ i, ‖t i‖^2 := by
  dsimp only
  let p := ∑ i,n i • g i
  let t := fun i => g i-n i • p
  have ht : (∑ i,n i • t i) = (0:H) := by
    simp only [t,smul_sub,Finset.sum_sub_distrib,smul_smul,← Finset.sum_smul,← sq,hn,one_smul,p,sub_self]
  refine ⟨ht,?_⟩
  have hg : ∀ i, g i = n i • p+t i := fun i => by dsimp [t]; module
  calc (∑ i, ‖g i‖^2) = ∑ i, (n i^2*‖p‖^2 + 2*n i*⟪p,t i⟫_ℝ + ‖t i‖^2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hg i,norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left]
        ring
    _ = ‖p‖^2 + ∑ i,‖t i‖^2 := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hn,one_mul]
        have hcross : ∑ i, 2*n i*⟪p,t i⟫_ℝ = 0 := by
          rw [show (∑ i, 2*n i*⟪p,t i⟫_ℝ) = 2*⟪p,∑ i,n i • t i⟫_ℝ by
            rw [inner_sum,Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]; ring, ht,inner_zero_right,mul_zero]
        rw [hcross,add_zero]

end MolecularGround
