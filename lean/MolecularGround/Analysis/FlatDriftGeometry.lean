module

public import MolecularGround.Analysis.FlatCoefficientGeometry

/-!
# The first-order term along the radius

The derivative along the gradient of the weight, compared with the derivative along the radius.
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

lemma flat_gradient_cauchy (a : ι → ℝ) (t : ι → H) :
    ‖∑ i,a i • t i‖ ≤ √(∑ i,a i^2)*√(∑ i,‖t i‖^2) := by
  apply (norm_sum_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs]
  have h := Real.sum_mul_le_sqrt_mul_sqrt (s := Finset.univ) (f := fun i => |a i|) (g := fun i => ‖t i‖)
  simpa only [sq_abs] using h

lemma flat_drift_bound {D B sigma R : ℝ} (hD : 0 < D) (hB : 0 ≤ B)
    (hs : 0 ≤ sigma) (hR : 0 < R)
    {η : E → ℝ} (hη : IsFlatAngularWeight η) {x : E} (hx : R ≤ ‖x‖)
    {C₁ K : ℝ} (hC₁ : 0 ≤ C₁) (h1 : ‖∇ η x‖ ≤ C₁/‖x‖)
    (hK : 0 ≤ K) (hLap : |Δ (flatExponent D B sigma R η) x| ≤ 2*K/‖x‖)
    (v : E → H) (g : ι → E → H) :
    let n := fun i : ι => x i/‖x‖
    let p := ∑ i,n i • g i x
    let t := fun i => g i x-n i • p
    D*‖p‖ ≤ ‖drift (flatExponent D B sigma R η) v g x‖ +
      (sigma*C₁)*√(∑ i,‖t i‖^2)+K/‖x‖*‖v x‖ := by
  dsimp only
  let r := ‖x‖
  let N := sigma*R
  let s := flatSpeed D B N R r
  let n := fun i : ι => x i/r
  let p := ∑ i,n i • g i x
  let t := fun i => g i x-n i • p
  let a := ∇ η x
  let F := flatExponent D B sigma R η
  have hr : 0 < r := hR.trans_le hx
  have hx0 := norm_pos_iff.1 hr
  have hN : 0 ≤ N := mul_nonneg hs hR.le
  have hsD : D ≤ s := by unfold s flatSpeed flatB flatTau; exact le_add_of_nonneg_right (by positivity)
  have hp : ∀ i, g i x = n i • p+t i := fun i => by dsimp [t]; module
  have haN : ∑ i,a i*n i = 0 := by
    have hh := flat_angular_gradient_orthogonal hη hx0
    rw [real_inner_comm,PiLp.inner_apply] at hh
    have he : (∑ i,a i*n i) = (∑ i,x i*a i)/r := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by dsimp [n]; ring
    rw [he]
    change (∑ i,x i*a i)/r = 0
    have hzero : (∑ i,x i*a i)=0 := by simpa [a,real_inner_comm,Real.inner_apply] using hh
    rw [hzero,zero_div]
  have hang : (∑ i,a i • g i x) = ∑ i,a i • t i := by
    conv_lhs => enter [2,i]; rw [hp i]
    simp only [smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul,haN,zero_smul,zero_add]
  have hF (i : ι) : partialDeriv i F x = s*n i - N*a i := by
    rw [← gradient_apply,flat_gradient_expand hR hη hx0]
    change (s/r)*x i-N*a i = _
    dsimp only [n]
    ring
  have hd : drift F v g x = s • p-N • (∑ i,a i • t i)+(1/2*Δ F x) • v x := by
    unfold drift
    simp only [hF,sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hang,p]
  have hd' : s • p = drift F v g x + N • (∑ i,a i • t i) - (1/2*Δ F x) • v x := by rw [hd]; module
  have hc := flat_gradient_cauchy (fun i => a i) t
  have he : √(∑ i,a i^2) = ‖a‖ := by
    rw [← Real.sqrt_sq (norm_nonneg a)]
    congr 1
    simpa [Real.norm_eq_abs,sq_abs] using (EuclideanSpace.norm_sq_eq a).symm
  rw [he] at hc
  have hNgrad : N*‖a‖ ≤ sigma*C₁ := by
    calc _ ≤ N*(C₁/r) := mul_le_mul_of_nonneg_left h1 hN
      _ = sigma*C₁*(R/r) := by dsimp [N]; ring
      _ ≤ _ := by have hh := (div_le_one hr).2 hx; simpa using mul_le_mul_of_nonneg_left hh (mul_nonneg hs hC₁)
  have hterm : ‖N • (∑ i,a i • t i)‖ ≤ sigma*C₁*√(∑ i,‖t i‖^2) := by
    rw [norm_smul,Real.norm_of_nonneg hN]
    calc _ ≤ N*(‖a‖*√(∑ i,‖t i‖^2)) := mul_le_mul_of_nonneg_left hc hN
      _ = (N*‖a‖)*√(∑ i,‖t i‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hNgrad (Real.sqrt_nonneg _)
  have hL : ‖(1/2*Δ F x) • v x‖ ≤ K/r*‖v x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h := mul_le_mul_of_nonneg_left hLap (by norm_num : (0:ℝ) ≤ 1/2)
    convert h using 1 <;> ring
  have hnorm := (norm_sub_le (drift F v g x + N • (∑ i,a i • t i)) ((1/2*Δ F x) • v x)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  rw [← hd',norm_smul,Real.norm_of_nonneg (hD.le.trans hsD)] at hnorm
  exact (mul_le_mul_of_nonneg_right hsD (norm_nonneg _)).trans (hnorm.trans (add_le_add (add_le_add le_rfl hterm) hL))

end MolecularGround

