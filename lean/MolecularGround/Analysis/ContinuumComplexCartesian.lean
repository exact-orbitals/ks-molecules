module

public import MolecularGround.Analysis.ContinuumContourScalars

/-! The Coulomb potential of the nuclei on the exterior, as a holomorphic function of three complex
coordinates. The square of the distance is a polynomial in them, and not the Hermitian norm. -/

open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

abbrev ContinuumComplexR3 := EuclideanSpace ℂ (Fin 3)

def continuumRealEmbed (x : R3) : ContinuumComplexR3 := WithLp.toLp 2 (fun i => (x i:ℂ))

def continuumComplexDot (z w : ContinuumComplexR3) : ℂ := ∑ i : Fin 3, z i*w i

theorem continuumRealEmbed_norm (x : R3) : ‖continuumRealEmbed x‖=‖x‖ := by
  have h : ‖continuumRealEmbed x‖^2=‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [continuumRealEmbed,Complex.norm_real]
  nlinarith [norm_nonneg x,norm_nonneg (continuumRealEmbed x)]

theorem continuumComplexDot_bound (z w : ContinuumComplexR3) :
    ‖continuumComplexDot z w‖≤‖z‖*‖w‖ := by
  unfold continuumComplexDot
  have h0 := norm_sum_le (s:=Finset.univ) (f:=fun i : Fin 3 => z i*w i)
  simp only [norm_mul] at h0
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun i => ‖z i‖) (fun i => ‖w i‖)
  rw [← EuclideanSpace.norm_sq_eq,← EuclideanSpace.norm_sq_eq] at h1
  have hn : 0 ≤ ∑ i : Fin 3, ‖z i‖*‖w i‖ := Finset.sum_nonneg (fun i _ => by positivity)
  have h2 : (∑ i : Fin 3, ‖z i‖*‖w i‖) ≤ ‖z‖*‖w‖ := by
    nlinarith [norm_nonneg z,norm_nonneg w,mul_nonneg (norm_nonneg z) (norm_nonneg w)]
  exact h0.trans h2

theorem continuumComplexDot_real_self (x : R3) :
    continuumComplexDot (continuumRealEmbed x) (continuumRealEmbed x) = (‖x‖^2:ℝ) := by
  unfold continuumComplexDot continuumRealEmbed
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  simp only [WithLp.ofLp_toLp,Real.norm_eq_abs]
  rw [← Complex.ofReal_mul,← Complex.ofReal_pow]
  congr 1
  rw [← pow_two,sq_abs]

/-- The normalized squared-distance perturbation, centered at the real y₀.
The complex dilation phase is pulled out exactly. -/
def continuumCartesianDisplacement (R y₀ : R3) (α : ℝ) (z : ContinuumComplexR3) : ℂ :=
  (continuumComplexDot z z - (‖y₀‖^2:ℝ) -
    2*Complex.exp (-(α:ℂ)*Complex.I)*continuumComplexDot z (continuumRealEmbed R) +
    Complex.exp (-(2*α:ℂ)*Complex.I)*(‖R‖^2:ℝ))/(‖y₀‖^2:ℝ)

/-- The local joint Cartesian Coulomb branch around y₀. -/
def continuumCartesianInverseDistance (R y₀ : R3) (α : ℝ) (z : ContinuumComplexR3) : ℂ :=
  (Complex.exp ((α:ℂ)*Complex.I)*(‖y₀‖:ℂ))⁻¹ *
    continuumReciprocalSqrt (continuumCartesianDisplacement R y₀ α z)

/-- Quantitative bound of the normalized squared-distance perturbation on the
complex ball of radius |y₀|/16, assuming |y₀|≥4|R|+1. -/
theorem continuumCartesianDisplacement_bound (R y₀ : R3) (α : ℝ) (z : ContinuumComplexR3)
    (hR : 4*‖R‖+1 ≤ ‖y₀‖)
    (hz : ‖z-continuumRealEmbed y₀‖ ≤ ‖y₀‖/16) :
    ‖continuumCartesianDisplacement R y₀ α z‖ ≤ 3/4 := by
  let r := ‖y₀‖
  let y := continuumRealEmbed y₀
  have hr : 0 < r := by dsimp [r]; linarith [norm_nonneg R]
  have hy : ‖y‖=r := continuumRealEmbed_norm y₀
  have hz' : ‖z‖≤17*r/16 := by
    have h := norm_sub_le z y
    have hh := norm_add_le (z-y) y
    rw [sub_add_cancel,hy] at hh
    change ‖z-y‖≤r/16 at hz
    linarith
  have hR' : ‖R‖≤r/4 := by dsimp [r]; linarith
  have heq : continuumComplexDot z z - (‖y₀‖^2:ℝ) =
      continuumComplexDot (z-y) z + continuumComplexDot y (z-y) := by
    rw [← continuumComplexDot_real_self y₀]
    change continuumComplexDot z z-continuumComplexDot y y=_
    unfold continuumComplexDot
    simp only [PiLp.sub_apply,sub_mul,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  have hquad : ‖continuumComplexDot z z - (‖y₀‖^2:ℝ)‖≤(33:ℝ)/256*r^2 := by
    rw [heq]
    have h1 := continuumComplexDot_bound (z-y) z
    have h2 := continuumComplexDot_bound y (z-y)
    have h1' := mul_le_mul hz hz' (norm_nonneg z) (by positivity)
    have h2' := mul_le_mul_of_nonneg_left hz (norm_nonneg y)
    have h := norm_add_le (continuumComplexDot (z-y) z) (continuumComplexDot y (z-y))
    rw [hy] at h2 h2'
    nlinarith
  have hlin : ‖continuumComplexDot z (continuumRealEmbed R)‖ ≤ 17*r^2/64 := by
    have h := continuumComplexDot_bound z (continuumRealEmbed R)
    rw [continuumRealEmbed_norm] at h
    have h' := mul_le_mul hz' hR' (norm_nonneg R) (by positivity)
    nlinarith
  have hR2 : ‖R‖^2≤r^2/16 := by
    have h := pow_le_pow_left₀ (norm_nonneg R) hR' 2
    nlinarith
  unfold continuumCartesianDisplacement
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  have hrot (a : ℝ) : ‖Complex.exp (-(a:ℂ)*Complex.I)‖=1 := by
    simp [Complex.norm_exp,Complex.mul_re]
  have hlin' : ‖2 * Complex.exp (-(α:ℂ)*Complex.I) * continuumComplexDot z (continuumRealEmbed R)‖ ≤
      34*r^2/64 := by
    rw [norm_mul,norm_mul,hrot,mul_one]
    norm_num
    linarith
  have hquad' : ‖Complex.exp (-(2*α:ℂ)*Complex.I)*(‖R‖^2:ℝ)‖≤r^2/16 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    have h : ‖Complex.exp (-(2*α:ℂ)*Complex.I)‖=1 := by
      simp [Complex.norm_exp,Complex.mul_re]
    rw [h,one_mul]
    exact hR2
  apply (div_le_iff₀ (sq_pos_of_pos hr)).2
  have h := norm_add_le
    (continuumComplexDot z z-(‖y₀‖^2:ℝ)-2*Complex.exp (-(α:ℂ)*Complex.I)*
      continuumComplexDot z (continuumRealEmbed R))
    (Complex.exp (-(2*α:ℂ)*Complex.I)*(‖R‖^2:ℝ))
  have h' := norm_sub_le (continuumComplexDot z z-(‖y₀‖^2:ℝ))
    (2*Complex.exp (-(α:ℂ)*Complex.I)*continuumComplexDot z (continuumRealEmbed R))
  change _ ≤ (3/4:ℝ)*r^2
  nlinarith only [h,h',hquad,hlin',hquad']

private theorem continuumComplexAnalytic_sum {ι : Type*} (s : Finset ι)
    (f : ι → ContinuumComplexR3 → ℂ) (z : ContinuumComplexR3)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) : AnalyticAt ℂ (fun w => ∑ i ∈ s,f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).fun_add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem continuumComplexDot_analyticAt_self (z : ContinuumComplexR3) :
    AnalyticAt ℂ (fun w : ContinuumComplexR3 => continuumComplexDot w w) z := by
  unfold continuumComplexDot
  apply continuumComplexAnalytic_sum
  intro i hi
  exact ((EuclideanSpace.proj (𝕜:=ℂ) i).analyticAt z).fun_mul ((EuclideanSpace.proj (𝕜:=ℂ) i).analyticAt z)

theorem continuumComplexDot_analyticAt_right (w z : ContinuumComplexR3) :
    AnalyticAt ℂ (fun y : ContinuumComplexR3 => continuumComplexDot y w) z := by
  unfold continuumComplexDot
  apply continuumComplexAnalytic_sum
  intro i hi
  exact ((EuclideanSpace.proj (𝕜:=ℂ) i).analyticAt z).fun_mul analyticAt_const

theorem continuumCartesianDisplacement_analyticAt (R y₀ : R3) (α : ℝ) (z : ContinuumComplexR3)
    (hy : y₀ ≠ 0) : AnalyticAt ℂ (continuumCartesianDisplacement R y₀ α) z := by
  have h1 := continuumComplexDot_analyticAt_self z
  have h2 := continuumComplexDot_analyticAt_right (continuumRealEmbed R) z
  have hne : ((‖y₀‖^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.2 hy)
  unfold continuumCartesianDisplacement
  fun_prop

theorem continuumCartesianInverseDistance_analyticAt (R y₀ : R3) (α : ℝ) (z : ContinuumComplexR3)
    (hR : 4*‖R‖+1 ≤ ‖y₀‖)
    (hz : ‖z-continuumRealEmbed y₀‖ ≤ ‖y₀‖/16) :
    AnalyticAt ℂ (continuumCartesianInverseDistance R y₀ α) z := by
  have hy : y₀ ≠ 0 := by intro h; rw [h,norm_zero] at hR; linarith [norm_nonneg R]
  have h := continuumCartesianDisplacement_bound R y₀ α z hR hz
  have hRe : 0 < (1+continuumCartesianDisplacement R y₀ α z).re := by
    rw [Complex.add_re,Complex.one_re]
    have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
    linarith
  have hslit : 1+continuumCartesianDisplacement R y₀ α z ∈ Complex.slitPlane := Or.inl hRe
  have ha := continuumCartesianDisplacement_analyticAt R y₀ α z hy
  unfold continuumCartesianInverseDistance continuumReciprocalSqrt
  fun_prop (disch := exact hslit)

theorem continuumCartesianInverseDistance_bound (R y₀ : R3) (α : ℝ) (z : ContinuumComplexR3)
    (hR : 4*‖R‖+1 ≤ ‖y₀‖)
    (hz : ‖z-continuumRealEmbed y₀‖ ≤ ‖y₀‖/16) :
    ‖continuumCartesianInverseDistance R y₀ α z‖ ≤ 3/‖y₀‖ := by
  have h := continuumCartesianDisplacement_bound R y₀ α z hR hz
  have hh := continuumReciprocalSqrt_bound h
  have hrec : ‖continuumReciprocalSqrt (continuumCartesianDisplacement R y₀ α z)‖ ≤ 3 := by
    have ht := norm_sub_le (continuumReciprocalSqrt (continuumCartesianDisplacement R y₀ α z)-1) (-1)
    simp only [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_one] at ht
    linarith
  have hy : 0 < ‖y₀‖ := by linarith [norm_nonneg R]
  unfold continuumCartesianInverseDistance
  rw [norm_mul,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hy.le]
  have hrot : ‖Complex.exp ((α:ℂ)*Complex.I)‖=1 := by simp [Complex.norm_exp,Complex.mul_re]
  rw [hrot,one_mul]
  exact (mul_le_mul_of_nonneg_left hrec (inv_nonneg.2 hy.le)).trans (by rw [div_eq_mul_inv,mul_comm])

/-- Jointly analytic local molecular potential on the quantitative complex ball
used in the shared analytic elliptic regularity theorem. -/
def Molecule.continuumCartesianPotential (mol : Molecule) (y₀ : R3) (α : ℝ) (z : ContinuumComplexR3) : ℂ :=
  ∑ a, -(mol.charge a : ℂ)*continuumCartesianInverseDistance (mol.position a) y₀ α z

theorem Molecule.continuumCartesianPotential_analytic (mol : Molecule) (y₀ : R3) (α : ℝ)
    (z : ContinuumComplexR3) (hR : ∀ a,4*‖mol.position a‖+1 ≤ ‖y₀‖)
    (hz : ‖z-continuumRealEmbed y₀‖ ≤ ‖y₀‖/16) :
    AnalyticAt ℂ (mol.continuumCartesianPotential y₀ α) z := by
  unfold Molecule.continuumCartesianPotential
  apply continuumComplexAnalytic_sum
  intro i hi
  exact analyticAt_const.fun_mul (continuumCartesianInverseDistance_analyticAt _ _ _ _ (hR i) hz)

theorem Molecule.continuumCartesianPotential_bound (mol : Molecule) (y₀ : R3) (α : ℝ)
    (z : ContinuumComplexR3) (hR : ∀ a,4*‖mol.position a‖+1 ≤ ‖y₀‖)
    (hz : ‖z-continuumRealEmbed y₀‖ ≤ ‖y₀‖/16) :
    ‖mol.continuumCartesianPotential y₀ α z‖ ≤ 3*(∑ a, mol.charge a)/‖y₀‖ := by
  unfold Molecule.continuumCartesianPotential
  calc
    _ ≤ ∑ a, ‖-(mol.charge a : ℂ)*continuumCartesianInverseDistance (mol.position a) y₀ α z‖ := norm_sum_le _ _
    _ ≤ ∑ a, mol.charge a*(3/‖y₀‖) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (mol.charge_pos a).le]
      exact mul_le_mul_of_nonneg_left (continuumCartesianInverseDistance_bound _ _ _ _ (hR a) hz)
        (mol.charge_pos a).le
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem continuumComplexDot_real_inner (x R : R3) :
    continuumComplexDot (continuumRealEmbed x) (continuumRealEmbed R) =
      (inner ℝ x R : ℂ) := by
  unfold continuumComplexDot continuumRealEmbed
  rw [PiLp.inner_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  simp [Real.inner_apply, mul_comm]

theorem continuumReciprocalSqrt_scale {u : ℂ} {c : ℝ}
    (hc : 0<c) (hu : 1+u ≠ 0) :
    continuumReciprocalSqrt ((c^2:ℝ)*(1+u)-1) =
      (c:ℂ)⁻¹ * continuumReciprocalSqrt u := by
  unfold continuumReciprocalSqrt
  rw [show 1+((c^2:ℝ)*(1+u)-1) = ((c^2:ℝ):ℂ)*(1+u) by ring]
  rw [Complex.log_ofReal_mul (sq_pos_of_pos hc) hu]
  rw [Real.log_pow]
  have h : -( (↑(2:ℕ) * Real.log c : ℝ) * (1/2:ℂ) + Complex.log (1+u)*(1/2:ℂ)) =
      -(Real.log c:ℂ) - Complex.log (1+u)*(1/2:ℂ) := by push_cast; ring
  push_cast at *
  rw [show -( ((2:ℂ)*↑(Real.log c)+Complex.log (1+u))*(1/2:ℂ)) =
    -(Real.log c:ℂ) + -(Complex.log (1+u)*(1/2:ℂ)) by ring]
  rw [Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hc]

theorem continuumCartesianDisplacement_real (R y₀ x : R3) (α : ℝ)
    (hy : 0<‖y₀‖) (hx : 0<‖x‖) :
    1+continuumCartesianDisplacement R y₀ α (continuumRealEmbed x) =
      (((‖x‖/‖y₀‖)^2:ℝ):ℂ) *
      (1+continuumRadialDisplacement (inner ℝ (‖x‖⁻¹ • x) R) (‖R‖^2)
        ((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))) := by
  rw [continuumCartesianDisplacement,continuumComplexDot_real_self,continuumComplexDot_real_inner]
  rw [continuumRadialDisplacement,real_inner_smul_left]
  have hn : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hm : (‖y₀‖:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have he : Complex.exp ((α:ℂ)*Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [show -(α:ℂ)*Complex.I = -((α:ℂ)*Complex.I) by ring,Complex.exp_neg]
  rw [show -(2*α:ℂ)*Complex.I = -((α:ℂ)*Complex.I)-((α:ℂ)*Complex.I) by ring,
    Complex.exp_sub,Complex.exp_neg]
  push_cast
  field_simp
  <;> ring

theorem continuumCartesianInverseDistance_real (R y₀ x : R3) (α : ℝ)
    (hy : 0<‖y₀‖) (hx : 4*‖R‖+1≤‖x‖) :
    continuumCartesianInverseDistance R y₀ α (continuumRealEmbed x) =
      continuumRadialInverseDistance (inner ℝ (‖x‖⁻¹ • x) R) (‖R‖^2)
        ((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I)) := by
  have hx' : 0<‖x‖ := by linarith [norm_nonneg R]
  let ω := ‖x‖⁻¹ • x
  let q := (‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
  have hω : ‖ω‖=1 := by
    dsimp [ω]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hx'.le),inv_mul_cancel₀ hx'.ne']
  have hq : ‖q‖=‖x‖ := by
    dsimp [q]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx'.le]
    simp [Complex.norm_exp,Complex.mul_re]
  have hinner : |inner ℝ ω R| ≤ ‖R‖ := by
    simpa [Real.norm_eq_abs,hω] using norm_inner_le_norm (𝕜:=ℝ) ω R
  have hu := (continuumRadialDisplacement_bound (norm_nonneg R) hinner
    (sq_nonneg ‖R‖) (le_refl (‖R‖^2)) (hq.symm ▸ hx)).2
  have huv : 1+continuumRadialDisplacement (inner ℝ ω R) (‖R‖^2) q ≠ 0 := by
    intro h
    have hn : continuumRadialDisplacement (inner ℝ ω R) (‖R‖^2) q = -1 := by linear_combination h
    rw [hn,norm_neg,norm_one] at hu
    norm_num at hu
  have hh := continuumCartesianDisplacement_real R y₀ x α hy hx'
  change 1+continuumCartesianDisplacement R y₀ α (continuumRealEmbed x) =
    (((‖x‖/‖y₀‖)^2:ℝ):ℂ)*(1+continuumRadialDisplacement (inner ℝ ω R) (‖R‖^2) q) at hh
  have hh' : continuumCartesianDisplacement R y₀ α (continuumRealEmbed x) =
    (((‖x‖/‖y₀‖)^2:ℝ):ℂ)*(1+continuumRadialDisplacement (inner ℝ ω R) (‖R‖^2) q)-1 := by
    linear_combination hh
  unfold continuumCartesianInverseDistance continuumRadialInverseDistance
  change _ = q⁻¹ * _
  rw [hh',continuumReciprocalSqrt_scale (div_pos hx' hy) huv]
  dsimp [q,ω]
  push_cast
  have hn : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast hx'.ne'
  have hm : (‖y₀‖:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have he : Complex.exp ((α:ℂ)*Complex.I) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  <;> ring

theorem Molecule.continuumCartesianPotential_real (mol : Molecule) (y₀ x : R3)
    (α : ℝ) (hy : 0<‖y₀‖) (hx : ∀ a,4*‖mol.position a‖+1≤‖x‖) :
    mol.continuumCartesianPotential y₀ α (continuumRealEmbed x) =
      mol.continuumRadialPotential (‖x‖⁻¹ • x)
        ((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I)) := by
  unfold Molecule.continuumCartesianPotential Molecule.continuumRadialPotential
  apply Finset.sum_congr rfl
  intro i hi
  rw [continuumCartesianInverseDistance_real _ _ _ _ hy (hx i)]

end MolecularGround
