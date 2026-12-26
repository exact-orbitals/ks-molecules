module

public import MolecularGround.Analysis.FlatRadialGeometry

/-!
# Bounds for the derivatives of the weight

The exponent `D r + B log (r / R) - σ R ((R / r)^{1/4} + η)` has bounded derivatives of the orders
one to four for `r ≥ R`, with bounds that do not depend on the large numbers `B` and `R`.
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround
variable {ι : Type*} [Fintype ι]

lemma flatNormPower_smooth (a : ℝ) : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ ι => ‖x‖^a) {0}ᶜ := by
  intro x hx
  exact ((Real.contDiffAt_rpow_const_of_ne (p := a) (norm_ne_zero_iff.2 hx)).comp x (contDiffAt_norm ℝ hx)).contDiffWithinAt

lemma flatNormPower_bound (a : ℝ) (j : ℕ) (hj : j ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ ι, x ≠ 0 → ‖iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ ι => ‖y‖^a) x‖ ≤ C*‖x‖^(a-(j:ℝ)) := by
  exact exists_norm_iteratedFDeriv_le (d := a) (c := fun _ => 0) (flatNormPower_smooth a)
    (fun t ht x _ => by simp [norm_smul,Real.norm_of_nonneg ht.le,Real.mul_rpow ht.le (norm_nonneg _)]) hj

lemma flatLogNorm_bound (j : ℕ) (hj : j ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ ι, x ≠ 0 → ‖iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ ι => Real.log ‖y‖) x‖ ≤ C*‖x‖^(-(j:ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_log_norm_le (EuclideanSpace ℝ ι) j
  exact ⟨C, hC, fun x hx => by simpa only [zero_sub] using h hj x hx⟩

/-- The exponent away from zero as a sum of terms with bounds for their derivatives. -/
lemma flatExponent_decompose {η : EuclideanSpace ℝ ι → ℝ} {D B sigma R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    flatExponent D B sigma R η x = D*‖x‖+B*Real.log ‖x‖-(sigma*R*R^(1/4:ℝ))*‖x‖^(-(1/4:ℝ))-(sigma*R)*η x-B*Real.log R := by
  unfold flatExponent
  rw [Real.log_div (norm_ne_zero_iff.2 hx) hR.ne',Real.div_rpow hR.le (norm_nonneg _),Real.rpow_neg (norm_nonneg _)]
  ring

lemma flatExponent_smooth {η : EuclideanSpace ℝ ι → ℝ} (hη : IsFlatAngularWeight η)
    {D B sigma R : ℝ} (hR : 0 < R) : ContDiffOn ℝ ∞ (flatExponent D B sigma R η) {0}ᶜ := by
  have h : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ ι => D*‖x‖+B*Real.log ‖x‖-(sigma*R*R^(1/4:ℝ))*‖x‖^(-(1/4:ℝ))-(sigma*R)*η x-B*Real.log R) {0}ᶜ :=
    ((((contDiffOn_const.mul contDiffOn_norm).add (contDiffOn_const.mul contDiffOn_log_norm)).sub
      (contDiffOn_const.mul (flatNormPower_smooth (-(1/4:ℝ))))).sub (contDiffOn_const.mul hη.smooth)).sub contDiffOn_const
  exact h.congr (fun x hx => flatExponent_decompose hR hx)

/-- The derivatives of the exponent. The bound is small if `D = 0`, `B/R` and `sigma` are small. -/
lemma flatExponent_derivative_le {η : EuclideanSpace ℝ ι → ℝ} (hη : IsFlatAngularWeight η)
    (j : ℕ) (hj : j ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (D B sigma R : ℝ), 0 ≤ B → 0 ≤ sigma → 0 < R → ∀ x : EuclideanSpace ℝ ι, R ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (flatExponent D B sigma R η) x‖ ≤
        C*(|D|+B/R+sigma)*‖x‖^(1-(j:ℝ)) := by
  obtain ⟨C₁,hC₁,h1⟩ := flatNormPower_bound (ι := ι) 1 j hj
  obtain ⟨C₂,hC₂,h2⟩ := flatLogNorm_bound (ι := ι) j hj
  obtain ⟨C₃,hC₃,h3⟩ := flatNormPower_bound (ι := ι) (-(1/4:ℝ)) j hj
  obtain ⟨C₄,hC₄,h4⟩ := flatAngular_derivative_bound hη j hj
  refine ⟨C₁+C₂+C₃+C₄,by positivity,?_⟩
  intro D B sigma R hB hs hR x hx
  let r := ‖x‖
  have hr : 0 < r := hR.trans_le hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 hr
  have hN : 0 ≤ sigma*R := mul_nonneg hs hR.le
  have hNr : sigma*R ≤ sigma*r := mul_le_mul_of_nonneg_left hx hs
  have hBr : B ≤ B/R*r := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hR]
    exact mul_le_mul_of_nonneg_left hx hB
  let f₁ : EuclideanSpace ℝ ι → ℝ := D • fun y => ‖y‖
  let f₂ : EuclideanSpace ℝ ι → ℝ := B • fun y => Real.log ‖y‖
  let f₃ : EuclideanSpace ℝ ι → ℝ := (-(sigma*R*R^(1/4:ℝ))) • fun y => ‖y‖^(-(1/4:ℝ))
  let f₄ : EuclideanSpace ℝ ι → ℝ := (-(sigma*R)) • η
  let f₅ : EuclideanSpace ℝ ι → ℝ := fun _ => -(B*Real.log R)
  have hloc : flatExponent D B sigma R η =ᶠ[𝓝 x] (f₁+f₂+f₃+f₄+f₅) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy
    rw [flatExponent_decompose hR hy]
    simp only [f₁,f₂,f₃,f₄,f₅,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hnh := isOpen_compl_singleton.mem_nhds hx0
  have s1 : ContDiffAt ℝ j (fun y : EuclideanSpace ℝ ι => ‖y‖) x := (contDiffOn_norm.contDiffAt hnh).of_le (by exact_mod_cast le_top)
  have s2 : ContDiffAt ℝ j (fun y : EuclideanSpace ℝ ι => Real.log ‖y‖) x := (contDiffOn_log_norm.contDiffAt hnh).of_le (by exact_mod_cast le_top)
  have s3 : ContDiffAt ℝ j (fun y : EuclideanSpace ℝ ι => ‖y‖^(-(1/4:ℝ))) x := ((flatNormPower_smooth _).contDiffAt hnh).of_le (by exact_mod_cast le_top)
  have s4 : ContDiffAt ℝ j η x := (hη.smooth.contDiffAt hnh).of_le (by exact_mod_cast le_top)
  have t1 : ContDiffAt ℝ j (D • fun y : EuclideanSpace ℝ ι => ‖y‖) x := contDiffAt_const.smul s1
  have t2 : ContDiffAt ℝ j (B • fun y : EuclideanSpace ℝ ι => Real.log ‖y‖) x := contDiffAt_const.smul s2
  have t3 : ContDiffAt ℝ j ((-(sigma*R*R^(1/4:ℝ))) • fun y : EuclideanSpace ℝ ι => ‖y‖^(-(1/4:ℝ))) x := contDiffAt_const.smul s3
  have t4 : ContDiffAt ℝ j ((-(sigma*R)) • η) x := contDiffAt_const.smul s4
  have he1 : iteratedFDeriv ℝ j (f₁+f₂+f₃+f₄+f₅) x = iteratedFDeriv ℝ j (f₁+f₂+f₃+f₄) x + iteratedFDeriv ℝ j f₅ x :=
    iteratedFDeriv_add_apply (((t1.add t2).add t3).add t4) contDiffAt_const
  have he2 : iteratedFDeriv ℝ j (f₁+f₂+f₃+f₄) x = iteratedFDeriv ℝ j (f₁+f₂+f₃) x + iteratedFDeriv ℝ j f₄ x :=
    iteratedFDeriv_add_apply ((t1.add t2).add t3) t4
  have he3 : iteratedFDeriv ℝ j (f₁+f₂+f₃) x = iteratedFDeriv ℝ j (f₁+f₂) x + iteratedFDeriv ℝ j f₃ x :=
    iteratedFDeriv_add_apply (t1.add t2) t3
  have he4 : iteratedFDeriv ℝ j (f₁+f₂) x = iteratedFDeriv ℝ j f₁ x + iteratedFDeriv ℝ j f₂ x :=
    iteratedFDeriv_add_apply t1 t2
  rw [(hloc.iteratedFDeriv ℝ j).self_of_nhds,he1,he2,he3,he4]
  dsimp only [f₁,f₂,f₃,f₄,f₅]
  rw [iteratedFDeriv_const_of_ne hj,Pi.zero_apply,add_zero,
    iteratedFDeriv_const_smul_apply s1,iteratedFDeriv_const_smul_apply s2,iteratedFDeriv_const_smul_apply s3,iteratedFDeriv_const_smul_apply s4]
  have h11 := h1 x hx0
  simp only [Real.rpow_one] at h11
  have h21 : B*(C₂*r^(-(j:ℝ))) ≤ B/R*(C₂*r^(1-(j:ℝ))) := by
    rw [show 1-(j:ℝ) = 1+(-(j:ℝ)) by ring,Real.rpow_add hr,Real.rpow_one]
    have hh := mul_le_mul_of_nonneg_right hBr (by positivity : 0 ≤ C₂*r^(-(j:ℝ)))
    linarith
  have h31 : sigma*R*R^(1/4:ℝ)*(C₃*r^(-(1/4:ℝ)-(j:ℝ))) ≤ sigma*(C₃*r^(1-(j:ℝ))) := by
    rw [show -(1/4:ℝ)-(j:ℝ) = -(1/4:ℝ)+(-(j:ℝ)) by ring, Real.rpow_add hr,show 1-(j:ℝ)=1+(-(j:ℝ)) by ring,Real.rpow_add hr,Real.rpow_one]
    have hpow := flatTau_le_one hR hx
    unfold flatTau at hpow
    rw [Real.div_rpow hR.le hr.le] at hpow
    have hpow' : R^(1/4:ℝ)*r^(-(1/4:ℝ)) ≤ 1 := by rw [Real.rpow_neg hr.le,← div_eq_mul_inv]; exact hpow
    have hh := mul_le_mul_of_nonneg_left hpow' hN
    have hhh := mul_le_mul_of_nonneg_right (by linarith : sigma*R*(R^(1/4:ℝ)*r^(-(1/4:ℝ))) ≤ sigma*r) (by positivity : 0 ≤ C₃*r^(-(j:ℝ)))
    convert hhh using 1 <;> ring
  have h41 : (sigma*R)*(C₄*r^(-(j:ℝ))) ≤ sigma*(C₄*r^(1-(j:ℝ))) := by
    rw [show 1-(j:ℝ)=1+(-(j:ℝ)) by ring,Real.rpow_add hr,Real.rpow_one]
    have hh := mul_le_mul_of_nonneg_right hNr (by positivity : 0 ≤ C₄*r^(-(j:ℝ)))
    linarith
  -- Triangle inequality followed by the homogeneous bounds.
  calc _ ≤ ‖D • iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ ι => ‖y‖) x‖ +
      ‖B • iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ ι => Real.log ‖y‖) x‖ +
      ‖(-(sigma*R*R^(1/4:ℝ))) • iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ ι => ‖y‖^(-(1/4:ℝ))) x‖ +
      ‖(-(sigma*R)) • iteratedFDeriv ℝ j η x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add₃_le) le_rfl)
    _ ≤ |D| * (C₁*r^(1-(j:ℝ))) + B*(C₂*r^(-(j:ℝ))) +
      (sigma*R*R^(1/4:ℝ))*(C₃*r^(-(1/4:ℝ)-(j:ℝ))) + (sigma*R)*(C₄*r^(-(j:ℝ))) := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hB,abs_neg,abs_of_nonneg hN,abs_of_nonneg (show 0 ≤ sigma*R*R^(1/4:ℝ) by positivity)]
      gcongr
      · exact h2 x hx0
      · exact h3 x hx0
      · exact h4 x hx0
    _ ≤ (C₁+C₂+C₃+C₄)*(|D|+B/R+sigma)*r^(1-(j:ℝ)) := by
      have hp : 0 ≤ r^(1-(j:ℝ)) := by positivity
      have hD := abs_nonneg D
      have hq : 0 ≤ B/R := by positivity
      have k1 : 0 ≤ (C₂+C₃+C₄)*|D| * r^(1-(j:ℝ)) := by positivity
      have k2 : 0 ≤ (C₁+C₃+C₄)*(B/R)*r^(1-(j:ℝ)) := by positivity
      have k3 : 0 ≤ (C₁+C₂)*sigma*r^(1-(j:ℝ)) := by positivity
      linarith

/-- A single derivative bound works independently of the large `B`, small
`sigma`, and large `R`, once `R ≥ B` and `sigma ≤ 1`. -/
lemma flatExponent_derivative_bound {η : EuclideanSpace ℝ ι → ℝ} (hη : IsFlatAngularWeight η)
    (D : ℝ) (j : ℕ) (hj : j ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B sigma R : ℝ), 0 ≤ B → 0 ≤ sigma → sigma ≤ 1 → 0 < R → B ≤ R →
      ∀ x : EuclideanSpace ℝ ι, R ≤ ‖x‖ →
        ‖iteratedFDeriv ℝ j (flatExponent D B sigma R η) x‖ ≤ C*‖x‖^(1-(j:ℝ)) := by
  obtain ⟨C,hC,h⟩ := flatExponent_derivative_le hη j hj
  refine ⟨C*(|D|+2),by positivity,fun B sigma R hB hs hs1 hR hBR x hx => ?_⟩
  refine (h D B sigma R hB hs hR x hx).trans ?_
  have h1 : B/R ≤ 1 := (div_le_one hR).2 hBR
  have h2 : |D|+B/R+sigma ≤ |D|+2 := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) (by positivity)

end MolecularGround

