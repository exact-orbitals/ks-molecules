module

public import MolecularGround.Analysis.ContinuumComplexContourParameter

open Complex Set Metric
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

/-- Generic absolute bound of the exact Cartesian contour matrix. -/
theorem continuumContourDifferenceMatrix_uniform (A B V : ℂ) (r R : ℝ) (dir : R3)
    (hR : 0<R) (hr : R≤r) (hdir : ∀ i,‖(dir i:ℂ)‖≤1) (i j : ContinuumJetIndex) :
    ‖continuumContourDifferenceMatrix A B V r dir i j‖≤
      ‖A‖*(1+1/R+1/R^2)+2*‖B‖+‖V‖ := by
  have hrp := hR.trans_le hr
  have hInv : 1/r≤1/R := one_div_le_one_div_of_le hR hr
  have hInvSq : 1/r^2≤1/R^2 := one_div_le_one_div_of_le (sq_pos_of_pos hR) (by gcongr)
  have hR1 : 0≤1/R := by positivity
  have hR2 : 0≤1/R^2 := by positivity
  have hB0 := norm_nonneg B
  have hV0 := norm_nonneg V
  have hA0 := norm_nonneg A
  cases i with
  | none =>
    cases j with
    | none =>
      simp only [continuumContourDifferenceMatrix]
      have h := norm_add_le (A/(r:ℂ)^2) V
      have h1 : ‖A/(r:ℂ)^2‖=‖A‖*((r^2)⁻¹) := by rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hrp.le,div_eq_mul_inv]
      rw [h1] at h
      simp only [one_div] at hR1 hR2 ⊢
      have ht := mul_le_mul_of_nonneg_left hInvSq hA0
      simp only [one_div] at ht
      nlinarith only [h,ht,hA0,hB0,mul_nonneg hA0 hR1]
    | some j =>
      simp only [continuumContourDifferenceMatrix]
      simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hrp.le]
      have h1 : ‖A‖*‖(dir j:ℂ)‖≤‖A‖ := mul_le_of_le_one_right hA0 (hdir j)
      have h2 := div_le_div_of_nonneg_right h1 hrp.le
      rw [div_eq_mul_inv] at h2
      simp only [div_eq_mul_inv,Complex.norm_real] at h1 h2 ⊢
      have h3 := mul_le_mul_of_nonneg_left hInv hA0
      simp only [one_div] at h3 hR2
      nlinarith only [h2,h3,hA0,hB0,hV0,mul_nonneg hA0 hR2]
  | some i =>
    cases j with
    | none =>
      simp only [continuumContourDifferenceMatrix]
      simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hrp.le]
      have h1 : ‖A‖*‖(dir i:ℂ)‖≤‖A‖ := mul_le_of_le_one_right hA0 (hdir i)
      have h2 := div_le_div_of_nonneg_right h1 hrp.le
      rw [div_eq_mul_inv] at h2
      simp only [div_eq_mul_inv,Complex.norm_real] at h1 h2 ⊢
      have h3 := mul_le_mul_of_nonneg_left hInv hA0
      simp only [one_div] at h3 hR2
      nlinarith only [h2,h3,hA0,hB0,hV0,mul_nonneg hA0 hR2]
    | some j =>
      simp only [continuumContourDifferenceMatrix]
      have h := norm_add_le (A*(dir i:ℂ)*(dir j:ℂ)) (B*((if i=j then 1 else 0)-(dir i:ℂ)*(dir j:ℂ)))
      have h1 : ‖(dir i:ℂ)‖*‖(dir j:ℂ)‖≤1 := by simpa using mul_le_mul (hdir i) (hdir j) (norm_nonneg _) (by norm_num)
      have h2 : ‖A*(dir i:ℂ)*(dir j:ℂ)‖≤‖A‖ := by
        rw [mul_assoc,norm_mul,norm_mul]
        exact mul_le_of_le_one_right hA0 h1
      have h3 : ‖(if i=j then (1:ℂ) else 0)-(dir i:ℂ)*(dir j:ℂ)‖≤2 := by
        have hδ : ‖(if i=j then (1:ℂ) else 0)‖≤1 := by split <;> simp
        have h'' := norm_sub_le (if i=j then (1:ℂ) else 0) ((dir i:ℂ)*(dir j:ℂ))
        rw [norm_mul] at h''
        linarith
      have h4 : ‖B*((if i=j then 1 else 0)-(dir i:ℂ)*(dir j:ℂ))‖≤2*‖B‖ := by
        rw [norm_mul,mul_comm 2]
        exact mul_le_mul_of_nonneg_left h3 hB0
      nlinarith [mul_nonneg hA0 hR1,mul_nonneg hA0 hR2]

/-- Uniform bounded raw coefficients for complex t in the same local disk.
The estimate is independent of physical radius and direction. -/
theorem Molecule.continuumComplexContourRaw_uniform (mol : Molecule) (θ τ : ℝ→ℂ) (E : ℂ)
    (R U m P : ℝ) (hR : 0<R) (hm : 0 < m) (hP : 0≤P) (hU : 0 < U)
    (x : R3) (hx : R≤‖x‖)
    (hQ : ∀ a,4*‖mol.position a‖+1≤‖continuumComplexContourQ ‖x‖ (θ ‖x‖)‖)
    (hQreal : ∀ a,4*‖mol.position a‖+1≤‖x‖)
    (hqn : m*‖x‖≤‖continuumComplexContourQ ‖x‖ (θ ‖x‖)‖)
    (hpn : U≤‖continuumComplexContourQP (θ ‖x‖) (τ ‖x‖)‖)
    (hpB : ‖continuumComplexContourQP (θ ‖x‖) (τ ‖x‖)‖≤P)
    (i j : ContinuumJetIndex) :
    let Z := ∑ a,mol.charge a
    let N := ∑ a,6*mol.charge a*‖mol.position a‖
    ‖mol.continuumComplexContourRaw θ τ E i j x‖≤
      (1/(2*U)+1/2)*(1+1/R+1/R^2)+2*(P/(2*m^2)+1/2)+
        P*(Z/(m*R)+N/(m*R)^2+‖E‖)+(Z/R+N/R^2+‖E‖) := by
  intro Z N
  let r := ‖x‖
  let q := continuumComplexContourQ r (θ r)
  let p := continuumComplexContourQP (θ r) (τ r)
  let d := continuumDirection x
  have hr := hR.trans_le hx
  have hxn : x≠0 := norm_pos_iff.1 hr
  have hdir := continuumDirection_norm x hxn
  have hqpos : 0<‖q‖ := (mul_pos hm hr).trans_le hqn
  have hppos : 0<‖p‖ := hU.trans_le hpn
  have hZ : 0≤Z := Finset.sum_nonneg fun a _ => (mol.charge_pos a).le
  have hN : 0≤N := Finset.sum_nonneg fun a _ => by have h := (mol.charge_pos a).le; positivity
  have hrad : ‖1/(2*p)-(1/2:ℂ)‖≤1/(2*U)+1/2 := by
    have h := norm_sub_le (1/(2*p)) (1/2:ℂ)
    have h' := one_div_le_one_div_of_le (by positivity : 0<2*U) (mul_le_mul_of_nonneg_left hpn (by norm_num))
    have he : ‖(1:ℂ)/(2*p)‖=1/(2*‖p‖) := by rw [norm_div,norm_one,norm_mul];norm_num
    have he' : ‖(1/2:ℂ)‖=1/2 := by norm_num
    rw [he,he'] at h
    exact h.trans (add_le_add_left h' _)
  have hang : ‖p*(r:ℂ)^2/(2*q^2)-(1/2:ℂ)‖≤P/(2*m^2)+1/2 := by
    have h := norm_sub_le (p*(r:ℂ)^2/(2*q^2)) (1/2:ℂ)
    norm_num [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le] at h
    have hp1 : ‖p‖*r^2/(2*‖q‖^2)≤P/(2*m^2) := by
      have hsq := pow_le_pow_left₀ (mul_nonneg hm.le hr.le) hqn 2
      apply (div_le_div_iff₀ (by positivity : 0<2*‖q‖^2) (by positivity : 0<2*m^2)).2
      have h₁ := mul_le_mul_of_nonneg_right hpB (show 0≤r^2*(2*m^2) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hsq (show 0≤2*P by positivity)
      rw [mul_pow] at h₂
      nlinarith only [h₁,h₂]
    linarith
  have hVq := mol.continuumRadialPotential_norm_bound d hdir q hqpos hQ
  have hVr := mol.continuumRadialPotential_norm_bound d hdir (r:ℂ) (by rw [Complex.norm_real,Real.norm_of_nonneg hr.le];exact hr)
    (fun a => by rw [Complex.norm_real,Real.norm_of_nonneg hr.le];exact hQreal a)
  have hqR : m*R≤‖q‖ := (mul_le_mul_of_nonneg_left hx hm.le).trans hqn
  have hVq' : ‖mol.continuumRadialPotential d q‖≤Z/(m*R)+N/(m*R)^2 := hVq.trans (by
    gcongr <;> try positivity)
  have hVr' : ‖mol.continuumRadialPotential d (r:ℂ)‖≤Z/R+N/R^2 := hVr.trans (by
    rw [Complex.norm_real,Real.norm_of_nonneg hr.le]
    gcongr <;> try positivity)
  have hV : ‖p*(mol.continuumRadialPotential d q-E)-(mol.continuumRadialPotential d (r:ℂ)-E)‖≤
    P*(Z/(m*R)+N/(m*R)^2+‖E‖)+(Z/R+N/R^2+‖E‖) := by
    have h := norm_sub_le (p*(mol.continuumRadialPotential d q-E)) (mol.continuumRadialPotential d (r:ℂ)-E)
    rw [norm_mul] at h
    have h1 := (norm_sub_le (mol.continuumRadialPotential d q) E).trans (add_le_add_left hVq' _)
    have h2 := (norm_sub_le (mol.continuumRadialPotential d (r:ℂ)) E).trans (add_le_add_left hVr' _)
    exact h.trans (add_le_add (mul_le_mul hpB h1 (norm_nonneg _) hP) h2)
  unfold Molecule.continuumComplexContourRaw
  apply (continuumContourDifferenceMatrix_uniform _ _ _ r R d hR hx (continuumDirection_coord_norm_le x) i j).trans
  have ha := mul_le_mul_of_nonneg_right hrad (show 0≤1+1/R+1/R^2 by positivity)
  have hb := mul_le_mul_of_nonneg_left hang (show 0≤(2:ℝ) by norm_num)
  calc
    _ ≤ _ := add_le_add (add_le_add ha hb) hV
    _ = _ := by ring

end MolecularGround
