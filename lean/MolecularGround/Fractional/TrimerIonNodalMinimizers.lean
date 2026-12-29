module

public import MolecularGround.Fractional.TrimerIonMinimizer
public import MolecularGround.Fractional.TrimerIonPositiveImprovement
public import MolecularGround.Analysis.Modulus

/-! A scalar real ionic ground eigenfunction has one strict sign. -/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

local notation "X" => Config 2
local notation "I" => (Fin 2 × Fin 3)

def realIonicEnergy (mol : Molecule) (f : X → ℝ) (df : I → X → ℝ) : ℝ :=
  (1/2) * (∑ i, ∫ x, df i x ^ 2) + ∫ x, mol.coulombEnergy x * f x ^ 2

theorem realIonicEnergy_eq {mol : Molecule} {f : X → ℝ} {df : I → X → ℝ}
    (hf : HasH1Gradient f df) :
    energyForm mol (fun x => (f x : ℂ)) (fun i x => (df i x : ℂ)) = realIonicEnergy mol f df := by
  have h := (hf.clm Complex.ofRealCLM).energyForm_eq mol
  simpa only [Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,realIonicEnergy] using h

private theorem realIonicFloor {mol : Molecule} {ion : State mol 2} (hi : ion.IsGround)
    {f : X → ℝ} {df : I → X → ℝ} (hf : HasH1Gradient f df) :
    ion.energy * (∫ x, f x^2) ≤ realIonicEnergy mol f df := by
  have h := scalarIonicForm_groundFloor hi (hf.clm Complex.ofRealCLM)
  simp only [Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,realIonicEnergy_eq hf] at h
  exact h

private theorem realIonicEigenEnergy {mol : Molecule} {E : ℝ} {f : X → ℝ} {df : I → X → ℝ}
    (hf : HasH2Laplacian f df (fun x => (2*(mol.coulombEnergy x-E))*f x)) :
    realIonicEnergy mol f df = E * ∫ x, f x^2 := by
  let h := hf.hasH1Gradient
  have hD := hf.integral_inner_gradient h
  simp only [Real.inner_apply, ← sq] at hD
  have hP := (h.clm Complex.ofRealCLM).integrable_coulomb mol
  simp only [Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hP
  have hF : Integrable (fun x => f x^2) := by
    simpa only [Real.norm_eq_abs,sq_abs] using h.integrable_sq
  have hL :
      (∫ x, (2*(mol.coulombEnergy x-E))*f x*f x) =
        2*((∫ x, mol.coulombEnergy x*f x^2) - E*∫ x, f x^2) := by
    rw [← integral_const_mul E, ← integral_sub hP (hF.const_mul E), ← integral_const_mul]
    apply integral_congr_ae (.of_forall fun x => ?_)
    ring
  rw [hL] at hD
  unfold realIonicEnergy
  linarith only [hD]

private theorem realIonicMinimizer_pos {mol : Molecule} {ion : State mol 2} (hi : ion.IsGround)
    {f : X → ℝ} {df : I → X → ℝ} (hf : HasH1Gradient f df)
    (hf₀ : ∀ᵐ x, 0 ≤ f x) (hfE : realIonicEnergy mol f df = ion.energy * ∫ x, f x^2)
    (hN : ¬ f =ᵐ[volume] 0) : ∀ᵐ x, 0 < f x := by
  have hF := hf.clm Complex.ofRealCLM
  have hE : energyForm mol (fun x => (f x : ℂ)) (fun i x => (df i x : ℂ)) =
      ion.energy * ∫ x, ‖(f x : ℂ)‖^2 := by
    rw [realIonicEnergy_eq hf, hfE]
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  obtain ⟨G,hG⟩ := scalarIonicMinimizer_hasH2 hi hF hE
  have hH : HasH2Laplacian f (fun i x => (G i x).re)
      (fun x => (2*(mol.coulombEnergy x-ion.energy))*f x) := by
    simpa only [IsH2Solution, Complex.reCLM_apply, Complex.real_smul, Complex.mul_re,
      Complex.ofRealCLM_apply,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero] using
      (show HasH2Laplacian _ _ _ from hG).clm Complex.reCLM
  have hV : LocallyIntegrable (fun x => 2*(mol.coulombEnergy x-ion.energy)) volume :=
    ((coulombEnergy_locallyIntegrable mol 2).sub (locallyIntegrable_const ion.energy)).smul (2:ℝ)
  exact ae_pos_of_nonnegative_solution hH hV hf₀ hN

/-- A real two-electron Coulomb ground eigenfunction either vanishes or
has a strict sign almost everywhere. -/
theorem realIonicGround_sign {mol : Molecule} {ion : State mol 2} (hi : ion.IsGround)
    {f : X → ℝ} {df : I → X → ℝ}
    (hf : HasH2Laplacian f df (fun x => (2*(mol.coulombEnergy x-ion.energy))*f x)) :
    (f =ᵐ[volume] 0) ∨ (∀ᵐ x, 0 < f x) ∨ (∀ᵐ x, f x < 0) := by
  let h := hf.hasH1Gradient
  let p := fun x => (1/2:ℝ) * (|f x|+f x)
  let m := fun x => (1/2:ℝ) * (|f x|-f x)
  let a := fun i x => ‖f x‖⁻¹ * ⟪f x,df i x⟫_ℝ
  let dp := fun i x => (1/2:ℝ) * (a i x+df i x)
  let dm := fun i x => (1/2:ℝ) * (a i x-df i x)
  have hp : HasH1Gradient p dp := by
    simpa only [p,dp,a,Real.norm_eq_abs,smul_eq_mul] using (h.norm.add h).const_smul (1/2:ℝ)
  have hm : HasH1Gradient m dm := by
    simpa only [m,dm,a,Real.norm_eq_abs,smul_eq_mul] using (h.norm.sub h).const_smul (1/2:ℝ)
  have hnorm (x : X) : p x^2 + m x^2 = f x^2 := by
    dsimp only [p,m]
    nlinarith only [sq_abs (f x)]
  have hzero (x : X) : p x * m x = 0 := by
    dsimp only [p,m]
    nlinarith only [sq_abs (f x)]
  have ha (i : I) (x : X) : (a i x)^2 ≤ (df i x)^2 := by
    by_cases hz : f x = 0
    · simp [a,hz,sq_nonneg]
    have h1 : |a i x| ≤ |df i x| := by
      dsimp only [a]
      rw [abs_mul,Real.inner_apply,abs_mul,abs_inv,Real.norm_eq_abs,abs_abs,
        ← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr hz),one_mul]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hg (i : I) (x : X) : (dp i x)^2 + (dm i x)^2 ≤ (df i x)^2 := by
    dsimp only [dp,dm]
    nlinarith only [ha i x]
  have hp₀ : ∀ᵐ x, 0 ≤ p x := .of_forall fun x => by
    dsimp [p]
    linarith only [neg_abs_le (f x)]
  have hm₀ : ∀ᵐ x, 0 ≤ m x := .of_forall fun x => by
    dsimp [m]
    linarith only [le_abs_self (f x)]
  have hs {w : X → ℝ} {dw : I → X → ℝ} (hw : HasH1Gradient w dw) :
      Integrable (fun x => w x^2) ∧ (∀ i, Integrable fun x => dw i x^2) ∧
      Integrable (fun x => mol.coulombEnergy x * w x^2) := by
    refine ⟨?_,fun i => ?_,?_⟩
    · simpa only [Real.norm_eq_abs,sq_abs] using hw.integrable_sq
    · simpa only [Real.norm_eq_abs,sq_abs] using hw.integrable_gradient_sq i
    · simpa only [Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
        (hw.clm Complex.ofRealCLM).integrable_coulomb mol
  obtain ⟨hpI,hpG,hpV⟩ := hs hp
  obtain ⟨hmI,hmG,hmV⟩ := hs hm
  obtain ⟨hfI,hfG,hfV⟩ := hs h
  have hGI (i : I) : (∫ x, dp i x^2) + (∫ x, dm i x^2) ≤ ∫ x, df i x^2 := by
    rw [← integral_add (hpG i) (hmG i)]
    exact integral_mono ((hpG i).add (hmG i)) (hfG i) (hg i)
  have hGsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hGI i
  rw [Finset.sum_add_distrib] at hGsum
  have hVsum : (∫ x, mol.coulombEnergy x * p x^2) + (∫ x, mol.coulombEnergy x * m x^2) =
      ∫ x, mol.coulombEnergy x * f x^2 := by
    rw [← integral_add hpV hmV]
    apply integral_congr_ae (.of_forall fun x => ?_)
    rw [← mul_add,hnorm]
  have hMass : (∫ x, p x^2) + (∫ x, m x^2) = ∫ x, f x^2 := by
    rw [← integral_add hpI hmI]
    exact integral_congr_ae (.of_forall hnorm)
  have hE := realIonicEigenEnergy hf
  have hEE : realIonicEnergy mol p dp + realIonicEnergy mol m dm ≤
      ion.energy * ((∫ x, p x^2) + ∫ x, m x^2) := by
    rw [hMass,← hE]
    unfold realIonicEnergy
    linarith only [hGsum,hVsum]
  have hpE : realIonicEnergy mol p dp = ion.energy * ∫ x, p x^2 := by
    nlinarith only [realIonicFloor hi hp,realIonicFloor hi hm,hEE]
  have hmE : realIonicEnergy mol m dm = ion.energy * ∫ x, m x^2 := by
    nlinarith only [realIonicFloor hi hp,realIonicFloor hi hm,hEE]
  by_cases hpz : p =ᵐ[volume] 0
  · by_cases hmz : m =ᵐ[volume] 0
    · left
      filter_upwards [hpz,hmz] with x hp0 hm0
      change f x = 0
      dsimp [p,m] at hp0 hm0
      linarith
    · right
      right
      filter_upwards [hpz,realIonicMinimizer_pos hi hm hm₀ hmE hmz] with x hp0 hmpos
      dsimp [p,m] at hp0 hmpos
      linarith
  · have hpos := realIonicMinimizer_pos hi hp hp₀ hpE hpz
    have hmz : m =ᵐ[volume] 0 := hpos.mono fun x hx =>
      (mul_eq_zero.mp (hzero x)).resolve_left hx.ne'
    right
    left
    filter_upwards [hpos,hmz] with x hx hy
    dsimp [p,m] at hx hy
    linarith

end MolecularGround.Fractional.ReciprocalCrossing
