module

public import MolecularGround.Analysis.ContinuumWeightedPrincipalIdentity
public import MolecularGround.Analysis.ContinuumInteriorCoercivity

@[expose] public noncomputable section
namespace MolecularGround

/-- Before the constant exterior phase is reached, the exact weighted
kinetic density keeps the variable rotation phase and its derivative. -/
def continuumInteriorWeightedKinetic (β τ θp βp r a₂ : ℝ) (V D : ℂ) : ℂ :=
  Complex.exp (((-β:ℝ):ℂ)*Complex.I)/(2*(1+Complex.I*(τ:ℂ)))*
    continuumWeightedRadialProduct 0 θp βp V D+
  Complex.exp (((-β:ℝ):ℂ)*Complex.I)*(1+Complex.I*(τ:ℂ))*(a₂/(2*r^2):ℝ)

theorem continuumInteriorWeightedKinetic_lower {c M β τ θp βp r a₂ : ℝ} (V D : ℂ)
    (hc : 0<c) (hr : 0<r) (ha : 0≤a₂)
    (hM : |θp|+|βp|≤M)
    (hrad : c≤(Complex.exp (((-β:ℝ):ℂ)*Complex.I)*(1+Complex.I*(τ:ℂ))⁻¹).re)
    (hang : c≤(Complex.exp (((-β:ℝ):ℂ)*Complex.I)*(1+Complex.I*(τ:ℂ))).re) :
    (c/4)*‖D‖^2+c*(a₂/(2*r^2))-(M^2/(4*c))*‖V‖^2≤
      (continuumInteriorWeightedKinetic β τ θp βp r a₂ V D).re := by
  let b := Complex.exp (((-β:ℝ):ℂ)*Complex.I)
  let s : ℂ := 1+Complex.I*(τ:ℂ)
  let err := (b/(2*s))*(continuumWeightedRadialProduct 0 θp βp V D-star D*D)
  have he := continuumWeightedRadialCoefficient_error 0 θp βp τ β V D
  change ‖err‖≤_ at he
  simp at he
  have he' : -(M*‖V‖*‖D‖/2)≤err.re := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (norm_nonneg V)) (norm_nonneg D)
    have h2 := (abs_le.mp (Complex.abs_re_le_norm err)).1
    linarith
  have hstar : star D*D=((‖D‖^2:ℝ):ℂ) := by
    rw [mul_comm]
    change D*(starRingEnd ℂ) D=_
    rw [Complex.mul_conj,← Complex.sq_norm]
  have hsplit : continuumInteriorWeightedKinetic β τ θp βp r a₂ V D =
      (b*s⁻¹)*((‖D‖^2/2:ℝ):ℂ)+(b*s)*((a₂/(2*r^2):ℝ):ℂ)+err := by
    change (b/(2*s))*continuumWeightedRadialProduct 0 θp βp V D+(b*s)*((a₂/(2*r^2):ℝ):ℂ)=_
    unfold err
    rw [hstar]
    push_cast
    ring
  rw [hsplit,Complex.add_re,Complex.add_re]
  have hrad' := mul_le_mul_of_nonneg_right hrad (show 0≤‖D‖^2/2 by positivity)
  have hang' := mul_le_mul_of_nonneg_right hang (show 0≤a₂/(2*r^2) by positivity)
  have hy : M*‖V‖*‖D‖/2≤c/4*‖D‖^2+(M^2/(4*c))*‖V‖^2 := by
    apply (le_of_mul_le_mul_left _ hc)
    have heq : c*(c/4*‖D‖^2+(M^2/(4*c))*‖V‖^2) = (c^2/4)*‖D‖^2+(M^2/4)*‖V‖^2 := by field_simp
    rw [heq]
    nlinarith [sq_nonneg (c*‖D‖-M*‖V‖)]
  have hreal (z : ℂ) (a : ℝ) : (z*(a:ℂ)).re=z.re*a := by simp [Complex.mul_re]
  rw [hreal,hreal]
  nlinarith only [hrad',hang',he',hy]

/-- The two inner regions of the admissible contour have a common positive
kinetic coefficient even while the testing phase changes. -/
theorem continuumInteriorKinetic_coefficients {T η β τ c : ℝ}
    (hT : 0≤T) (hη : 0≤η) (hc₁ : c≤1/2) (hcT : c≤1/(1+T^2)) (hc₂ : c≤Real.sin (2*η))
    (hProfile : (β=0 ∧ |τ|≤T) ∨ (τ=0 ∧ -Real.pi/2+2*η≤β ∧ β≤0)) :
    c≤(Complex.exp (((-β:ℝ):ℂ)*Complex.I)*(1+Complex.I*(τ:ℂ))⁻¹).re ∧
    c≤(Complex.exp (((-β:ℝ):ℂ)*Complex.I)*(1+Complex.I*(τ:ℂ))).re := by
  rcases hProfile with ⟨rfl,ht⟩|⟨rfl,hb,hb'⟩
  · have hsq : τ^2≤T^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg τ) ht 2
    have he : ((1+Complex.I*(τ:ℂ))⁻¹).re=1/(1+τ^2) := by
      rw [Complex.inv_re]
      simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
      ring
    have hr : c≤((1+Complex.I*(τ:ℂ))⁻¹).re := by
      rw [he]
      exact hcT.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    exact ⟨by simpa using hr,by simp [Complex.mul_re];linarith⟩
  · have h := continuumInteriorKinetic_phase hη hb hb'
    exact ⟨by simpa using hc₂.trans h,by simpa using hc₂.trans h⟩

end MolecularGround
