module

public import MolecularGround.Analysis.ContinuumContourPointwise

@[expose] public noncomputable section
namespace MolecularGround

theorem continuumCoercivityScalarClose {c C D X S L : ℝ}
    (hc : 0<c) (hC : 0≤C) (hD : 0≤D)
    (hX : 0≤X) (hS : 0≤S) (hL : 0≤L)
    (h : c*X^2≤C*X*S+D*L^2) :
    X≤(C/c+Real.sqrt (2*D/c))*(S+L) := by
  have hA : C*X*S≤c/2*X^2+C^2/(2*c)*S^2 := by
    apply le_of_mul_le_mul_left _ hc
    have he : c*(c/2*X^2+C^2/(2*c)*S^2)=c^2/2*X^2+C^2/2*S^2 := by field_simp
    rw [he]
    nlinarith [sq_nonneg (c*X-C*S)]
  have hB : c/2*X^2≤C^2/(2*c)*S^2+D*L^2 := by linarith
  have hD2 : 0≤2*D/c := by positivity
  have hC2 : 0≤C/c := by positivity
  let B := Real.sqrt (2*D/c)
  have hB0 : 0≤B := Real.sqrt_nonneg _
  have hB2 : B^2=2*D/c := Real.sq_sqrt hD2
  have hSquare : X^2≤(C/c*S+B*L)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0<c/2)
    have he : c/2*(C/c*S+B*L)^2 =
      C^2/(2*c)*S^2+D*L^2+C*S*B*L := by
      rw [add_pow_two,mul_pow,mul_pow,hB2]
      field_simp
      ring
    rw [he]
    exact hB.trans (le_add_of_nonneg_right (by positivity))
  have hX' := le_of_sq_le_sq hSquare (by positivity : 0≤C/c*S+B*L)
  apply hX'.trans
  change C/c*S+B*L≤(C/c+B)*(S+L)
  nlinarith [mul_nonneg hC2 hL,mul_nonneg hB0 hS]

end MolecularGround
