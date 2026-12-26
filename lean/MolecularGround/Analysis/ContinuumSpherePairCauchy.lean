module
public import MolecularGround.Analysis.ContinuumSphereFluxPairing
open MeasureTheory
open scoped InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem continuumSpherePair_add_left (f g h : ContinuumSphere → H)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    continuumSpherePair (fun dir=>f dir+g dir) h=continuumSpherePair f h+continuumSpherePair g h := by
  rw [continuumSpherePair_symm,continuumSpherePair_add_right h f g hh hf hg,
      continuumSpherePair_symm h f,continuumSpherePair_symm h g]

theorem continuumSpherePair_quadratic (f g : ContinuumSphere → H)
    (hf : Continuous f) (hg : Continuous g) (a : ℝ) :
    continuumSpherePair (fun dir=>f dir+a • g dir) (fun dir=>f dir+a • g dir) =
      continuumSpherePair f f+2*a*continuumSpherePair f g+a^2*continuumSpherePair g g := by
  have ha : Continuous (fun dir : ContinuumSphere=>a • g dir) := hg.const_smul a
  have hfa : Continuous (fun dir=>f dir+a • g dir) := hf.add ha
  rw [continuumSpherePair_add_left f _ _ hf ha hfa,
      continuumSpherePair_add_right f _ _ hf hf ha,
      continuumSpherePair_add_right (fun dir=>a • g dir) f _ ha hf ha]
  simp only [continuumSpherePair_smul_left,continuumSpherePair_smul_right,continuumSpherePair_symm g f]
  ring

theorem continuumSpherePair_cauchy (f g : ContinuumSphere → H) (hf : Continuous f) (hg : Continuous g) :
    |continuumSpherePair f g| ≤ Real.sqrt (continuumSpherePair f f)*Real.sqrt (continuumSpherePair g g) := by
  let A := continuumSpherePair f f
  let B := continuumSpherePair g g
  let D := continuumSpherePair f g
  have hA : 0 ≤ A := continuumSpherePair_self_nonneg f
  have hB : 0 ≤ B := continuumSpherePair_self_nonneg g
  have hpos (a : ℝ) : 0 ≤ A+2*a*D+a^2*B := by
    rw [←continuumSpherePair_quadratic f g hf hg a]
    exact continuumSpherePair_self_nonneg _
  have hsq : D^2 ≤ A*B := by
    by_cases hb : B=0
    · have hd : D=0 := by
        by_contra hne
        have h := hpos (-(A+1)/(2*D))
        rw [hb,mul_zero,add_zero] at h
        have he : 2*(-(A+1)/(2*D))*D=-(A+1) := by field_simp [hne]
        rw [he] at h
        linarith
      simp [hd,hb]
    · have hb' : 0 < B := lt_of_le_of_ne hB (Ne.symm hb)
      have h := mul_le_mul_of_nonneg_right (hpos (-D/B)) hb'.le
      have he : (A+2*(-D/B)*D+(-D/B)^2*B)*B=A*B-D^2 := by field_simp [hb];ring
      rw [zero_mul,he] at h
      linarith
  change |D|≤Real.sqrt A*Real.sqrt B
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
  exact hsq

end MolecularGround
