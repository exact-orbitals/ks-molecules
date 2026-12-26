module

public import MolecularGround.Analysis.ContinuumWeakRadialKinetic
public import MolecularGround.Analysis.ContinuumComplexSobolevProduct

/-! Polarize the exact weak radial kinetic norm identity to its bilinear and
complex sesquilinear form, as required for the physical contour operator. -/

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

section RealHilbert
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem continuumWeakRadialJet_add (g h : Fin 3→R3→F) (x : R3) :
    continuumWeakRadialJet (fun i x => g i x+h i x) x =
      continuumWeakRadialJet g x+continuumWeakRadialJet h x := by
  unfold continuumWeakRadialJet
  simp [smul_add,Finset.sum_add_distrib]

theorem continuumWeakReducedRadialJet_add (u v : R3→F) (g h : Fin 3→R3→F) (x : R3) :
    continuumWeakReducedRadialJet (fun x => u x+v x) (fun i x=>g i x+h i x) x =
      continuumWeakReducedRadialJet u g x+continuumWeakReducedRadialJet v h x := by
  unfold continuumWeakReducedRadialJet
  rw [continuumWeakRadialJet_add,smul_add]
  abel

private theorem continuumIntegralNorm_add {a b : R3→F}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    (∫ x,‖a x+b x‖^2) =
      (∫ x,‖a x‖^2)+2*(∫ x,inner ℝ (a x) (b x))+(∫ x,‖b x‖^2) := by
  have h1 := ha.integrable_norm_pow two_ne_zero
  have h2 := hb.integrable_norm_pow two_ne_zero
  have h3 : Integrable (fun x => 2*inner ℝ (a x) (b x)) :=
    (integrable_inner_of_memLp ha hb).const_mul 2
  have h4 : Integrable (fun x => ‖a x‖^2+2*inner ℝ (a x) (b x)) := h1.add h3
  simp_rw [norm_add_sq_real]
  rw [integral_add h4 h2,integral_add h1 h3,integral_const_mul]

theorem continuumWeakReducedRadialJet_realPairing {u v : R3→F} {g h : Fin 3→R3→F}
    (hu : HasH1Gradient u g) (hv : HasH1Gradient v h) :
    (∫ x,inner ℝ (continuumWeakReducedRadialJet u g x) (continuumWeakReducedRadialJet v h x)) =
      ∫ x,inner ℝ (continuumWeakRadialJet g x) (continuumWeakRadialJet h x) := by
  have hUV := continuumWeakReducedRadialJet_normSq (hu.add hv)
  simp_rw [continuumWeakReducedRadialJet_add,continuumWeakRadialJet_add] at hUV
  rw [continuumIntegralNorm_add (continuumWeakReducedRadialJet_memLp hu) (continuumWeakReducedRadialJet_memLp hv),
    continuumIntegralNorm_add (continuumWeakRadialJet_memLp hu) (continuumWeakRadialJet_memLp hv)] at hUV
  rw [continuumWeakReducedRadialJet_normSq hu,continuumWeakReducedRadialJet_normSq hv] at hUV
  linarith

end RealHilbert

theorem continuumWeakRadialJet_complex_smul (g : Fin 3→R3→ℂ) (c : ℂ) (x : R3) :
    continuumWeakRadialJet (fun i x => c • g i x) x = c • continuumWeakRadialJet g x := by
  unfold continuumWeakRadialJet
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact smul_comm _ _ _

theorem continuumWeakReducedRadialJet_complex_smul (u : R3→ℂ) (g : Fin 3→R3→ℂ)
    (c : ℂ) (x : R3) :
    continuumWeakReducedRadialJet (fun x => c • u x) (fun i x => c • g i x) x =
      c • continuumWeakReducedRadialJet u g x := by
  unfold continuumWeakReducedRadialJet
  rw [continuumWeakRadialJet_complex_smul,smul_comm (‖x‖⁻¹) c,smul_add]

private theorem continuumComplex_inner_integrable {a b : R3→ℂ}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    Integrable (fun x => inner ℂ (a x) (b x)) := by
  apply (L2.integrable_inner (𝕜:=ℂ) (ha.toLp a) (hb.toLp b)).congr
  filter_upwards [ha.coeFn_toLp,hb.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem continuumWeakReducedRadialJet_pairing {u v : R3→ℂ} {g h : Fin 3→R3→ℂ}
    (hu : HasH1Gradient u g) (hv : HasH1Gradient v h) :
    (∫ x,inner ℂ (continuumWeakReducedRadialJet u g x) (continuumWeakReducedRadialJet v h x)) =
      ∫ x,inner ℂ (continuumWeakRadialJet g x) (continuumWeakRadialJet h x) := by
  have hr := continuumWeakReducedRadialJet_realPairing hu hv
  have hi := continuumWeakReducedRadialJet_realPairing (hu.const_complex_smul Complex.I) hv
  simp_rw [continuumWeakReducedRadialJet_complex_smul,continuumWeakRadialJet_complex_smul] at hi
  have hInt1 : Integrable (fun x => inner ℂ (continuumWeakReducedRadialJet u g x) (continuumWeakReducedRadialJet v h x)) :=
    continuumComplex_inner_integrable (continuumWeakReducedRadialJet_memLp hu) (continuumWeakReducedRadialJet_memLp hv)
  have hInt2 : Integrable (fun x => inner ℂ (continuumWeakRadialJet g x) (continuumWeakRadialJet h x)) :=
    continuumComplex_inner_integrable (continuumWeakRadialJet_memLp hu) (continuumWeakRadialJet_memLp hv)
  apply Complex.ext
  · have h1 := integral_re hInt1
    have h2 := integral_re hInt2
    change (∫ x,(inner ℂ (continuumWeakReducedRadialJet u g x) (continuumWeakReducedRadialJet v h x)).re) = _ at h1
    change (∫ x,(inner ℂ (continuumWeakRadialJet g x) (continuumWeakRadialJet h x)).re) = _ at h2
    change _ = (∫ x,inner ℂ (continuumWeakReducedRadialJet u g x) (continuumWeakReducedRadialJet v h x)).re at h1
    change _ = (∫ x,inner ℂ (continuumWeakRadialJet g x) (continuumWeakRadialJet h x)).re at h2
    rw [← h1,← h2]
    change (∫ x,RCLike.re (inner ℂ (continuumWeakReducedRadialJet u g x) (continuumWeakReducedRadialJet v h x))) =
      ∫ x,RCLike.re (inner ℂ (continuumWeakRadialJet g x) (continuumWeakRadialJet h x))
    simpa only [real_inner_eq_re_inner] using hr
  · have h1 := integral_im hInt1
    have h2 := integral_im hInt2
    change (∫ x,(inner ℂ (continuumWeakReducedRadialJet u g x) (continuumWeakReducedRadialJet v h x)).im) = _ at h1
    change (∫ x,(inner ℂ (continuumWeakRadialJet g x) (continuumWeakRadialJet h x)).im) = _ at h2
    change _ = (∫ x,inner ℂ (continuumWeakReducedRadialJet u g x) (continuumWeakReducedRadialJet v h x)).im at h1
    change _ = (∫ x,inner ℂ (continuumWeakRadialJet g x) (continuumWeakRadialJet h x)).im at h2
    rw [← h1,← h2]
    simpa [real_inner_eq_re_inner,inner_smul_left,Complex.mul_re,sub_eq_add_neg,add_comm] using hi

end MolecularGround
