module

public import MolecularGround.Analysis.ContinuumHardyCancellation
public import MolecularGround.Analysis.ContinuumPhysicalContourCoefficients

/-! Weak H¹ reduced radial derivative norm identity in physical Cartesian
measure. Exact cancellation is supplied by the regularized Hardy-field
identity; no smooth or compact support hypothesis remains. -/

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def continuumWeakRadialJet (g : Fin 3 → R3 → F) (x : R3) : F :=
  ∑ i : Fin 3,(continuumDirection x i) • g i x

def continuumWeakReducedRadialJet (u : R3→F) (g : Fin 3→R3→F) (x : R3) : F :=
  ‖x‖⁻¹ • u x + continuumWeakRadialJet g x

theorem continuumWeakRadialJet_memLp {u : R3→F} {g : Fin 3→R3→F}
    (h : HasH1Gradient u g) : MemLp (continuumWeakRadialJet g) 2 volume := by
  unfold continuumWeakRadialJet
  apply memLp_finsetSum
  intro i hi
  have hdir : Measurable (fun x : R3 => continuumDirection x i) := by
    unfold continuumDirection
    fun_prop
  have hbound : ∀ x : R3, |continuumDirection x i|≤1 :=
    fun x => by simpa [Complex.norm_real,Real.norm_eq_abs] using continuumDirection_coord_norm_le x i
  exact memLp_smul_of_bounded hdir.aestronglyMeasurable hbound (h.memLp_gradient i)

theorem continuumWeakReducedRadialJet_memLp {u : R3→F} {g : Fin 3→R3→F}
    (h : HasH1Gradient u g) : MemLp (continuumWeakReducedRadialJet u g) 2 volume := by
  have hA : MemLp (fun x => ‖x‖⁻¹ • u x) 2 volume := by
    simpa [ContinuousLinearMap.id_apply,id] using (h.hardy isRelative_id (0:R3)).1
  exact hA.add (continuumWeakRadialJet_memLp h)

theorem continuumWeakRadialJet_cross (u : R3→F) (g : Fin 3→R3→F) (x : R3) :
    inner ℝ (continuumWeakRadialJet g x) (‖x‖⁻¹ • u x) =
      ∑ i : Fin 3,x i*(‖x‖^2)⁻¹*inner ℝ (g i x) (u x) := by
  unfold continuumWeakRadialJet continuumDirection
  rw [real_inner_smul_right,sum_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_smul_left]
  simp only [PiLp.smul_apply,smul_eq_mul,inv_pow]
  ring

/-- Integrated kinetic cancellation for arbitrary weak H¹ functions. -/
theorem continuumWeakReducedRadialJet_normSq {u : R3→F} {g : Fin 3→R3→F}
    (h : HasH1Gradient u g) :
    (∫ x,‖continuumWeakReducedRadialJet u g x‖^2) =
      ∫ x,‖continuumWeakRadialJet g x‖^2 := by
  let a : R3→F := fun x => ‖x‖⁻¹ • u x
  let b := continuumWeakRadialJet g
  have ha : MemLp a 2 volume := by
    simpa [a,ContinuousLinearMap.id_apply,id] using (h.hardy isRelative_id (0:R3)).1
  have hb : MemLp b 2 volume := continuumWeakRadialJet_memLp h
  have ha2 := ha.integrable_norm_pow two_ne_zero
  have hb2 := hb.integrable_norm_pow two_ne_zero
  have hab := integrable_inner_of_memLp hb ha
  have hcross := continuumHardyCancellation h
  have hEqA : (∫ x,‖a x‖^2)=∫ x,(‖x‖^2)⁻¹*‖u x‖^2 := by
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [a]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (norm_nonneg x)),mul_pow,inv_pow]
  have hEqB : (∫ x,∑ i : Fin 3, -(2*(x i*(‖x‖^2)⁻¹*inner ℝ (g i x) (u x))))=
      -2*(∫ x,inner ℝ (b x) (a x)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [show inner ℝ (b x) (a x)=_ from continuumWeakRadialJet_cross u g x]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [← hEqA,hEqB] at hcross
  change (∫ x,‖a x+b x‖^2)=∫ x,‖b x‖^2
  simp_rw [norm_add_sq_real]
  have hInner (x : R3) : inner ℝ (a x) (b x)=inner ℝ (b x) (a x) := real_inner_comm _ _
  simp only [hInner]
  have hc2 : Integrable (fun x => 2*inner ℝ (b x) (a x)) := hab.const_mul 2
  have hs2 : Integrable (fun x => ‖a x‖^2+2*inner ℝ (b x) (a x)) := ha2.add hc2
  rw [integral_add hs2 hb2,integral_add ha2 hc2,integral_const_mul]
  linarith

end MolecularGround
