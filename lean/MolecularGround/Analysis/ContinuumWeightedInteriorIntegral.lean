module

public import MolecularGround.Analysis.ContinuumWeightedInteriorForm
public import MolecularGround.Analysis.ContinuumCoulombInteriorLoss

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumInteriorKineticLower_integrable
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u)) (c : ℝ) (v : H) :
    Integrable (continuumInteriorKineticLower J c v) := by
  let g := fun i : Fin 3 => fun x => J (some i) v x
  let f := fun x => J none v x
  have h : HasH1Gradient f g := hG v
  have hD := (continuumWeakReducedRadialJet_memLp h).integrable_norm_pow two_ne_zero
  have hR := (continuumWeakRadialJet_memLp h).integrable_norm_pow two_ne_zero
  have hS : Integrable (fun x => ∑ i : Fin 3,‖g i x‖^2) :=
    integrable_finsetSum _ fun i _ => (h.memLp_gradient i).integrable_norm_pow two_ne_zero
  apply ((hD.const_mul (c/4)).add ((hS.sub hR).const_mul (c/2))).congr
  filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
  have hx0 : x≠0 := by simpa using hx
  have hr : ‖x‖≠0 := norm_ne_zero_iff.2 hx0
  have hD' : continuumWeightedReducedDerivative 1 ‖x‖ 0 (continuumDirection x) (fun i => J i v x)=
      continuumWeakReducedRadialJet f g x := by
    unfold continuumWeightedReducedDerivative continuumWeakReducedRadialJet continuumWeakRadialJet
    simp [f,g,Complex.real_smul,div_eq_mul_inv,mul_comm]
  have hA : continuumWeightedAngularSq ‖x‖ 1 (continuumDirection x) (fun i => J i v x)/(2*‖x‖^2)=
      ((∑ i : Fin 3,‖g i x‖^2)-‖continuumWeakRadialJet g x‖^2)/2 := by
    unfold continuumWeightedAngularSq continuumWeakRadialJet
    simp only [one_pow,mul_one,Complex.real_smul]
    change ‖x‖^2*((∑ i : Fin 3,‖g i x‖^2)-‖∑ i : Fin 3,(continuumDirection x i:ℂ)*g i x‖^2)/(2*‖x‖^2)=_
    field_simp
  unfold continuumInteriorKineticLower
  dsimp only
  rw [hD',hA]
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

theorem continuumPotential_nonneg (mol : Molecule) (x : R3) : 0 ≤ mol.potential x := by
  unfold Molecule.potential
  exact Finset.sum_nonneg fun a _ => div_nonneg (mol.charge_pos a).le dist_nonneg

theorem continuumPhysicalCoulomb_integrable
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hW : ∀ v,W v=ᵐ[volume] fun x => mol.potential x • J none v x) (v : H) :
    Integrable (fun x => mol.potential x*‖J none v x‖^2) := by
  apply (L2.integrable_inner (𝕜:=ℂ) (J none v) (W v)).re.congr
  filter_upwards [hW v] with x hx
  rw [hx,Complex.real_smul]
  change (inner ℂ (J none v x) ((mol.potential x:ℂ) • J none v x)).re=_
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re,← Complex.ofReal_pow]

/-- Integrate the inner weak density lower bound, including the
nuclear attraction loss localized precisely on the real ball. -/
theorem continuumWeightedInterior_integral_of_pointwise
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hW : ∀ v,W v=ᵐ[volume] fun x => mol.potential x • J none v x)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (θ τ μ β : ℝ→ℝ) (E : ℂ) (R L c M C : ℝ) (hRL : R≤L) (v : H)
    (hD : Integrable (continuumWeightedPhysicalDensity J mol R θ τ μ β E v))
    (hP : ∀ x : R3, x≠0 → ‖x‖<L →
      continuumInteriorKineticLower J c v x-
      (M^2/(4*c)+C+if ‖x‖<R then |mol.potential x| else 0)*‖J none v x‖^2≤
      (continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re) :
    (∫ x in ball (0:R3) L, continuumInteriorKineticLower J c v x)-
      (M^2/(4*c)+C)*‖continuumBallMultiplier L (J none v)‖^2-
      (∫ x in ball (0:R3) R,mol.potential x*‖J none v x‖^2) ≤
      (∫ x in ball (0:R3) L, continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re := by
  let U := ball (0:R3) L
  let a : R3→ℝ := fun x => continuumInteriorKineticLower J c v x
  let b : R3→ℝ := fun x => (M^2/(4*c)+C)*‖J none v x‖^2
  let p : R3→ℝ := fun x => mol.potential x*‖J none v x‖^2
  let q := (ball (0:R3) R).indicator p
  have ha : Integrable a := continuumInteriorKineticLower_integrable J hG c v
  have hb : Integrable b := ((Lp.memLp (J none v)).integrable_norm_pow two_ne_zero).const_mul _
  have hp : Integrable p := continuumPhysicalCoulomb_integrable J W mol hW v
  have hq : Integrable q := hp.indicator measurableSet_ball
  have hI : IntegrableOn (fun x => a x-b x-q x) U := ((ha.sub hb).sub hq).integrableOn
  have hRI : IntegrableOn (fun x => (continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re) U := hD.re.integrableOn
  have hA : (fun x => a x-b x-q x) ≤ᵐ[volume.restrict U] (fun x => (continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re) := by
    have hn0 : ∀ᵐ x : R3 ∂volume, x≠0 := by
      filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
      simpa using hx
    have hn : ∀ᵐ x ∂volume.restrict U, x≠0 := ae_mono Measure.restrict_le_self hn0
    filter_upwards [ae_restrict_mem measurableSet_ball,hn] with x hx hx0
    have hxL : ‖x‖<L := by simpa [U,mem_ball,dist_zero_right] using hx
    have h := hP x hx0 hxL
    rw [abs_of_nonneg (continuumPotential_nonneg mol x)] at h
    unfold a b q p
    by_cases hR : ‖x‖<R
    · have hh : x∈ball (0:R3) R := by simpa [mem_ball,dist_zero_right] using hR
      rw [Set.indicator_of_mem hh]
      rw [if_pos hR] at h
      linarith
    · have hh : x∉ball (0:R3) R := by simpa [mem_ball,dist_zero_right] using hR
      rw [Set.indicator_of_notMem hh]
      rw [if_neg hR] at h
      linarith
  have h := integral_mono_ae hI hRI hA
  have hSplit : (∫ x in U, a x-b x-q x)=(∫ x in U,a x)-(∫ x in U,b x)-(∫ x in U,q x) := by
    calc
      _ = (∫ x in U,a x-b x)-(∫ x in U,q x) := integral_sub ((ha.sub hb).integrableOn) hq.integrableOn
      _ = _ := by
        have he := integral_sub (μ:=volume.restrict U) ha.integrableOn hb.integrableOn
        exact congrArg (fun z => z-(∫ x in U,q x)) he
  have hB : (∫ x in U,b x)=(M^2/(4*c)+C)*‖continuumBallMultiplier L (J none v)‖^2 := by
    unfold b U
    rw [integral_const_mul,continuumBallMultiplier_normSq]
  have hQ : (∫ x in U,q x) = ∫ x in ball (0:R3) R,p x := by
    unfold q U
    rw [integral_indicator measurableSet_ball,Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr (ball_subset_ball hRL)]
  have hRe : (∫ x in U,(continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re)=
      (∫ x in U,continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re :=
    integral_re (μ:=volume.restrict U) hD.integrableOn
  rw [hSplit,hB,hQ,hRe] at h
  exact h

end MolecularGround

