module

public import MolecularGround.Fractional.TrimerTrialTails
public import MolecularGround.Analysis.RadialWeight

/-! Exact contraction of the derivative of the normalized trial with
the three spatial unit distance directions. -/

open MeasureTheory Filter Topology Real
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Trial

abbrev B := BridgeTrialSpace

def normalize (v : B) := ‖v‖⁻¹ • v

def b (i : Fin 3) := bridgeTrialSite (49/100) i

lemma smooth {v : B} (hv : v ≠ 0) : ContDiffAt ℝ ∞ normalize v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

lemma norm_deriv {v : B} (hv : v ≠ 0) (w : B) :
    ‖fderiv ℝ normalize v w‖^2 = (‖v‖^2 * ‖w‖^2 - ⟪v,w⟫_ℝ^2) / (‖v‖^2)^2 := by
  have hn := ((contDiffAt_norm (n := 1) ℝ hv).differentiableAt (by simp)).hasFDerivAt
  have hp := norm_ne_zero_iff.mpr hv
  have he := ((hasFDerivAt_inv (𝕜 := ℝ) hp).comp v hn).smul (hasFDerivAt_id v)
  change HasFDerivAt normalize _ v at he
  rw [he.fderiv]
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,
    id_eq,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,Function.comp_apply,fderiv_norm_apply hv]
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right]
  simp only [Real.norm_eq_abs,mul_pow,sq_abs]
  rw [real_inner_comm v w]
  field_simp
  ring

lemma contraction (u : Fin 3 → R3) (v : Fin 3 → B) :
    ∑ k, ‖∑ i, u i k • v i‖^2 =
      ∑ i, ∑ j, ⟪u i,u j⟫_ℝ * ⟪v i,v j⟫_ℝ := by
  simp only [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right]
  have h (i j : Fin 3) : ⟪u i,u j⟫_ℝ = ∑ k, u j k * u i k := by
    simp [PiLp.inner_apply,mul_comm]
  simp only [h,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

variable {D : ℝ} (g : EquilateralTrimer D) (s : ℝ)

def wt (x : R3) (i : Fin 3) := exp (s - dist x (g.position i))

def dir (x : R3) (i : Fin 3) := ‖x-g.position i‖⁻¹ • (g.position i - x)

def num (x : R3) := ∑ i, wt g s x i • b i

def coeff (x : R3) (i : Fin 3) :=
  fderiv ℝ normalize (num g s x) (wt g s x i • b i)

lemma num_eq (x : R3) : num g s x = exp s • bridgeTrialNumerator g x := by
  simp only [num,wt,b,bridgeTrialNumerator,Finset.smul_sum,smul_smul,← exp_add,sub_eq_add_neg]

lemma num_ne (x : R3) : num g s x ≠ 0 := by
  rw [num_eq]
  exact smul_ne_zero (exp_pos s).ne' (bridgeTrialNumerator_ne_zero g x)

lemma trial_eq : bridgeTrialUnit g = normalize ∘ num g s := by
  funext x
  rw [Function.comp_apply,num_eq,normalize,norm_smul,Real.norm_eq_abs,Real.abs_exp,
    mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ (exp_pos s).ne',mul_one]
  rfl

lemma norm_dir (x : R3) (i : Fin 3) (h : x ≠ g.position i) : ‖dir g x i‖ = 1 := by
  rw [dir,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    norm_sub_rev (g.position i),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

variable {x : R3}

lemma diff_wt (i : Fin 3) (hi : x ≠ g.position i) :
    DifferentiableAt ℝ (fun y => wt g s y i) x := by
  simp only [wt,dist_eq_norm]
  exact (differentiableAt_const s |>.sub
    ((differentiableAt_id.sub_const _).norm ℝ (sub_ne_zero.mpr hi))).exp

lemma partial_wt (i k : Fin 3) (hi : x ≠ g.position i) :
    partialDeriv k (fun y => wt g s y i) x = dir g x i k * wt g s x i := by
  have hn := ((contDiffAt_norm (n := 1) ℝ (sub_ne_zero.mpr hi)).differentiableAt
    (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (g.position i))
  have he := ((hasFDerivAt_const s x).sub hn).exp
  change HasFDerivAt (fun y => exp (s - ‖y - g.position i‖)) _ x at he
  simp only [wt,dist_eq_norm,partialDeriv,he.fderiv,smul_apply,
    sub_apply,zero_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,fderiv_norm_apply (sub_ne_zero.mpr hi),
    EuclideanSpace.inner_single_right,dir,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,Pi.sub_apply,Function.comp_apply,id_eq,starRingEnd_apply,star_trivial]
  ring

theorem speed (h : ∀ i, x ≠ g.position i) :
    trialSpeed g x = ∑ i, ∑ j, ⟪dir g x i,dir g x j⟫_ℝ * ⟪coeff g s x i,coeff g s x j⟫_ℝ := by
  have hi (i) : DifferentiableAt ℝ (fun y => wt g s y i • b i) x :=
    (diff_wt g s i (h i)).smul_const _
  have hd : DifferentiableAt ℝ (num g s) x := by
    unfold num
    exact DifferentiableAt.fun_sum fun i _ => hi i
  have hu := (smooth (num_ne g s x)).differentiableAt (by simp)
  rw [← contraction]
  unfold trialSpeed
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : partialDeriv k (num g s) x = ∑ i, dir g x i k • (wt g s x i • b i) := by
    unfold num
    rw [partialDeriv_sum (fun i _ => hi i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialDeriv_smul (diff_wt g s i (h i)) (differentiableAt_const _),
      partial_wt g s i k (h i),mul_smul]
    simp [partialDeriv]
  have hh : partialDeriv k (bridgeTrialUnit g) x =
      fderiv ℝ normalize (num g s x) (partialDeriv k (num g s) x) := by
    rw [trial_eq g s,partialDeriv,fderiv_comp x hu hd];rfl
  rw [hh,he,map_sum]
  simp only [map_smul,coeff]


variable (p : Equiv.Perm (Fin 3)) (l : ℝ)

def first := exp (-l) • b (p 1)
def second := exp l • b (p 2)
def peak := first p l + second p l

lemma peak_norm : ‖peak p l‖^2 = 2*(cosh (2*l) + 49/100) := by
  rw [← real_inner_self_eq_norm_sq]
  have h := p.injective.ne (show (1:Fin 3) ≠ 2 by decide)
  simp only [peak,first,second,b,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,inner_bridgeTrialSite (c := 49/100) (by norm_num) (by norm_num),
    ite_eq_left (show True from trivial),ite_eq_right h,ite_eq_right h.symm]
  have h₁ : exp (2*l) = exp l ^ 2 := by rw [two_mul,exp_add,sq]
  have h₂ : exp (-(2*l)) = exp (-l)^2 := by rw [two_mul,neg_add,exp_add,sq]
  rw [cosh_eq,h₁,h₂,exp_neg]
  field_simp
  ring

lemma peak_ne : peak p l ≠ 0 := by
  intro h
  have he := peak_norm p l
  rw [h,norm_zero] at he
  linarith [one_le_cosh (2*l)]

lemma peak_speed :
    ‖fderiv ℝ normalize (peak p l) (first p l) -
      fderiv ℝ normalize (peak p l) (second p l)‖ ^ 2 =
      (1-(49/100:ℝ)^2)/(cosh (2*l)+49/100)^2 := by
  rw [← map_sub,norm_deriv (peak_ne p l),peak_norm]
  have h := p.injective.ne (show (1:Fin 3) ≠ 2 by decide)
  have he : ‖first p l - second p l‖^2 = exp (-l)^2+exp l^2-2*(49/100) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [first,second,b,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,inner_bridgeTrialSite (c := 49/100) (by norm_num) (by norm_num),
      ite_eq_left (show True from trivial),ite_eq_right h,ite_eq_right h.symm,exp_neg]
    field_simp
    ring
  have hv : ⟪peak p l,first p l-second p l⟫_ℝ = exp (-l)^2-exp l^2 := by
    simp only [peak,first,second,b,inner_add_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,inner_bridgeTrialSite (c := 49/100) (by norm_num) (by norm_num),
      ite_eq_left (show True from trivial),ite_eq_right h,ite_eq_right h.symm]
    ring
  have hc : cosh (2*l) = (exp l^2 + exp (-l)^2)/2 := by
    rw [cosh_eq,two_mul,neg_add,exp_add,exp_add,sq,sq]
  rw [he,hv,show (2*(cosh (2*l) + 49/100))^2 = 4*(cosh (2*l)+49/100)^2 by ring,
    ← div_div]
  congr 1
  rw [hc,exp_neg]
  field_simp
  ring

end MolecularGround.Fractional.Trimer.Trial
