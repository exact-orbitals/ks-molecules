module

public import MolecularGround.Fractional.TrimerTubeMinorant
public import MolecularGround.Analysis.Modulus
public import MolecularGround.Analysis.Factors

/-! Dissipation of the squared negative real part along the scalar heat flow. -/

open MeasureTheory Filter Topology Asymptotics
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Tube.Sign

def neg (a : ℝ) := 1/2 * (|a|-a)

def grad (a b : ℝ) := 1/2 * (|a|⁻¹ * (b*a) - b)

lemma neg_grad (a b : ℝ) : grad a b ^ 2 ≤ -(grad a b * b) := by
  unfold grad
  rcases lt_trichotomy a 0 with h|h|h
  · rw [abs_of_neg h,inv_neg,mul_comm b,neg_mul,← mul_assoc,inv_mul_cancel₀ h.ne]
    linarith
  · rw [h]; nlinarith [sq_nonneg b]
  · rw [abs_of_pos h,mul_comm b,← mul_assoc,inv_mul_cancel₀ h.ne']
    linarith

lemma neg_prod (a : ℝ) : neg a * a = -(neg a ^ 2) := by
  unfold neg
  rcases le_total a 0 with h|h
  · rw [abs_of_nonpos h]; ring
  · rw [abs_of_nonneg h]; ring

lemma neg_h1 {f : X → ℝ} {g : Fin 3 × Fin 3 → X → ℝ} (hf : HasH1Gradient f g) :
    HasH1Gradient (fun y => neg (f y)) (fun i y => grad (f y) (g i y)) := by
  simpa only [neg,grad,Real.norm_eq_abs,Real.inner_apply,smul_eq_mul,mul_comm] using
    (hf.norm.sub hf).const_smul (1/2)

lemma exists_sign_bound (mol : Molecule) : ∃ E : ℝ,
    ∀ (f : X → ℝ) (g : Fin 3 × Fin 3 → X → ℝ), HasH1Gradient f g →
      0 ≤ 1/2 * (∑ i, ∫ y, g i y ^ 2) + (∫ y, mol.coulombEnergy y * f y ^ 2) -
        E * ∫ y, f y ^ 2 := by
  obtain ⟨C,_,hC⟩ := exists_gradient_le_energyForm mol 3
  refine ⟨-C,fun f g h => ?_⟩
  have h1 := h.clm Complex.ofRealCLM
  have h2 := hC _ _ h1
  rw [h1.energyForm_eq] at h2
  simp only [Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h2
  have hp : 0 ≤ ∑ i, ∫ y, g i y ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  linarith

def n (u : HeatSpace) (x : X) := neg (u x).re

def cost (u : HeatSpace) := ∫ x, n u x ^ 2

lemma mem (u : HeatSpace) : MemLp (n u) 2 volume := by
  have h : MemLp (fun x => (u x).re) 2 volume := Complex.reCLM.comp_memLp' (Lp.memLp u)
  exact (h.norm.sub h).const_smul (1/2 : ℝ)

lemma sq (u : HeatSpace) : Integrable (fun x => n u x ^ 2) :=
  (memLp_two_iff_integrable_sq (mem u).aestronglyMeasurable).mp (mem u)

def pairing (u v : HeatSpace) := ∫ x, n u x * (v x).re

lemma pair_int (u v : HeatSpace) : Integrable (fun x => n u x * (v x).re) :=
  L2Limit.integrable_smul (mem u) (Complex.reCLM.comp_memLp' (Lp.memLp v))

lemma pair_eq (u v : HeatSpace) :
    pairing u v = (⟪(mem u).ofReal.toLp (fun x => (n u x : ℂ)),v⟫_ℂ).re := by
  erw [HeatResolvent.re_pair (F := (mem u).ofReal.toLp (fun x => (n u x : ℂ))) (U := v) (mem u).ofReal.coeFn_toLp .rfl]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp [real_inner_eq_re_inner ℂ,RCLike.inner_apply,mul_comm])

lemma sign_bound {mol : Molecule} {E : ℝ}
    (hE : ∀ (f : X → ℝ) (g : Fin 3 × Fin 3 → X → ℝ), HasH1Gradient f g →
      0 ≤ 1/2 * (∑ i, ∫ y, g i y ^ 2) + (∫ y, mol.coulombEnergy y * f y ^ 2) -
        E * ∫ y, f y ^ 2)
    {u V : HeatSpace} {l : X → ℂ} {du : Fin 3 × Fin 3 → X → ℂ}
    (h : HasH2Laplacian u du l) (hv : V =ᵐ[volume] mol.shifted E u l) :
    pairing u V ≤ 0 := by
  let g := fun i x => grad (u x).re (du i x).re
  have hr := h.clm Complex.reCLM
  have hn : HasH1Gradient (n u) g := neg_h1 hr.hasH1Gradient
  have hlow := hE _ _ hn
  have hgrad := hr.integral_inner_gradient hn
  simp only [Real.inner_apply,Complex.reCLM_apply] at hgrad
  simp_rw [mul_comm (Complex.re _) _] at hgrad
  have hle : ∑ i, ∫ x, g i x ^ 2 ≤ ∫ x, n u x * (l x).re := by
    rw [← neg_neg (∫ x, n u x * (l x).re),← hgrad,← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← integral_neg]
    have h1 := hn.memLp_gradient i
    exact integral_mono ((memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mp h1)
      (L2Limit.integrable_smul h1 (hr.hasH1Gradient.memLp_gradient i)).neg (fun _ => neg_grad _ _)
  have hc : Integrable (fun x => mol.coulombEnergy x * n u x^2) := by
    have hc := (hn.clm Complex.ofRealCLM).integrable_coulomb mol
    simpa only [Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hc
  have hl : Integrable (fun x => n u x * (l x).re) :=
    L2Limit.integrable_smul hn.memLp hr.memLp_laplacian
  have he : pairing u V = -(1/2:ℝ) * (∫ x, n u x * (l x).re) -
      (∫ x, mol.coulombEnergy x * n u x^2) + E * ∫ x, n u x ^ 2 := by
    erw [← integral_const_mul,← integral_const_mul E,← integral_sub (hl.const_mul _) hc,
      ← integral_add ((hl.const_mul _).sub hc) ((sq u).const_mul E)]
    apply integral_congr_ae
    filter_upwards [hv] with y hy
    simp only [Pi.sub_apply]
    rw [hy,Molecule.shifted,Complex.add_re,Complex.real_smul,Complex.real_smul,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    have hh : n u y * (u y).re = -(n u y^2) := neg_prod _
    linear_combination (mol.coulombEnergy y - E) * hh
  linarith

lemma remainder (a b : ℝ) :
    0 ≤ neg b ^ 2 - neg a ^ 2 + 2*(neg a*b-neg a*a) ∧
      neg b ^ 2 - neg a ^ 2 + 2*(neg a*b-neg a*a) ≤ (b-a)^2 := by
  unfold neg
  rcases le_total a 0 with ha|ha <;> rcases le_total b 0 with hb|hb
  · rw [abs_of_nonpos ha,abs_of_nonpos hb]; constructor <;> nlinarith [sq_nonneg (b-a)]
  · rw [abs_of_nonpos ha,abs_of_nonneg hb]; constructor <;> nlinarith
  · rw [abs_of_nonneg ha,abs_of_nonpos hb]; constructor <;> nlinarith
  · rw [abs_of_nonneg ha,abs_of_nonneg hb]; constructor <;> nlinarith [sq_nonneg (b-a)]

lemma cost_remainder (u v : HeatSpace) :
    ‖cost v - cost u + 2 * (pairing u v - pairing u u)‖ ≤ ‖v-u‖ ^ 2 := by
  unfold cost pairing
  erw [← integral_sub (sq v) (sq u),← integral_sub (pair_int u v) (pair_int u u),
    ← integral_const_mul,← integral_add ((sq v).sub (sq u))
      (((pair_int u v).sub (pair_int u u)).const_mul 2),← real_inner_self_eq_norm_sq,L2.inner_def]
  have h1 := ((sq v).sub (sq u)).add (((pair_int u v).sub (pair_int u u)).const_mul 2)
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae h1.norm (L2.integrable_inner (𝕜 := ℝ) _ _) ?_)
  filter_upwards [Lp.coeFn_sub v u] with x hx
  rw [real_inner_self_eq_norm_sq,hx,Pi.sub_apply]
  obtain ⟨hl,hr⟩ := remainder (u x).re (v x).re
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (v x - u x)) 2
  rw [sq_abs,Complex.sub_re] at h2
  exact (Real.norm_of_nonneg hl).trans_le (hr.trans h2)

lemma cost_deriv {U : ℝ → HeatSpace} {t : ℝ} {V : HeatSpace} (h : HasDerivAt U V t) :
    HasDerivAt (fun s => cost (U s)) (-2*pairing (U t) V) t := by
  let u := U t
  have hp : HasDerivAt (fun s => pairing u (U s)) (pairing u V) t := by
    simp_rw [pair_eq]
    have hi := (hasDerivAt_const t ((mem u).ofReal.toLp (fun x => (n u x : ℂ)))).inner ℂ h
    rw [inner_zero_left,add_zero] at hi
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hi
  have hd := (h.sub_const (U t)).norm_sq
  simp only [sub_self,inner_zero_left,mul_zero] at hd
  have hr : (fun s => cost (U s) - cost u + 2 * (pairing u (U s) - pairing u u)) =o[𝓝 t]
      (fun s => s-t) := by
    have ho : (fun s => ‖U s - U t‖^2) =o[𝓝 t] (fun s => s-t) := by
      simpa only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,smul_zero,sub_zero] using hd.isLittleO
    refine (IsBigO.of_bound 1 (f := fun s => cost (U s)-cost u+2*(pairing u (U s)-pairing u u))
      (g := fun s => ‖U s - U t‖^2) ?_).trans_isLittleO ho
    exact Eventually.of_forall fun s => by
      rw [one_mul,Real.norm_of_nonneg (sq_nonneg _)]
      exact cost_remainder _ _
  apply HasDerivAt.of_isLittleO
  refine (hr.add ((hp.const_mul (-2)).isLittleO)).congr_left ?_
  intro s
  unfold u
  simp only [smul_eq_mul]
  ring

lemma cost_continuous : Continuous cost := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hp : Continuous (pairing u) := by
    rw [show pairing u = (fun v =>
      (⟪(mem u).ofReal.toLp (fun x => (n u x : ℂ)),v⟫_ℂ).re) from funext (pair_eq u)]
    fun_prop
  have h₁ := squeeze_zero_norm (fun v => cost_remainder u v)
    (show Tendsto (fun v => ‖v-u‖^2) (𝓝 u) (𝓝 0) by
      simpa using (((show Tendsto (fun v : HeatSpace => v) (𝓝 u) (𝓝 u) from tendsto_id).sub_const u).norm.pow 2))
  have h₂ := h₁.sub (((hp.tendsto u).sub_const (pairing u u)).const_mul 2)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using h₂.norm)

lemma cost_zero (u : HeatSpace) : cost u = 0 ↔ Positive u := by
  rw [cost, integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (sq u)]
  constructor
  · intro h
    filter_upwards [h] with x hx
    change neg (u x).re ^ 2 = 0 at hx
    by_contra! ht
    unfold neg at hx
    rw [abs_of_neg ht] at hx
    nlinarith
  · intro h
    filter_upwards [h] with x hx
    change neg (u x).re ^ 2 = 0
    simp [neg,abs_of_nonneg hx]

end Sign

open Sign

theorem preserves_positive {mol : Molecule} (H : HeatResolvent mol) (E : ℝ) :
    PreservesPositive H E := by
  obtain ⟨L,hL⟩ := exists_sign_bound mol
  intro u hu t ht
  let U := fun s => H.evolution L s u
  have hd (s : ℝ) (hs : 0 < s) : ∃ d, HasDerivAt (fun r => Sign.cost (U r)) d s ∧ d ≤ 0 := by
    obtain ⟨V,g,l,h,hv,hder⟩ := H.evolution_strong L u hs
    refine ⟨_,cost_deriv hder,?_⟩
    have hp := sign_bound hL h hv
    rw [pair_eq,inner_neg_right,Complex.neg_re,← pair_eq]
    linarith
  have ha : AntitoneOn (fun s => Sign.cost (U s)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (cost_continuous.comp_continuousOn (H.evolution_continuous L u))
    · intro s hs
      rw [interior_Ici] at hs
      exact (hd s hs).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hd s hs).choose_spec.1.deriv.trans_le (hd s hs).choose_spec.2
  have he := ha (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) (show t ∈ Set.Ici 0 from
    ht.le) (by linarith)
  dsimp only [U] at he
  rw [H.evolution_zero,(cost_zero u).mpr hu] at he
  have hpos := (cost_zero _).mp (he.antisymm (integral_nonneg fun _ => sq_nonneg _))
  rw [H.evolution_shift E u L t]
  filter_upwards [hpos,Lp.coeFn_smul (Real.exp (-(t*(L-E)))) (H.evolution L t u)] with x hx hy
  rw [hy,Pi.smul_apply,Complex.real_smul,Complex.re_ofReal_mul]
  exact mul_nonneg (Real.exp_pos _).le hx

end MolecularGround.Fractional.Trimer.Tube
