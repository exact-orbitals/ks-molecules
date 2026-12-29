module

public import MolecularGround.Fractional.TrimerLocalizedGap
public import MolecularGround.Fractional.TrimerHeatResolvent

/-! Six compact scalar trials below the uniform localization level. -/

open MeasureTheory
open scoped InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {R D K : ℝ} (g : EquilateralTrimer D)

namespace AtomicTrial

variable (T : AtomicTrial R K)

lemma product_test (π : Equiv.Perm (Fin 3)) : IsTest (T.product g π) := by
  let b := fun i => T.site (g.position (π i))
  have ht i : IsTest (b i) := (T.translated_test _).clm Complex.ofRealCLM
  constructor
  · unfold product cellProbe
    exact contDiff_prod (f := fun i x => b i (pos x i)) fun i _ =>
      (ht _).smooth.comp (posL i).contDiff
  · let assemble (y : Fin 3 → R3) : Config 3 := WithLp.toLp 2 (fun p => y p.1 p.2)
    have hc : Continuous assemble := by unfold assemble; fun_prop
    have hk := isCompact_univ_pi (s := fun i => tsupport (b i)) (fun i => (ht i).compact)
    refine HasCompactSupport.of_support_subset_isCompact (hk.image hc) fun x hx => ?_
    refine ⟨pos x, fun i _ => subset_tsupport _ ?_, rfl⟩
    intro h
    apply hx
    unfold product cellProbe
    exact Finset.prod_eq_zero (Finset.mem_univ i) h

private lemma scale_form {b : R3 → ℂ} (hb : IsTest b) (a : ℂ) (v : R3 → ℝ) :
    potentialForm v (fun x => b x * a) = ‖a‖^2 * potentialForm v b := by
  have hd i x : partialDeriv i (fun y => b y * a) x = partialDeriv i b x * a := by
    simpa only [show ∀ z, complexMult a z = a*z from fun _ => rfl,mul_comm a] using
      partialDeriv_clm (complexMult a) (hb.smooth.differentiable (by simp) x) i
  simp only [potentialForm, hd,norm_mul, mul_pow,← Finset.sum_mul, ← mul_assoc, integral_mul_const]
  ring

lemma product_slot (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (∫ x, sectorSlotDensity (-g.molecule.potential) 0 (T.product g π) i x) =
      potentialForm (-g.molecule.potential) (T.translate (g.position (π i))) := by
  let b := fun i => T.site (g.position (π i))
  let c : Fin 2 → R3 → ℂ := fun j => b (oneLeaves i (.inr j))
  have he (z : Config 2) :
      (fun y => T.product g π (sectorSlotJoin i (y,z))) = (fun y => b i y * cellProbe c z) := by
    funext y
    unfold product cellProbe
    rw [← Equiv.prod_comp (oneLeaves i),Fintype.prod_sum_type]
    simp only [oneLeaves_inl,Fintype.prod_unique,pos_sectorSlotJoin]
    simp only [b,c,sectorSlotJoin,Division.pos_join_inr]
  have hn : (∫ z, ‖cellProbe c z‖^2) = 1 := by
    simp only [cellProbe,norm_prod,← Finset.prod_pow]
    rw [integral_pos_prod (fun i y => ‖c i y‖ ^ 2)]
    simp [b,c,T.site_norm]
  have hb : IsTest (b i) := (T.translated_test _).clm Complex.ofRealCLM
  have hv := (potential_locallyIntegrable g.molecule).neg
  have hi := integrable_sectorSlotPotential (hv.add (locallyIntegrable_const (0:ℝ)))
    (T.product_test g π) i
  erw [integral_sectorSlotDensity_eq_shiftedForms (v := -g.molecule.potential)
    (s := 0) (T.product_test g π) i hi]
  simp only [he,zero_mul,add_zero,scale_form hb,integral_mul_const,hn,one_mul]
  exact potentialForm_ofReal _ (T.translated_test _)

lemma product_energy (π : Equiv.Perm (Fin 3)) (hr : 0 < R) (hd : 2*R < D) :
    energyForm g.molecule (T.product g π) (fun i => partialDeriv i (T.product g π)) ≤
      3 * (-1/2 + K/R^2 - 2/(D+R)) + 3/(D-2*R) := by
  let f := T.product g π
  have hf := T.product_test g π
  have hi (i) : Integrable (sectorSlotDensity (-g.molecule.potential) 0 f i) :=
    ((integrable_finsetSum _ fun a _ =>
      (hf.partialDeriv (i,a)).memLp.integrable_norm_pow two_ne_zero).const_mul _).add
      (integrable_sectorSlotPotential ((potential_locallyIntegrable g.molecule).neg.add
        (locallyIntegrable_const (0:ℝ))) hf i)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (T.product_slot g π i).trans_le (T.translated_upper g hr hd (π i)))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hb
  refine le_trans ?_ (add_le_add_left hb _)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  conv_rhs =>
    rhs
    rw [← mul_one (3/(D-2*R)),← T.product_norm g π,← integral_const_mul]
  have hu := hf.hasH1Gradient
  erw [← integral_add (integrable_finsetSum _ fun i _ => hi i) (hu.integrable_sq.const_mul _)]
  refine integral_mono (hu.integrable_kinetic.add (hu.integrable_coulomb _))
    ((integrable_finsetSum _ fun i _ => hi i).add (hu.integrable_sq.const_mul _)) fun x => ?_
  change 1/2 * ∑ p, ‖partialDeriv p f x‖^2 + g.molecule.coulombEnergy x * ‖f x‖^2 ≤
    (∑ i, sectorSlotDensity (-g.molecule.potential) 0 f i x) + 3/(D-2*R) * ‖f x‖^2
  simp only [sectorSlotDensity,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    Fintype.sum_prod_type,add_zero,Pi.neg_apply,Finset.sum_neg_distrib]
  by_cases hx : f x = 0
  · simp [hx]
  have hh (i j : Fin 3) (h : i ≠ j) :
      1 / dist (pos x i) (pos x j) ≤ 1/(D-2*R) := by
    apply one_div_le_one_div_of_le (by linarith)
    linarith [g.equilateral _ _ (π.injective.ne h),T.product_support g π hx i,
      T.product_support g π hx j,dist_triangle_left (g.position (π i)) (g.position (π j)) (pos x i),
      dist_triangle (pos x i) (pos x j) (g.position (π j))]
  have hp : repulsion x ≤ 3/(D-2*R) := by
    norm_num [repulsion,Fin.sum_univ_three]
    rw [show 3/(D-2*R) = 1/(D-2*R) + 1/(D-2*R) + 1/(D-2*R) by ring]
    simp only [one_div] at hh ⊢
    linarith [hh 0 1 (by decide),hh 0 2 (by decide),hh 1 2 (by decide)]
  unfold repulsion at hp
  unfold Molecule.coulombEnergy
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖f x‖)]

lemma product_disjoint (hd : 2*R < D) {π τ : Equiv.Perm (Fin 3)} (h : π ≠ τ)
    {x : Config 3} (hx : T.product g π x ≠ 0) : x ∉ tsupport (T.product g τ) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (π : Fin 3 → Fin 3) ≠ τ from fun he =>
    h (Equiv.ext (congrFun he)))
  have hclosed : IsClosed {y : Config 3 | dist (pos y i) (g.position (τ i)) ≤ R} :=
    isClosed_le ((continuous_pos i).dist continuous_const) continuous_const
  intro ht
  have hdist : dist (pos x i) (g.position (τ i)) ≤ R :=
    closure_minimal (fun y hy => (T.product_support g τ hy i).le) hclosed ht
  linarith [g.equilateral _ _ hi, T.product_support g π hx i,
    dist_triangle_left (g.position (π i)) (g.position (τ i)) (pos x i)]

end AtomicTrial

namespace LocalizedGap
variable (G : LocalizedGap)

lemma trial_below (hD : 384*G.R ≤ D) (π : Equiv.Perm (Fin 3)) :
    energyForm g.molecule (G.trial.product g π) (fun i => partialDeriv i (G.trial.product g π)) <
      G.level := by
  have hr := G.radius_pos
  refine lt_of_le_of_lt (G.trial.product_energy g π hr (by linarith)) ?_
  have h1 : G.K / G.R^2 ≤ 1/(384*G.R) := by field_simp; linarith [G.small]
  have h2 : 1/(D-2*G.R) ≤ 1/(382*G.R) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : 0 < 2/(D+G.R) := by have : 0 < D := by linarith
                                positivity
  have h4 : 0 < 1/G.R := by positivity
  unfold level
  simp only [div_eq_mul_inv, mul_inv_rev] at h1 h2 h3 h4 ⊢
  linarith

end LocalizedGap

namespace HeatResolvent

variable {mol : Molecule} (H : HeatResolvent mol)

lemma re_pair {F U : HeatSpace} {f u : Config 3 → ℂ}
    (hf : F =ᵐ[volume] f) (hu : U =ᵐ[volume] u) :
    (⟪F,U⟫_ℂ).re = ∫ x, ⟪f x,u x⟫_ℝ := by
  have hi : Integrable (fun x => ⟪f x,u x⟫_ℂ) := by
    refine (L2.integrable_inner (𝕜 := ℂ) F U).congr ?_
    filter_upwards [hf,hu] with x hx hy
    rw [hx,hy]
  have he := integral_re hi
  simp only [RCLike.re_to_complex] at he
  rw [inner_eq_integral_of_ae hf hu,← he]
  exact integral_congr_ae (ae_of_all _ fun x => (real_inner_eq_re_inner ℂ (f x) (u x)).symm)

lemma form_identity {F U : HeatSpace} {u l : Config 3 → ℂ}
    {du : Fin 3 × Fin 3 → Config 3 → ℂ} (hu : U =ᵐ[volume] u)
    (h : HasH2Laplacian u du l) (he : F =ᵐ[volume] mol.shifted (-H.c) u l) :
    (⟪F,U⟫_ℂ).re = energyForm mol u du + H.c * ‖U‖^2 := by
  have hw := h.hasH1Gradient
  have hn : ‖U‖^2 = ∫ x, ‖u x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_eq_integral_of_ae hu hu]
    simp only [real_inner_self_eq_norm_sq]
  have hg := h.integral_inner_gradient hw
  simp only [real_inner_self_eq_norm_sq] at hg
  rw [re_pair he hu,hn,hw.energyForm_eq, hg,add_assoc]
  have hl := integrable_inner_of_memLp h.memLp_laplacian hw.memLp
  rw [show (1/2:ℝ) * -(∫ x, ⟪l x,u x⟫_ℝ) = -(1/2:ℝ)*(∫ x, ⟪l x,u x⟫_ℝ) by ring,
    ← integral_const_mul,← integral_const_mul H.c,
    ← integral_add (hw.integrable_coulomb mol) (hw.integrable_sq.const_mul _)]
  erw [← integral_add (hl.const_mul _) ((hw.integrable_coulomb mol).add (hw.integrable_sq.const_mul _))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Molecule.shifted,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    Pi.add_apply]
  ring

lemma inverse {F U : HeatSpace} {u l : Config 3 → ℂ}
    {du : Fin 3 × Fin 3 → Config 3 → ℂ} (hu : U =ᵐ[volume] u)
    (h : HasH2Laplacian u du l) (he : F =ᵐ[volume] mol.shifted (-H.c) u l) :
    H.B F = U := by
  have hp (w : HeatSpace) : (⟪H.B F,w⟫_ℂ).re = (⟪U,w⟫_ℂ).re := by
    obtain ⟨dw,lw,hw,hv⟩ := H.solves w
    have hv' : w =ᵐ[volume] mol.shifted (-H.c) (H.B w) lw :=
      ae_of_all _ fun x => (hv x).symm
    erw [H.positive.isSymmetric F w, re_pair he .rfl,re_pair hu hv']
    exact integral_inner_shifted hw h
  let w := H.B F - U
  have hw : (⟪w,w⟫_ℂ).re = 0 := by
    change (⟪H.B F - U,w⟫_ℂ).re = 0
    rw [inner_sub_left,Complex.sub_re,hp,sub_self]
  rw [inner_self_eq_norm_sq_to_K] at hw
  have h0 : ‖w‖^2 = 0 := by simpa [← Complex.ofReal_pow] using hw
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

end HeatResolvent

namespace LocalizedGap

abbrev Labels := Equiv.Perm (Fin 3)

variable (G : LocalizedGap) (H : HeatResolvent g.molecule)

def trialWave (π : Labels) : HeatSpace := (G.trial.product_mem g π).toLp _

theorem trialWave_ae (π : Labels) : G.trialWave g π =ᵐ[volume] G.trial.product g π :=
  (G.trial.product_mem g π).coeFn_toLp

def trialSource (π : Labels) : HeatSpace :=
  ((G.trial.product_test g π).hasH2Laplacian_of_compact.memLp_shifted
    (mol := g.molecule) (E := -H.c)).toLp _

theorem trialSource_ae (π : Labels) :
    G.trialSource g H π =ᵐ[volume] g.molecule.shifted (-H.c) (G.trial.product g π)
      (Δ (G.trial.product g π)) :=
  ((G.trial.product_test g π).hasH2Laplacian_of_compact.memLp_shifted
    (mol := g.molecule) (E := -H.c)).coeFn_toLp

theorem source_inverse (π : Labels) : H.B (G.trialSource g H π) = G.trialWave g π :=
  H.inverse (G.trialWave_ae g π) (G.trial.product_test g π).hasH2Laplacian_of_compact
    (G.trialSource_ae g H π)

lemma wave_norm (π : Labels) : ‖G.trialWave g π‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq,inner_eq_integral_of_ae (G.trialWave_ae g π) (G.trialWave_ae g π)]
  simp only [real_inner_self_eq_norm_sq,G.trial.product_norm]

theorem wave_ortho (hD : 384*G.R ≤ D) : Orthonormal ℂ (G.trialWave g) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,G.wave_norm,RCLike.ofReal_one]
  rw [ite_eq_right h,inner_eq_integral_of_ae (G.trialWave_ae g i) (G.trialWave_ae g j)]
  exact G.trial.product_orthogonal g (by linarith [G.radius_pos]) (fun he => h (Equiv.ext (congrFun he)))

lemma source_cross (hD : 384*G.R ≤ D) (π τ : Labels) (h : π ≠ τ) :
    ⟪G.trialSource g H π,G.trialWave g τ⟫_ℂ = 0 := by
  rw [inner_eq_integral_of_ae (G.trialSource_ae g H π) (G.trialWave_ae g τ)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  by_cases hx : G.trial.product g τ x = 0
  · simp [hx]
  have hn := G.trial.product_disjoint g (by linarith [G.radius_pos]) (Ne.symm h) hx
  simp [Molecule.shifted,image_eq_zero_of_notMem_tsupport hn,laplacian_eq_zero_of_notMem_tsupport hn]

lemma source_below (hD : 384*G.R ≤ D) (π : Labels) :
    (⟪G.trialSource g H π,G.trialWave g π⟫_ℂ).re < H.c + G.level := by
  rw [H.form_identity (G.trialWave_ae g π) (G.trial.product_test g π).hasH2Laplacian_of_compact
    (G.trialSource_ae g H π),G.wave_norm]
  linarith [G.trial_below g hD π]

lemma sum_diagonal (v w : Labels → HeatSpace) (a : Labels → ℂ)
    (ho : ∀ i j, i ≠ j → ⟪v i,w j⟫_ℂ = 0) :
    (⟪∑ i, a i • v i,∑ i, a i • w i⟫_ℂ).re =
      ∑ i, ‖a i‖ ^ 2 * (⟪v i,w i⟫_ℂ).re := by
  rw [sum_inner,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Fintype.sum_eq_single i]
  · rw [inner_smul_left,inner_smul_right, ← mul_assoc,mul_comm _ (a i),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul]
  intro j hj
  rw [inner_smul_left,inner_smul_right,ho i j hj.symm,mul_zero,mul_zero]

def sourceMap : (Labels → ℂ) →ₗ[ℂ] HeatSpace where
  toFun a := ∑ i, a i • G.trialSource g H i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum,mul_smul]

lemma sourceMap_inverse (a : Labels → ℂ) : H.B (G.sourceMap g H a) = ∑ i, a i • G.trialWave g i := by
  simp [sourceMap, map_sum, G.source_inverse g H]

theorem sourceMap_below (hD : 384*G.R ≤ D) (a : Labels → ℂ) (ha : a ≠ 0) :
    (⟪G.sourceMap g H a,H.B (G.sourceMap g H a)⟫_ℂ).re <
      (H.c + G.level) * ‖H.B (G.sourceMap g H a)‖^2 := by
  rw [G.sourceMap_inverse]
  have hn : ‖∑ i, a i • G.trialWave g i‖^2 = ∑ i, ‖a i‖^2 := by
    have ho := orthonormal_iff_ite.mp (G.wave_ortho g hD)
    have h := sum_diagonal (G.trialWave g) (G.trialWave g) a
      (fun i j hij => (ho i j).trans (ite_eq_right hij))
    rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at h
    simp only [ho,ite_true,Complex.one_re,mul_one] at h
    exact h
  rw [hn,Finset.mul_sum]
  change (⟪∑ i, a i • G.trialSource g H i,∑ i, a i • G.trialWave g i⟫_ℂ).re < _
  rw [sum_diagonal _ _ _ (G.source_cross g H hD)]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · rw [mul_comm (H.c+G.level)]
    exact mul_le_mul_of_nonneg_left (G.source_below g H hD j).le (sq_nonneg _)
  · rw [mul_comm (H.c+G.level)]
    exact mul_lt_mul_of_pos_left (G.source_below g H hD i)
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi))

end LocalizedGap

end MolecularGround.Fractional.Trimer
