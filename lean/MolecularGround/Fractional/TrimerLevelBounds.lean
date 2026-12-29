module

public import MolecularGround.Fractional.TrimerHeatSign

/-! Separation-independent bounds and product overlap for the low modes. -/

open MeasureTheory Filter
open scoped InnerProductSpace CStarAlgebra ComplexOrder

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

theorem eventually_scalar_floor :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (f : Config 3 → ℂ)
      (df : Fin 3 × Fin 3 → Config 3 → ℂ), HasH1Gradient f df →
      (-301/200) * (∫ x, ‖f x‖^2) ≤ energyForm g.molecule f df := by
  obtain ⟨R,hR,h⟩ := ((eventually_ge_atTop (4200:ℝ)).and eventually_plateau_form).exists
  filter_upwards [eventually_ge_atTop (2*R)] with D hd g f df hf
  obtain ⟨u,hu,hL,hG⟩ := exists_smoothCompact_H1_l2Limit hf
  have hq := tendsto_coulombEnergyForm (mol := g.molecule)
    (fun k => (hu k).hasH1Gradient) hf hL hG
  refine le_of_tendsto_of_tendsto (hL.tendsto_integral_sq.const_mul _) hq
    (Eventually.of_forall fun k => ?_)
  have h1 : 0 ≤ ∫ x, plateauLoss g R x * ‖u k x‖^2 :=
    integral_nonneg fun x => mul_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  have h2 : 21/R ≤ 1/200 := by rw [div_le_iff₀ (by linarith : 0 < R)]; linarith
  have hn : 0 ≤ ∫ x, ‖u k x‖^2 := integral_nonneg fun _ => sq_nonneg _
  linarith [h D hd g _ (hu k),mul_le_mul_of_nonneg_right h2 hn]

namespace LocalizedGap

open LowSpectrum

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap) (H : HeatResolvent g.molecule)
    (hD : 384*G.R ≤ D)

def margin := 1/(32*G.R)

lemma margin_pos : 0 < G.margin := by
  have := G.radius_pos
  unfold margin
  positivity

section
include hD

lemma source_margin (π : Labels) :
    (⟪G.trialSource g H π,G.trialWave g π⟫_ℂ).re ≤ H.c + (G.level - G.margin) := by
  rw [H.form_identity (G.trialWave_ae g π) (G.trial.product_test g π).hasH2Laplacian_of_compact
    (G.trialSource_ae g H π),G.wave_norm,mul_one,add_comm]
  apply add_le_add le_rfl
  have hr := G.radius_pos
  refine (G.trial.product_energy g π hr (by linarith)).trans ?_
  have h1 : G.K / G.R^2 ≤ 1/(384*G.R) := by field_simp; linarith [G.small]
  have h2 : 1/(D-2*G.R) ≤ 1/(382*G.R) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : 0 < 2/(D+G.R) := by have : 0 < D := by linarith
                                positivity
  have h4 : 0 < 1/G.R := by positivity
  unfold level margin
  simp only [div_eq_mul_inv,mul_inv_rev] at h1 h2 h3 h4 ⊢
  linarith

lemma sum_margin (a : Labels → ℂ) :
    (⟪G.sourceMap g H a,H.B (G.sourceMap g H a)⟫_ℂ).re ≤
      (H.c + (G.level-G.margin)) * ‖H.B (G.sourceMap g H a)‖^2 := by
  rw [G.sourceMap_inverse]
  have hn : ‖∑ i, a i • G.trialWave g i‖^2 = ∑ i, ‖a i‖^2 := by
    have ho := orthonormal_iff_ite.mp (G.wave_ortho g hD)
    have h := sum_diagonal (G.trialWave g) (G.trialWave g) a
      (fun i j hij => (ho i j).trans (ite_eq_right hij))
    rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at h
    simp only [ho,ite_true,Complex.one_re,mul_one] at h
    exact h
  rw [hn,Finset.mul_sum]
  change (⟪∑ i, a i • G.trialSource g H i,∑ i, a i • G.trialWave g i⟫_ℂ).re ≤ _
  rw [sum_diagonal _ _ _ (G.source_cross g H hD)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm (H.c+_)]
  exact mul_le_mul_of_nonneg_left (G.source_margin g H hD i) (sq_nonneg _)

omit hD in
private lemma ker_orth {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (B : X →L[ℂ] X) (a : ℝ) {x : X} (h : positivePart B a x = 0) :
    x ∈ (low B a)ᗮ := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg (polynomial B a))
  rintro _ ⟨y,rfl⟩
  have he : ⟪positivePart B a y,x⟫_ℂ = ⟪y,positivePart B a x⟫_ℂ := hp.isSymmetric _ _
  exact he.trans (by rw [h,inner_zero_right])

lemma margin_eigen (v : G.block g H) (hn : ‖v‖ = 1)
    (r : ℝ) (he : H.B v = (r:ℂ) • (v : HeatSpace)) : r⁻¹-H.c ≤ G.level-G.margin := by
  let V : HeatSpace := v
  have hV : ‖V‖ = 1 := hn
  have hr : r ≠ 0 := by
    intro h
    rw [h,Complex.ofReal_zero,zero_smul] at he
    have hz : V = 0 := H.injective (he.trans (map_zero _).symm)
    rw [hz,norm_zero] at hV
    exact zero_ne_one hV
  let F := (↑(r⁻¹):ℂ) • V
  have hf : H.B F = V := by
    unfold F V
    rw [map_smul,he,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hr,Complex.ofReal_one,one_smul]
  have := G.block_finite g H hD
  have hdim : Module.finrank ℂ (Labels → ℂ) = Module.finrank ℂ (G.block g H) := by
    rw [G.block_count g H hD]; simp [Labels,Fintype.card_perm,Nat.factorial]
  let A := positivePart H.B (H.c+G.level)
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (G.trial_injective g H hD) ⟨A F,F,rfl⟩
  let Y := G.sourceMap g H a - F
  have hy : Y ∈ (G.block g H)ᗮ := ker_orth _ _ (by
    unfold Y
    rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val ha)
  have ho : ⟪V,Y⟫_ℂ = 0 := hy _ v.property
  have hv : ⟪V,H.B Y⟫_ℂ = 0 := by
    have hh : ⟪H.B v,Y⟫_ℂ = ⟪V,H.B Y⟫_ℂ := H.positive.isSymmetric _ _
    rw [← hh,he,inner_smul_left,show ⟪(v:HeatSpace),Y⟫_ℂ = 0 from ho,mul_zero]
  have hvs : ⟪Y,V⟫_ℂ = 0 := by rw [← inner_conj_symm,ho,map_zero]
  have hf' : ⟪F,H.B Y⟫_ℂ = 0 := by unfold F; rw [inner_smul_left,hv,mul_zero]
  have hfv : (⟪F,V⟫_ℂ).re = r⁻¹ := by
    unfold F
    rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,hV]; simp
  have hi := G.sum_margin g H hD a
  rw [show G.sourceMap g H a = F + Y by unfold Y; abel,map_add,hf,
    inner_add_left,inner_add_right,inner_add_right,hvs,hf',add_zero,zero_add,
    Complex.add_re,hfv,norm_add_sq (𝕜 := ℂ),hv,hV] at hi
  simp only [one_pow,map_zero,mul_zero,add_zero] at hi
  linarith [G.off_block g H hy,mul_nonneg G.margin_pos.le (sq_nonneg ‖H.B Y‖)]

end

namespace BlockLabels

variable {g G H hD} (P : G.BlockLabels g H hD)

include P in
lemma uniform_margin (i : EquilateralTrimer.Six) : G.energy g H hD i ≤ G.level - G.margin :=
  G.margin_eigen g H hD _ (P.ortho.1 i) _ (G.real_eigen g H _ (P.ortho.1 i) _ (P.eig i))

lemma level_value (i : EquilateralTrimer.Six) :
    ∃ d, HasH1Gradient (P.vector i : HeatSpace) d ∧
      (∫ y, ‖(P.vector i : HeatSpace) y‖^2) = 1 ∧
      energyForm g.molecule (P.vector i : HeatSpace) d = G.energy g H hD i := by
  obtain ⟨Q,hu,ha⟩ := P.modes
  let V : HeatSpace := P.vector i
  let E := G.energy g H hD i
  have hn : ‖V‖ = 1 := P.ortho.1 i
  have h : HasH2Laplacian V (Q.du i) (Q.l i) := by
    have h := Q.h₂ i
    rw [hu] at h
    exact h
  have hl : g.molecule.shifted E V (Q.l i) =ᵐ[volume] 0 := by
    have h := Q.equation i
    rw [hu,ha] at h
    exact h
  refine ⟨_,h.hasH1Gradient,?_,?_⟩
  · have hm : ‖V‖^2 = ∫ x, ‖V x‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    rw [hn,one_pow] at hm
    exact hm.symm
  · let r := E+H.c
    have he : (r : ℂ) • V =ᵐ[volume] g.molecule.shifted (-H.c) V (Q.l i) := by
      rw [show (r : ℂ) • V = r • V from (RCLike.real_smul_eq_coe_smul (K := ℂ) r V).symm]
      filter_upwards [Lp.coeFn_smul r V,hl] with x hx hy
      change g.molecule.shifted E V (Q.l i) x = 0 at hy
      unfold Molecule.shifted at hy ⊢
      rw [show g.molecule.coulombEnergy x - E =
        (g.molecule.coulombEnergy x - -H.c) - r by unfold r; ring,sub_smul,← add_sub_assoc] at hy
      exact hx.trans (sub_eq_zero.mp hy).symm
    have hi := H.form_identity (U := V) .rfl h he
    rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,hn] at hi
    simp [r] at hi
    exact hi.symm

lemma projection_lower (i : EquilateralTrimer.Six) :
    G.margin ≤ Hydrogen.atomicGap/4 * ∑ π, ‖⟪G.trialWave g π,(P.vector i : HeatSpace)⟫_ℂ‖^2 := by
  obtain ⟨d,hd,hn,he⟩ := P.level_value i
  have h := G.lower g hD hd
  rw [hn,he,AtomicTrial.projectionMass] at h
  have hq (π : Labels) : ⟪G.trialWave g π,(P.vector i : HeatSpace)⟫_ℂ =
      ∫ x, ⟪G.trial.product g π x,(P.vector i : HeatSpace) x⟫_ℂ :=
    inner_eq_integral_of_ae (G.trialWave_ae g π) .rfl
  simp_rw [hq]
  linarith [P.uniform_margin i]

lemma line_overlap (i : EquilateralTrimer.Six) (hi : i = none ∨ i = some none) :
    G.margin ≤ Hydrogen.atomicGap/4 * (6 * ‖⟪G.trialWave g 1,(P.vector i : HeatSpace)⟫_ℂ‖^2) := by
  have hu (π : Labels) :
      ‖⟪G.trialWave g π,(P.vector i : HeatSpace)⟫_ℂ‖ =
        ‖⟪G.trialWave g 1,(P.vector i : HeatSpace)⟫_ℂ‖ := by
    let S := Motion.electrons g.molecule π
    have h : S.pull (G.trialWave g π) = G.trialWave g 1 := by
      apply Lp.ext
      refine (S.pull_ae _).trans ?_
      filter_upwards [S.mp.quasiMeasurePreserving.ae (G.trialWave_ae g π),G.trialWave_ae g 1]
        with x hx hy
      exact hx.trans ((by simpa using product_permute g G π 1 x :
        G.trial.product g π (permute π x) = G.trial.product g (1 : Labels) x).trans hy.symm)
    rw [← S.pull.inner_map_map (G.trialWave g π) (P.vector i : HeatSpace),h]
    rcases hi with rfl|rfl
    · have hp : ‖Central.parity π‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with he|he <;> simp [Central.parity,he]
      rw [vector,show S.pull P.a = _ from P.ap π,inner_smul_right,norm_mul,hp,one_mul]
    · rw [vector,show S.pull P.t = _ from P.tp π]
  have h := P.projection_lower i
  simp_rw [hu] at h
  simpa [Labels,Fintype.card_perm,Nat.factorial] using h

end BlockLabels

theorem eventually_level_lower :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (G : LocalizedGap)
      (H : HeatResolvent g.molecule) (hD : 384*G.R ≤ D),
      G.BlockLabels g H hD → ∀ i, -301/200 ≤ G.energy g H hD i := by
  filter_upwards [eventually_scalar_floor] with D h g G H hD P i
  obtain ⟨d,hd,hn,he⟩ := P.level_value i
  simpa only [hn,mul_one,he] using h g _ _ hd

end LocalizedGap
end MolecularGround.Fractional.Trimer
