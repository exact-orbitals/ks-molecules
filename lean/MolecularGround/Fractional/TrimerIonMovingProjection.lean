module

public import MolecularGround.Fractional.TrimerProductDifferential
public import MolecularGround.Fractional.TrimerIonVacancyBlock

/-! High-block residual estimates for the six moving ionic products. -/

open Filter MeasureTheory Real
open scoped InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.IonProductGap

open AtomicProfile

variable {D A K : ℝ} (g : EquilateralTrimer D) (G : IonProductGap) (H : IonResolvent g.molecule)

lemma projection_bound [ (G.block g H).HasOrthogonalProjection ]
    {U F : IonSpace} (hU : H.B F = U) (E : ℝ) :
    (-1 + G.margin - E) * ‖(G.block g H)ᗮ.starProjection U‖ ≤
      ‖F - (E + H.c) • U‖ := by
  let M := G.block g H
  let P := M.starProjection
  let Q := Mᗮ.starProjection
  have hp (z : IonSpace) : P z ∈ M := M.starProjection_apply_mem z
  have hq (z : IonSpace) : Q z ∈ Mᗮ := Mᗮ.starProjection_apply_mem z
  have hs (z : IonSpace) : z = Q z + P z := by
    unfold Q P
    rw [Submodule.starProjection_orthogonal_val,sub_add_cancel]
  have he : H.B (Q F) = Q U := by
    have hm : H.B (Q F) ∈ Mᗮ := by
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
      exact (H.positive.isSymmetric u (Q F)).symm.trans (hq F _ (G.block_invariant g H u hu))
    symm
    refine Submodule.eq_starProjection_of_mem_orthogonal' hm
      ((Submodule.le_orthogonal_orthogonal M) (G.block_invariant g H _ (hp F))) ?_
    exact hU.symm.trans ((congrArg H.B (hs F)).trans (map_add _ _ _))
  have hb := G.off_block g H (hq F)
  rw [he] at hb
  have hi (z : IonSpace) : ⟪z,Q U⟫_ℝ = (⟪Q z,Q U⟫_ℂ).re := by
    rw [L2.inner_def,← IonResolvent.re_pair (F := z) (U := Q U) .rfl .rfl]
    conv_lhs => rw [hs z,inner_add_left,(hq U _ (hp z)),add_zero]
  have hz : ⟪U,Q U⟫_ℝ = ‖Q U‖^2 := by
    rw [hi,inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have h := real_inner_le_norm (F - (E + H.c) • U) (Q U)
  rw [inner_sub_left,real_inner_smul_left,hz,hi] at h
  change (-1 + G.margin - E) * ‖Q U‖ ≤ _
  by_cases hw : ‖Q U‖ = 0
  · rw [hw,mul_zero];exact norm_nonneg _
  apply (mul_le_mul_iff_left₀ ((norm_nonneg _).lt_of_ne' hw)).mp
  nlinarith only [h,hb]

variable (T : AtomicTrial (D/8) K)

def movingWave (a : Fin 2 ↪ Fin 3) : IonSpace := (T.ionProduct_mem g a).toLp _

lemma movingWave_ae (a : Fin 2 ↪ Fin 3) :
    movingWave g T a =ᵐ[volume] siteProduct g T a :=
  (T.ionProduct_mem g a).coeFn_toLp

lemma moving_orthonormal (hd : 0 < D) :
    Orthonormal ℂ (movingWave g T) := by
  constructor
  · intro a
    have h : ‖movingWave g T a‖^2 = 1 := by
      rw [movingWave,Lp.norm_toLp,toReal_eLpNorm_sq (T.ionProduct_mem g a),T.ionProduct_norm]
    nlinarith [norm_nonneg (movingWave g T a)]
  intro a b hab
  rw [movingWave,movingWave,inner_eq_integral_of_ae (T.ionProduct_mem g a).coeFn_toLp (T.ionProduct_mem g b).coeFn_toLp]
  exact T.ionProduct_orthogonal g (by linarith) (fun h => hab (Function.Embedding.ext (congrFun h)))

def movingConstant (G : IonProductGap) (A : ℝ) := √(residualConstant A 2)/G.margin

theorem moving_high [ (G.block g H).HasOrthogonalProjection ]
    (hd : 0 < D) (ht : Accurate T A) (a : Fin 2 ↪ Fin 3) :
    ‖(G.block g H)ᗮ.starProjection (movingWave g T a)‖ ≤ G.movingConstant A / D^2 := by
  let u := siteProduct g T a
  let E := referenceEnergy D 2
  let U := movingWave g T a
  have hu := (siteProduct_test g T a).hasH2Laplacian_of_compact
  let F := (hu.memLp_shifted (mol := g.molecule) (E := -H.c)).toLp _
  have he : H.B F = U := H.inverse (movingWave_ae g T a) hu
    (hu.memLp_shifted (mol := g.molecule) (E := -H.c)).coeFn_toLp
  obtain ⟨hm,hb⟩ := Accurate.product_residual g a ht hd (Or.inl rfl) a.injective
  have hh : F - (E+H.c) • U = hm.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub F ((E+H.c) • U),Lp.coeFn_smul (E+H.c) U,
      hm.coeFn_toLp,(hu.memLp_shifted (mol := g.molecule) (E := -H.c)).coeFn_toLp,
      movingWave_ae g T a] with x hs hz h₁ h₂ h₃
    change F x = _ at h₂
    change U x = _ at h₃
    rw [hs,Pi.sub_apply,hz,Pi.smul_apply,h₁,h₂,h₃]
    simp only [Molecule.shifted,E]
    module
  have hB := G.projection_bound g H he E
  rw [hh] at hB
  have hs : ‖hm.toLp _‖ ≤ √(residualConstant A 2) / D^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Lp.norm_toLp,toReal_eLpNorm_sq hm,div_pow,← pow_mul]
    have hl : residualConstant A 2 ≤ (√(residualConstant A 2))^2 := by
      rcases le_total 0 (residualConstant A 2) with h|h
      · exact (sq_sqrt h).ge
      exact h.trans (sq_nonneg _)
    exact hb.trans (div_le_div_of_nonneg_right hl (by positivity))
  rw [movingConstant,div_right_comm,le_div_iff₀ G.margin_pos,mul_comm]
  have hE : G.margin ≤ -1 + G.margin - E := by
    dsimp [E,referenceEnergy]
    norm_num
    linarith [show 0 ≤ 3/D by positivity]
  exact (mul_le_mul_of_nonneg_right hE (norm_nonneg _)).trans (hB.trans hs)

private lemma independent_projection {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (M : Submodule ℂ X) [M.HasOrthogonalProjection]
    {u : (Fin 2 ↪ Fin 3) → X} (hu : Orthonormal ℂ u)
    (he : ∀ a, ‖Mᗮ.starProjection (u a)‖ ≤ 1/12) :
    LinearIndependent ℂ (fun a => M.orthogonalProjectionOnto (u a)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  let v := ∑ j, c j • u j
  have hz : M.orthogonalProjectionOnto v = 0 := by
    simp only [v,map_sum,map_smul]
    exact hc
  have hv : Mᗮ.starProjection v = v := by
    rw [Submodule.starProjection_orthogonal_val,← Submodule.coe_orthogonalProjectionOnto_apply,hz]
    simp
  have hh (j) : ‖c j‖ ≤ ‖v‖ := by
    have h : ⟪u j,v⟫_ℂ = c j := hu.inner_right_sum c (Finset.mem_univ j)
    rw [← h]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hu.norm_eq_one,one_mul])
  have hn : ‖v‖ ≤ ‖v‖/2 := by
    calc
      ‖v‖ = ‖∑ j, c j • Mᗮ.starProjection (u j)‖ := by
        rw [← hv]
        simp only [v,map_sum,map_smul]
      _ ≤ ∑ _ : Fin 2 ↪ Fin 3, ‖v‖ * (1/12) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul]
        exact mul_le_mul (hh j) (he j) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq]
        norm_num [Nat.descFactorial]
        ring
  exact norm_le_zero_iff.mp (by linarith [hh i])

lemma moving_independent [ (G.block g H).HasOrthogonalProjection ]
    (hd : 0 < D) (ht : Accurate T A) (hsmall : G.movingConstant A / D^2 ≤ 1/12) :
    LinearIndependent ℂ (fun a => (G.block g H).orthogonalProjectionOnto (movingWave g T a)) :=
  independent_projection _ (moving_orthonormal g T hd) fun a =>
    (G.moving_high g H T hd ht a).trans hsmall

theorem moving_lower (hd : 0 < D) (hD : 384 * G.R ≤ D)
    (ht : Accurate T A) (hsmall : G.movingConstant A / D^2 ≤ 1/12) :
    6 ≤ Module.finrank ℂ (G.block g H) := by
  have : FiniteDimensional ℂ (G.block g H) := G.block_finite g H hD
  have h := (G.moving_independent g H T hd ht hsmall).fintype_card_le_finrank
  rw [Fintype.card_embedding_eq] at h
  norm_num [Nat.descFactorial] at h
  exact h

theorem moving_basis (hd : 0 < D) (hD : 384 * G.R ≤ D)
    (ht : Accurate T A) (hsmall : G.movingConstant A / D^2 ≤ 1/12)
    (hle : Module.finrank ℂ (G.block g H) ≤ 6) :
    ∃ b : Module.Basis (Fin 2 ↪ Fin 3) ℂ (G.block g H),
      ∀ a, movingWave g T a - (b a : IonSpace) ∈ (G.block g H)ᗮ ∧
        ‖movingWave g T a - (b a : IonSpace)‖ ≤ G.movingConstant A / D^2 := by
  have : FiniteDimensional ℂ (G.block g H) := G.block_finite g H hD
  have hi := G.moving_independent g H T hd ht hsmall
  have he : Fintype.card (Fin 2 ↪ Fin 3) = Module.finrank ℂ (G.block g H) := by
    rw [le_antisymm hle (G.moving_lower g H T hd hD ht hsmall), Fintype.card_embedding_eq]
    norm_num [Nat.descFactorial]
  refine ⟨Module.Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' he).ge,fun a => ?_⟩
  rw [Module.Basis.mk_apply,Submodule.coe_orthogonalProjectionOnto_apply,
    ← Submodule.starProjection_orthogonal_val]
  exact ⟨(G.block g H)ᗮ.starProjection_apply_mem _, G.moving_high g H T hd ht a⟩

theorem eventually_moving_basis (G : IonProductGap) (A : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (H : IonResolvent g.molecule)
      {K : ℝ} (T : AtomicTrial (D/8) K), Accurate T A →
      Module.finrank ℂ (G.block g H) ≤ 6 →
      ∃ b : Module.Basis (Fin 2 ↪ Fin 3) ℂ (G.block g H),
        ∀ a, movingWave g T a - (b a : IonSpace) ∈ (G.block g H)ᗮ ∧
          ‖movingWave g T a - (b a : IonSpace)‖ ≤ G.movingConstant A / D^2 := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (384*G.R),
      eventually_ge_atTop (12*G.movingConstant A)] with D hd hD hh g H K T ht hle
  exact G.moving_basis g H T (by linarith) hD ht (by
    rw [div_le_iff₀ (show 0 < D^2 by nlinarith)]
    nlinarith) hle

theorem moving_approximation (hd : 0 < D) (hD : 384*G.R ≤ D)
    (ht : Accurate T A) (hsmall : G.movingConstant A / D^2 ≤ 1/12)
    (hle : Module.finrank ℂ (G.block g H) ≤ 6) (z : G.block g H) :
    ∃ c : (Fin 2 ↪ Fin 3) → ℂ, (∑ a, ‖c a‖) ≤ 12 * ‖z‖ ∧
      ‖(∑ a, c a • movingWave g T a) - (z : IonSpace)‖ ≤
        12 * ‖z‖ * (G.movingConstant A / D^2) := by
  obtain ⟨b,hb⟩ := G.moving_basis g H T hd hD ht hsmall hle
  let c := fun a => b.repr z a
  let u := ∑ a, c a • movingWave g T a
  have hz : (∑ a, c a • (b a : IonSpace)) = (z : IonSpace) := by
    have hh := congrArg (fun y : G.block g H => (y : IonSpace)) (b.sum_repr z)
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using hh
  have ho := moving_orthonormal g T hd
  have h₁ : (∑ a, ‖c a‖) ≤ 6 * ‖u‖ := by
    have hi (a) : ‖c a‖ ≤ ‖u‖ := by
      have he : ⟪movingWave g T a,u⟫_ℂ = c a := ho.inner_right_sum _ (Finset.mem_univ _)
      rw [← he]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [ho.norm_eq_one,one_mul])
    refine (Finset.sum_le_sum fun a _ => hi a).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq]
    norm_num [Nat.descFactorial]
  have h₂ : ‖u - (z : IonSpace)‖ ≤ (∑ a, ‖c a‖) * (G.movingConstant A / D^2) := by
    unfold u
    rw [← hz,← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_left (hb a).2 (norm_nonneg _)
  have h₃ : (∑ a, ‖c a‖) ≤ 12 * ‖z‖ := by
    have hh : ‖u‖ - ‖z‖ ≤ ‖u - (z : IonSpace)‖ := norm_sub_norm_le _ _
    linarith [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ ∑ a, ‖c a‖ by positivity)]
  have hp : 0 ≤ G.movingConstant A := div_nonneg (sqrt_nonneg _) G.margin_pos.le
  exact ⟨c,h₃,h₂.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))⟩


theorem exists_moving_block :
    ∃ G : IonProductGap, ∀ A : ℝ, ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D)
      (H : IonResolvent g.molecule) {K : ℝ} (T : AtomicTrial (D/8) K), Accurate T A →
      Module.finrank ℂ (G.block g H) = 6 ∧
      ∀ z : G.block g H, ∃ c : (Fin 2 ↪ Fin 3) → ℂ, (∑ a, ‖c a‖) ≤ 12 * ‖z‖ ∧
        ‖(∑ a, c a • movingWave g T a) - (z : IonSpace)‖ ≤
          12 * ‖z‖ * (G.movingConstant A / D^2) := by
  obtain ⟨G,hG⟩ := exists_ionProductGap_distinct
  refine ⟨G,fun A => ?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (384*G.R),
    eventually_ge_atTop (12*G.movingConstant A)] with D hd hD hh g H K T ht
  have hp : 0 < D := by linarith
  have hs : G.movingConstant A / D^2 ≤ 1/12 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hle := G.vacancy_block_finrank_le g H (hG g hD)
  exact ⟨le_antisymm hle (G.moving_lower g H T hp hD ht hs),
    G.moving_approximation g H T hp hD ht hs hle⟩

end MolecularGround.Fractional.Trimer.IonProductGap
