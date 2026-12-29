module

public import MolecularGround.Fractional.TrimerIonMovingProjection
public import MolecularGround.Fractional.TrimerPhysicalMixture

/-! The normalized spatial mode of the supplied physical ion. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.PhysicalPair

open AtomicProfile IonProductGap

variable {D A K : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)

def ionMode : IonSpace :=
  √2 • (P.ion.hasH1Gradient ![0,1]).memLp.toLp _

lemma ionMode_ae : ∀ᵐ y, P.ionMode y = √2 • P.ion.ψ ![0,1] y := by
  let h := (P.ion.hasH1Gradient ![0,1]).memLp
  unfold ionMode
  filter_upwards [Lp.coeFn_smul (√2) (h.toLp _),h.coeFn_toLp] with y hy he
  rw [hy,Pi.smul_apply,he]

lemma ionMode_norm : ‖P.ionMode‖ = 1 := by
  have hm := P.hi.1.1
  change (∑ σ, ∫ y, ‖P.ion.ψ σ y‖^2) = 1 at hm
  have h₀ (σ : Spins 2) (h : σ 0 = σ 1) : (∫ y, ‖P.ion.ψ σ y‖^2) = 0 :=
    integral_eq_zero_of_ae ((P.hi.2.1 σ h).mono fun _ hx => by simp [hx])
  have h₁ : (∫ y, ‖P.ion.ψ ![1,0] y‖^2) = ∫ y, ‖P.ion.ψ ![0,1] y‖^2 :=
    integral_congr_ae (P.hi.2.2.mono fun _ hx => by simp [hx])
  have hu : (Finset.univ : Finset (Spins 2)) = {![0,0], ![0,1], ![1,0], ![1,1]} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton,h₀ _ rfl,h₀ ![1,1] rfl,h₁] at hm
  have he : ‖P.ionMode‖^2 = 1 := by
    rw [ionMode,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (by norm_num),Lp.norm_toLp,
      toReal_eLpNorm_sq (P.ion.hasH1Gradient ![0,1]).memLp]
    linarith
  nlinarith [norm_nonneg P.ionMode]

lemma ionMode_real : ∀ᵐ y, (P.ionMode y).im = 0 := by
  filter_upwards [P.ionMode_ae] with y hy
  rw [hy]
  simp [Complex.real_smul,P.real_ion]

lemma ionMode_symmetric (τ : Equiv.Perm (Fin 2)) :
    ∀ᵐ y, P.ionMode (permute τ y) = P.ionMode y := by
  have horbit : ∀ p : Equiv.Perm (Fin 2), p = 1 ∨ p = Equiv.swap 0 1 := by decide
  rcases horbit τ with rfl | h
  · exact ae_of_all _ fun _ => rfl
  have hp : ![0,1] ∘ τ = (![1,0] : Spins 2) := by rw [h];decide
  have hs : Equiv.Perm.sign τ = -1 := by rw [h,Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1)]
  filter_upwards [P.ionMode_ae,(measurePreserving_permute τ).quasiMeasurePreserving.ae P.ionMode_ae,
    P.ion.antisymmetric τ ![0,1], (measurePreserving_permute τ).quasiMeasurePreserving.ae P.hi.2.2]
    with y hy hz h₁ h₂
  rw [hp,hs] at h₁
  rw [hz,hy,h₂,h₁]
  simp

lemma ionMode_mem (G : IonProductGap) (H : IonResolvent g.molecule)
    (hD : 384*G.R ≤ D) (he : P.ion.energy ≤ -1) :
    P.ionMode ∈ G.block g H := by
  have : FiniteDimensional ℂ (G.block g H) := G.block_finite g H hD
  let σ : Spins 2 := ![0,1]
  let u := P.ion.ψ σ
  let U := (P.ion.hasH1Gradient σ).memLp.toLp u
  let l := fun y => (2 * (g.molecule.coulombEnergy y - P.ion.energy)) • u y
  have hu : HasH2Laplacian u (P.ion.grad σ) l :=
    (P.ion.hasH1Gradient σ).hasH2Laplacian_of_equation fun _ hη =>
      P.ion.equation P.hi.1.2.le P.hi.1.excess_eq_zero σ hη
  have hf : (P.ion.energy+H.c) • U =ᵐ[volume] g.molecule.shifted (-H.c) u l := by
    filter_upwards [Lp.coeFn_smul (P.ion.energy+H.c) U,
      (P.ion.hasH1Gradient σ).memLp.coeFn_toLp] with y hy hx
    change U y = u y at hx
    rw [hy,Pi.smul_apply,hx]
    simp only [Molecule.shifted,l]
    module
  have hb := G.projection_bound g H
    (H.inverse (P.ion.hasH1Gradient σ).memLp.coeFn_toLp hu hf) P.ion.energy
  change _ * ‖(G.block g H)ᗮ.starProjection U‖ ≤ ‖(P.ion.energy+H.c) • U - (P.ion.energy+H.c) • U‖ at hb
  rw [sub_self,norm_zero] at hb
  have hz := norm_eq_zero.mp ((nonpos_of_mul_nonpos_right hb
    (by linarith [G.margin_pos])).antisymm (norm_nonneg _))
  rw [Submodule.starProjection_orthogonal_val,sub_eq_zero] at hz
  have hm : U ∈ G.block g H := (G.block g H).starProjection_eq_self_iff.mp hz.symm
  exact (G.block g H).smul_mem (√2:ℂ) hm

def singletAmplitude (σ : Spins 2) : ℝ :=
  if σ = ![0,1] then 1/√2 else if σ = ![1,0] then -(1/√2) else 0

lemma ionMode_reconstruct (σ : Spins 2) :
    ∀ᵐ y, P.ion.ψ σ y = singletAmplitude σ • P.ionMode y := by
  have hh : ∀ σ : Spins 2, σ = ![0,1] ∨ σ = ![1,0] ∨ σ 0 = σ 1 := by decide
  rcases hh σ with rfl|rfl|hσ
  · filter_upwards [P.ionMode_ae] with y hy
    rw [hy,singletAmplitude,ite_eq_left rfl,smul_smul,one_div,inv_mul_cancel₀ (by positivity),one_smul]
  · filter_upwards [P.ionMode_ae,P.hi.2.2] with y hy he
    rw [hy,singletAmplitude,ite_eq_right (by decide),ite_eq_left rfl,smul_smul,neg_mul,one_div,
      inv_mul_cancel₀ (by positivity),neg_smul,one_smul,he,neg_neg]
  · have h₁ : σ ≠ ![0,1] := by intro h;subst σ;revert hσ;decide
    have h₂ : σ ≠ ![1,0] := by intro h;subst σ;revert hσ;decide
    filter_upwards [P.hi.2.1 σ hσ] with y hy
    simp [hy,singletAmplitude,h₁,h₂]

variable (T : AtomicTrial (D/8) K)

def vacancyAmplitude (a : Fin 2 ↪ Fin 3) : ℝ :=
  (⟪movingWave g T a,P.ionMode⟫_ℂ).re

lemma vacancyAmplitude_complex (a : Fin 2 ↪ Fin 3) :
    (P.vacancyAmplitude T a : ℂ) = ⟪movingWave g T a,P.ionMode⟫_ℂ := by
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im,← RCLike.im_eq_complex_im,L2.inner_def,← integral_im
    (L2.integrable_inner (𝕜 := ℂ) (movingWave g T a) P.ionMode)]
  symm
  refine integral_eq_zero_of_ae ?_
  filter_upwards [P.ionMode_real,(T.ionProduct_mem g a).coeFn_toLp] with y hy hh
  change movingWave g T a y = _ at hh
  rw [hh]
  simp [AtomicTrial.ionProduct,cellProbe,Fin.prod_univ_two,AtomicTrial.site,
    RCLike.inner_apply,hy]

lemma vacancyAmplitude_reorder (a : Fin 2 ↪ Fin 3) (τ : Equiv.Perm (Fin 2)) :
    P.vacancyAmplitude T (τ.toEmbedding.trans a) = P.vacancyAmplitude T a := by
  have he : ⟪movingWave g T (τ.toEmbedding.trans a),P.ionMode⟫_ℂ =
      ⟪movingWave g T a,P.ionMode⟫_ℂ := by
    rw [inner_eq_integral_of_ae (movingWave_ae g T _) Filter.EventuallyEq.rfl,
      inner_eq_integral_of_ae (movingWave_ae g T _) Filter.EventuallyEq.rfl,
      ← (measurePreserving_permute τ).integral_comp (by
        rw [← funext (permuteL_apply τ)]
        exact (permuteL τ).toHomeomorph.measurableEmbedding)]
    apply integral_congr_ae
    filter_upwards [P.ionMode_symmetric τ] with y hy
    rw [hy]
    congr 1
    exact Equiv.prod_comp τ (fun i => T.site (g.position (a i)) (pos y i))
  exact congrArg Complex.re he

def compactIon : IonSpace := ∑ a, (P.vacancyAmplitude T a : ℂ) • movingWave g T a

lemma compactIon_orthogonal (hd : 0 < D) (a : Fin 2 ↪ Fin 3) :
    ⟪movingWave g T a,P.ionMode-P.compactIon T⟫_ℂ = 0 := by
  rw [inner_sub_right,compactIon,(moving_orthonormal g T hd).inner_right_sum _
    (Finset.mem_univ _),P.vacancyAmplitude_complex,sub_self]

lemma compactIon_best (hd : 0 < D) (c : (Fin 2 ↪ Fin 3) → ℂ) :
    ‖P.ionMode-P.compactIon T‖ ≤ ‖(∑ a, c a • movingWave g T a) - P.ionMode‖ := by
  let u := ∑ a, c a • movingWave g T a
  have ho : ⟪P.compactIon T - u,P.ionMode-P.compactIon T⟫_ℂ = 0 := by
    rw [inner_sub_left]
    conv_lhs => lhs; lhs; rw [compactIon]
    unfold u
    simp only [sum_inner,inner_smul_left,P.compactIon_orthogonal T hd,mul_zero,
      Finset.sum_const_zero,sub_self]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [show P.compactIon T - u + (P.ionMode-P.compactIon T) = P.ionMode-u by abel,
    norm_sub_rev P.ionMode u] at he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [← sq] at he
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq he.symm

lemma compactIon_mass (hd : 0 < D) :
    ‖P.ionMode - P.compactIon T‖^2 + (∑ a, P.vacancyAmplitude T a ^ 2) = 1 := by
  have ho : ⟪P.compactIon T,P.ionMode-P.compactIon T⟫_ℂ = 0 := by
    conv_lhs => lhs; rw [compactIon]
    simp only [sum_inner,inner_smul_left,P.compactIon_orthogonal T hd,mul_zero,
      Finset.sum_const_zero]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  simp only [← sq,add_sub_cancel,P.ionMode_norm,one_pow] at he
  have hs : ‖P.compactIon T‖^2 = ∑ a, P.vacancyAmplitude T a^2 := by
    have ht := (moving_orthonormal g T hd).inner_sum
      (fun a => (P.vacancyAmplitude T a : ℂ)) (fun a => (P.vacancyAmplitude T a : ℂ)) Finset.univ
    change ⟪P.compactIon T,P.compactIon T⟫_ℂ = _ at ht
    rw [inner_self_eq_norm_sq_to_K] at ht
    apply Complex.ofReal_injective
    push_cast
    simpa [sq] using ht
  linarith

theorem eventually_compactIon (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop, ∀ {g : EquilateralTrimer D} (P : PhysicalPair g)
      {K : ℝ} (T : AtomicTrial (D/8) K), Accurate T A →
      ‖P.ionMode-P.compactIon T‖ ≤ C/D^2 := by
  obtain ⟨G,hG⟩ := exists_moving_block
  obtain ⟨D₀,hD₀,hE⟩ := low_sector_upper (ε := 1) (by norm_num)
  have hpos : 0 ≤ G.movingConstant A := div_nonneg (sqrt_nonneg _) G.margin_pos.le
  refine ⟨12*G.movingConstant A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop D₀,eventually_ge_atTop (384*G.R),hG A]
    with D hd hD hh g P K T ht
  have hp := hD₀.trans_le hd
  have he := (hE D hd g).1
  rw [← P.hi.1.2,EReal.coe_le_coe_iff] at he
  have hi : P.ion.energy ≤ -1 := by
    rw [show (3:ℝ)/D = 3*(1/D) by ring] at he
    linarith [show 0 ≤ 1/D by positivity]
  obtain ⟨H⟩ := exists_ionResolvent g.molecule
  let z : G.block g H := ⟨P.ionMode,P.ionMode_mem G H hD hi⟩
  obtain ⟨c,_,hc⟩ := (hh g H T ht).2 z
  rw [show ‖z‖ = 1 from P.ionMode_norm] at hc
  exact (P.compactIon_best T hp c).trans (hc.trans_eq (by ring))

end MolecularGround.Fractional.Trimer.PhysicalPair
