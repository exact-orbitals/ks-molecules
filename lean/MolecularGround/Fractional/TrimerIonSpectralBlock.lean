module

public import MolecularGround.Fractional.TrimerSpectralCount
public import MolecularGround.Fractional.TrimerIonProductGap
public import MolecularGround.Fractional.TrimerSpectralFloor

/-! The exact low spectral space of the two-electron Coulomb Hamiltonian. -/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

abbrev IonSpace := Lp ℂ 2 (volume : Measure (Config 2))

/-- A positive bounded inverse with its strong equation on the scalar
configuration space. No electron statistics enter this construction. -/
structure IonResolvent (mol : Molecule) where
  c : ℝ
  cpos : 0 < c
  c_le : 2 ≤ c
  B : IonSpace →L[ℂ] IonSpace
  positive : B.IsPositive
  norm_le : ‖B‖ ≤ 2 / c
  solves : ∀ f : IonSpace, ∃ g l, HasH2Laplacian (B f) g l ∧
    ∀ x, mol.shifted (-c) (B f) l x = f x

theorem exists_ionResolvent (mol : Molecule) : Nonempty (IonResolvent mol) := by
  obtain ⟨C,hC,h⟩ := exists_coulomb_bound mol 2
  have hV (f : Config 2 → ℂ) (g : Fin 2 × Fin 3 → Config 2 → ℂ) (hg : HasH1Gradient f g) :
      MemLp (fun y => spatialAttraction mol y • f y) 2 volume ∧
      (∫ y, ‖spatialAttraction mol y • f y‖ ^ 2) ≤ C * ∑ i, ∫ y, ‖g i y‖ ^ 2 := by
    simp only [spatialAttraction, neg_smul, norm_neg]
    exact ⟨(hg.memLp_coulombEnergy_smul (mol := mol)).neg, h _ _ hg⟩
  obtain ⟨B,hB,hn,hf⟩ := exists_spatialOperator ℂ hC hV (c := 2+2*C) (by linarith)
  refine ⟨⟨2+2*C, by positivity, by linarith, B, hB, hn, fun f => ?_⟩⟩
  obtain ⟨g,hg⟩ := hf f
  refine ⟨g, _, hg.hasH2Laplacian (Lp.memLp f), fun x => ?_⟩
  simp only [Molecule.shifted, spatialAttraction]
  module

theorem IonResolvent.injective (H : IonResolvent mol) : Function.Injective H.B := by
  intro f g he
  let x := f - g
  have hx : H.B x = 0 := by unfold x; rw [map_sub, he, sub_self]
  obtain ⟨G,l,hl,hs⟩ := H.solves x
  have h0 : H.B x =ᵐ[volume] (fun _ => (0:ℂ)) := by
    rw [hx]
    exact Lp.coeFn_zero _ _ _
  have hzero : l =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hl.memLp_laplacian.locallyIntegrable one_le_two) fun η hη hc => ?_
    rw [← hl.weak _ ⟨hη,hc⟩, ← integral_zero (Config 2) ℂ]
    apply integral_congr_ae
    filter_upwards [h0] with y hy
    simp [hy]
  apply sub_eq_zero.mp
  change x = 0
  apply Lp.ext
  filter_upwards [h0, hzero, Lp.coeFn_zero ℂ 2 (volume : Measure (Config 2))] with y hy hz _
  rw [← hs y]
  simp [Molecule.shifted,hy,hz]

namespace IonResolvent

variable {mol : Molecule} (H : IonResolvent mol)

lemma re_pair {F U : IonSpace} {f u : Config 2 → ℂ}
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

lemma form_identity {F U : IonSpace} {u l : Config 2 → ℂ}
    {du : Fin 2 × Fin 3 → Config 2 → ℂ} (hu : U =ᵐ[volume] u)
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

lemma inverse {F U : IonSpace} {u l : Config 2 → ℂ}
    {du : Fin 2 × Fin 3 → Config 2 → ℂ} (hu : U =ᵐ[volume] u)
    (h : HasH2Laplacian u du l) (he : F =ᵐ[volume] mol.shifted (-H.c) u l) :
    H.B F = U := by
  have hp (w : IonSpace) : (⟪H.B F,w⟫_ℂ).re = (⟪U,w⟫_ℂ).re := by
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

end IonResolvent

section ShiftedForm

variable {mol : Molecule} {A : ℝ} {u l w f : Config 2 → ℂ}
    {du dw : Fin 2 × Fin 3 → Config 2 → ℂ}

theorem ion_shifted_energy_sub_of_source (hu : HasH2Laplacian u du l)
    (he : mol.shifted A u l =ᵐ[volume] f)
    (hf : MemLp f 2 volume) (hw : HasH1Gradient w dw) :
    energyForm mol (fun x => w x - u x) (fun i x => dw i x - du i x) -
      A * (∫ x, ‖w x - u x‖ ^ 2) = energyForm mol w dw - A * (∫ x, ‖w x‖ ^ 2) -
        ∫ x, ⟪f x, w x + w x - u x⟫_ℝ := by
  have hz := hw.sub hu.hasH1Gradient
  have hv := (hw.add hw).sub hu.hasH1Gradient
  have hk (i) := integrable_inner_of_memLp (hu.hasH1Gradient.memLp_gradient i) (hv.memLp_gradient i)
  have hl := integrable_inner_of_memLp hu.memLp_laplacian hv.memLp
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hk i)
  have h₁ := (hw.integrable_kinetic.add (hw.integrable_coulomb mol)).sub
    (hw.integrable_sq.const_mul A)
  have h₂ := (hz.integrable_kinetic.add (hz.integrable_coulomb mol)).sub
    (hz.integrable_sq.const_mul A)
  have h := hu.integral_inner_gradient hv
  rw [← integral_finsetSum _ (fun i _ => hk i), eq_neg_iff_add_eq_zero] at h
  have hi := integrable_inner_of_memLp hf hv.memLp
  apply eq_of_sub_eq_zero
  rw [show energyForm mol (fun x => w x-u x) (fun i x => dw i x-du i x) -
      A * (∫ x, ‖w x-u x‖^2) -
      (energyForm mol w dw - A * (∫ x, ‖w x‖^2) -
        ∫ x, ⟪f x, w x+w x-u x⟫_ℝ) =
      (energyForm mol (fun x => w x-u x) (fun i x => dw i x-du i x) -
        A * (∫ x, ‖w x-u x‖^2) -
        (energyForm mol w dw - A * (∫ x, ‖w x‖^2))) +
          ∫ x, ⟪f x,w x+w x-u x⟫_ℝ by abel]
  refine Eq.trans ?_ ((congrArg (fun z : ℝ => (-(1/2:ℝ)) * z) h).trans (mul_zero _))
  erw [energyForm, energyForm, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hz.integrable_kinetic.add (hz.integrable_coulomb mol))
      (hz.integrable_sq.const_mul A),
    ← integral_sub (hw.integrable_kinetic.add (hw.integrable_coulomb mol))
      (hw.integrable_sq.const_mul A),
    ← integral_sub h₂ h₁, ← integral_add (h₂.sub h₁) hi, ← integral_add hsum hl,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  have hp := congrArg (fun z : ℂ => ⟪z, w x + w x - u x⟫_ℝ) hx
  simp only [Molecule.shifted, inner_add_left, real_inner_smul_left,
    inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq] at hp
  simp only [Pi.add_apply, Pi.sub_apply]
  simp only [norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq,
    fun i => real_inner_comm (dw i x) (du i x)]
  rw [real_inner_comm (w x) (u x)] at hp
  linarith

end ShiftedForm

namespace IonProductGap

open LowSpectrum

variable {D : ℝ} (g : EquilateralTrimer D) (G : IonProductGap) (H : IonResolvent g.molecule)

abbrev block := low H.B (H.c+(-1+G.margin))

def productWave (a : Fin 2 → Fin 3) : IonSpace := (G.trial.ionProduct_mem g a).toLp _

/-- Taking the nine localized overlaps after applying the inverse is injective
on the whole positive spectral range, prior to assuming finite dimension. -/
def overlapMap : G.block g H →ₗ[ℂ] ((Fin 2 → Fin 3) → ℂ) where
  toFun x π := ⟪G.productWave g π,H.B x⟫_ℂ
  map_add' x y := by ext i : 1; simp [inner_add_right]
  map_smul' a y := by ext i : 1; simp [inner_smul_right]

theorem overlap_injective (hD : 384*G.R ≤ D) : Function.Injective (G.overlapMap g H) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  by_contra hne
  have hn : (x : IonSpace) ≠ 0 := fun h => hne (Subtype.ext h)
  have hp := polynomial_pos H.B (H.c+(-1+G.margin)) H.positive x.property hn
  rw [polynomial_value _ _ H.positive] at hp
  obtain ⟨du,l,hu,he⟩ := H.solves x
  have hq := H.form_identity (U := H.B x) (F := x) .rfl hu
    (ae_of_all _ fun y => (he y).symm)
  have ho (π : (Fin 2 → Fin 3)) : (∫ y, ⟪G.trial.ionProduct g π y,H.B x y⟫_ℂ) = 0 := by
    rw [← inner_eq_integral_of_ae ((G.trial.ionProduct_mem g π).coeFn_toLp) (Filter.EventuallyEq.rfl
      (f := ⇑(H.B x)))]
    exact congrFun hx π
  have hb := G.offProducts g hD hu.hasH1Gradient ho
  have hm : (∫ y, ‖H.B x y‖^2) = ‖H.B x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hm] at hb
  linarith

theorem block_finite (hD : 384*G.R ≤ D) : FiniteDimensional ℂ (G.block g H) :=
  FiniteDimensional.of_injective _ (G.overlap_injective g H hD)

theorem block_finrank_le (hD : 384*G.R ≤ D) : Module.finrank ℂ (G.block g H) ≤ 9 := by
  have := G.block_finite g H hD
  have he := LinearMap.finrank_le_finrank_of_injective (G.overlap_injective g H hD)
  simpa using he

theorem block_invariant : ∀ x ∈ G.block g H, H.B x ∈ G.block g H :=
  fun _ hx => invariant _ _ hx

theorem block_symmetric :
    (H.B.toLinearMap.restrict (G.block_invariant g H)).IsSymmetric :=
  H.positive.isSymmetric.restrict_invariant _

theorem eigenmode (v : G.block g H) (hv : ‖v‖ = 1) (r : ℝ)
    (he : H.B v = (r : ℂ) • (v : IonSpace)) :
    r⁻¹ - H.c < (-1+G.margin) ∧
    ∃ du l, HasH2Laplacian (v : IonSpace) du l ∧
      g.molecule.shifted (r⁻¹ - H.c) (v : IonSpace) l =ᵐ[volume] 0 := by
  let V : IonSpace := v
  have hn : ‖V‖ = 1 := hv
  have hv' : V ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have hr : r ≠ 0 := by
    intro h
    apply hv'
    apply H.injective
    change H.B v = _
    rw [he,h,Complex.ofReal_zero,zero_smul,map_zero]
  let x := (↑(r⁻¹) : ℂ) • V
  have hB : H.B x = V := by
    change H.B ((↑(r⁻¹) : ℂ) • (v : IonSpace)) = _
    rw [map_smul,he,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hr,Complex.ofReal_one,one_smul]
  have hx : x ∈ G.block g H := (G.block g H).smul_mem _ v.property
  have hne : x ≠ 0 := fun h => hv' (hB.symm.trans (by rw [h,map_zero]))
  have hp := LowSpectrum.polynomial_pos H.B (H.c + (-1+G.margin)) H.positive hx hne
  rw [LowSpectrum.polynomial_value _ _ H.positive,hB,hn] at hp
  have hi : (⟪x,V⟫_ℂ).re = r⁻¹ := by
    unfold x
    rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,hn]
    simp
  constructor
  · rw [hi] at hp
    linarith
  obtain ⟨du,l,hu,hl⟩ := H.solves x
  rw [hB] at hu hl
  refine ⟨du,l,hu,?_⟩
  have hae : x =ᵐ[volume] fun y => r⁻¹ • V y := by
    have h : x = r⁻¹ • V := (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
    rw [h]
    exact Lp.coeFn_smul _ _
  filter_upwards [hae] with y hy
  have h := (hl y).trans hy
  change g.molecule.shifted (r⁻¹-H.c) V l y = 0
  unfold Molecule.shifted at *
  rw [show g.molecule.coulombEnergy y - (r⁻¹ - H.c) =
    (g.molecule.coulombEnergy y - -H.c) - r⁻¹ by ring,sub_smul,← add_sub_assoc,h,sub_self]

theorem exists_block_basis (hD : 384*G.R ≤ D) :
    ∃ m : ℕ, m ≤ 9 ∧ ∃ b : OrthonormalBasis (Fin m) ℂ (G.block g H), ∃ r : Fin m → ℝ,
      ∀ i, H.B (b i) = (r i : ℂ) • (b i : IonSpace) := by
  have := G.block_finite g H hD
  have hs := G.block_symmetric g H
  refine ⟨Module.finrank ℂ (G.block g H), G.block_finrank_le g H hD,
    hs.eigenvectorBasis rfl,hs.eigenvalues rfl,fun i => ?_⟩
  exact congrArg Subtype.val (hs.apply_eigenvectorBasis rfl i)

theorem off_block {x : IonSpace} (hx : x ∈ (G.block g H)ᗮ) :
    (H.c - 1 + G.margin) * ‖H.B x‖^2 ≤ (⟪x,H.B x⟫_ℂ).re := by
  have h := polynomial_nonpos _ _ H.positive (low_kernel H.B (H.c + (-1+G.margin)) hx)
  rw [polynomial_value _ _ H.positive] at h
  rw [show H.c-1+G.margin = H.c+(-1+G.margin) by ring]
  exact sub_nonpos.mp h

theorem level_le_eigen_tail : -1+G.margin ≤ -7/8 := by
  have hR := G.radius
  unfold margin
  have hp : 0 < 16*G.R := by positivity
  have h := (div_le_iff₀ hp).2 (by linarith : (1:ℝ) ≤ 1/8*(16*G.R))
  linarith

theorem eventually_c_add_ionEnergy_nonneg :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (H : IonResolvent g.molecule)
      (ion : State g.molecule 2), ion.IsGround → 0 ≤ ion.energy + H.c := by
  obtain ⟨D₀, hD₀, hD⟩ := low_sector_lower (ε := 1) (by norm_num)
  filter_upwards [eventually_ge_atTop D₀,eventually_ge_atTop (4:ℝ)] with D hD₁ hD₂ g H ion hi
  have h := (hD D hD₁ g).1
  rw [← hi.2, EReal.coe_le_coe_iff] at h
  have hd : 0 < D := by linarith
  have hb : 4/D ≤ 1 := (div_le_one hd).2 hD₂
  rw [show -1-3/D-1/D = -1-4/D by ring] at h
  linarith [H.c_le]

end IonProductGap

end MolecularGround.Fractional.Trimer
