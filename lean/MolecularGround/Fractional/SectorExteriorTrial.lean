module

public import MolecularGround.Analysis.Threshold
public import MolecularGround.Analysis.Exchange
public import MolecularGround.Analysis.Factors
public import MolecularGround.Fractional.FockIntegerEnergyInputs

/-!
# A separated exterior particle

A tagged tensor gains the kinetic energy of the new orbital and at most
the reciprocal separation times the number of interior electrons.
-/

open MeasureTheory Equiv
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- If the exterior electron is at least distance `d` from every interior
electron, its increase of the Coulomb potential is at most `n / d`. -/
lemma coulombEnergy_le_staying_add_separation {mol : Molecule} {n : ℕ}
    (j : Fin (n + 1)) (x : Config (n + 1)) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ i, d ≤ dist (pos x j) (pos ((oneLeaves j).staying x) i)) :
    mol.coulombEnergy x ≤ mol.coulombEnergy ((oneLeaves j).staying x) + (n : ℝ) / d := by
  have heq := coulombEnergy_sub_staying mol (oneLeaves j) x
  let r (i : Fin n) := 1 / dist (pos x j) (pos ((oneLeaves j).staying x) i)
  have hr : ∑ i, r i ≤ (n : ℝ) / d := by
    calc
      ∑ i, r i ≤ ∑ _ : Fin n, 1 / d :=
        Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le hd (hsep i)
      _ = (n : ℝ) / d := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hv : 0 ≤ mol.potential (pos x j) :=
    Finset.sum_nonneg fun i _ => div_nonneg (mol.charge_pos i).le dist_nonneg
  have he : ∀ i : Fin n, pos x ((oneLeaves j) (.inr i)) = pos ((oneLeaves j).staying x) i :=
    fun i => ((oneLeaves j).pos_staying x i).symm
  simp only [oneLeaves_inl, he, (oneLeaves j).pos_leaving, Fin.sum_univ_one,
    ↓reduceIte, zero_add, dist_comm _ (pos x j)] at heq
  change mol.coulombEnergy x - _ = -mol.potential (pos x j) +
    1 / 2 * ((∑ i, r i) + ∑ i, r i) at heq
  linarith

private def exteriorSign {n : ℕ} (π : Perm (Fin n)) : ℂ :=
  ((Perm.sign π : ℤ) : ℂ)

private lemma exteriorSign_sq {n : ℕ} (π : Perm (Fin n)) :
    exteriorSign π * exteriorSign π = 1 := by
  rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [exteriorSign, h]

section Tensor

variable {n : ℕ} (j : Fin (n + 1))

/-- One labeled exterior orbital and an arbitrary interior wave component. -/
def sectorExteriorTensor (w : Config 1 → ℝ) (u : Config n → ℂ) (x : Config (n + 1)) : ℂ :=
  w ((oneLeaves j).leaving x) • u ((oneLeaves j).staying x)

lemma isTest_sectorExteriorTensor {w : Config 1 → ℝ} {u : Config n → ℂ}
    (hw : IsTest w) (hu : IsTest u) : IsTest (sectorExteriorTensor j w u) := by
  let e := oneLeaves j
  refine ⟨(hw.smooth.comp e.leavingL.contDiff).smul (hu.smooth.comp e.stayingL.contDiff), ?_⟩
  have hc : IsCompact ((fun p : Config 1 × Config n => e.join p.1 p.2) ''
      (tsupport w ×ˢ tsupport u)) :=
    (hw.compact.isCompact.prod hu.compact.isCompact).image
      (e.joinL.continuous.comp (WithLp.prod_continuous_toLp 2 _ _))
  refine HasCompactSupport.intro hc fun x hx => ?_
  by_contra hu'
  have hw' : w (e.leaving x) ≠ 0 := fun hz => hu' (by simp [sectorExteriorTensor, e, hz])
  have hf' : u (e.staying x) ≠ 0 := fun hz => hu' (by simp [sectorExteriorTensor, e, hz])
  exact hx ⟨(e.leaving x, e.staying x), ⟨subset_tsupport _ hw', subset_tsupport _ hf'⟩,
    e.join_leaving_staying x⟩

private lemma sectorExteriorTensor_partialDeriv {w : Config 1 → ℝ} {u : Config n → ℂ}
    (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ ∞ u) (x : Config (n + 1)) :
    (∀ a : Fin 1 × Fin 3, partialDeriv ((oneLeaves j) (.inl a.1), a.2)
      (sectorExteriorTensor j w u) x =
      partialDeriv a w ((oneLeaves j).leaving x) • u ((oneLeaves j).staying x)) ∧
    ∀ p : Fin n × Fin 3, partialDeriv ((oneLeaves j) (.inr p.1), p.2)
      (sectorExteriorTensor j w u) x =
      w ((oneLeaves j).leaving x) • partialDeriv p u ((oneLeaves j).staying x) := by
  let e := oneLeaves j
  have hdw : DifferentiableAt ℝ (fun z => w (e.leaving z)) x :=
    (contDiff_leaving (e := e) hw).differentiable (by simp) x
  have hdu : DifferentiableAt ℝ (fun z => u (e.staying z)) x :=
    (hu.comp e.stayingL.contDiff).differentiable (by simp) x
  have hf (p : Fin (n + 1) × Fin 3) :
      partialDeriv p (fun z => u (e.staying z)) x =
      fderiv ℝ u (e.staying x) (e.staying (EuclideanSpace.single p 1)) := by
    have h := (hu.differentiable (by simp) (e.staying x)).hasFDerivAt.comp x
      e.stayingL.hasFDerivAt
    exact congrArg (fun A : Config (n + 1) →L[ℝ] ℂ => A (EuclideanSpace.single p 1)) h.fderiv
  constructor
  · intro p
    unfold sectorExteriorTensor
    rw [partialDeriv_smul hdw hdu, e.partialDeriv_leaving_inl hw, hf,
      e.staying_single_inl, map_zero, smul_zero, zero_add]
  · intro p
    unfold sectorExteriorTensor
    rw [partialDeriv_smul hdw hdu, e.partialDeriv_leaving_inr hw, hf,
      e.staying_single_inr, zero_smul, add_zero]
    rfl

private lemma measurableEmbedding_sectorJoin :
    MeasurableEmbedding (fun p : Config 1 × Config n => (oneLeaves j).join p.1 p.2) := by
  let e := oneLeaves j
  have hc : Continuous (fun p : Config 1 × Config n => e.join p.1 p.2) :=
    e.joinL.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)
  exact hc.measurableEmbedding fun p q h =>
    Prod.ext (by simpa only [e.leaving_join] using congrArg e.leaving h)
      (by simpa only [e.staying_join] using congrArg e.staying h)

private lemma integral_leaving_mul_staying (f : Config 1 → ℝ) (g : Config n → ℝ) :
    (∫ x, f ((oneLeaves j).leaving x) * g ((oneLeaves j).staying x)) =
      (∫ X, f X) * (∫ y, g y) := by
  rw [← (oneLeaves j).measurePreserving_join.integral_comp (measurableEmbedding_sectorJoin j)]
  simp only [(oneLeaves j).leaving_join, (oneLeaves j).staying_join,
    Measure.volume_eq_prod]
  exact integral_prod_mul f g

/-- Norm of the product across the labeled split. -/
lemma integral_sq_sectorExteriorTensor (w : Config 1 → ℝ) (u : Config n → ℂ) :
    (∫ x, ‖sectorExteriorTensor j w u x‖ ^ 2) =
      (∫ X, w X ^ 2) * (∫ y, ‖u y‖ ^ 2) := by
  simp only [sectorExteriorTensor, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact integral_leaving_mul_staying j (fun X => w X ^ 2) (fun y => ‖u y‖ ^ 2)

/-- Kinetic energy of the labeled product before antisymmetrization. -/
lemma integral_kinetic_sectorExteriorTensor {w : Config 1 → ℝ} {u : Config n → ℂ}
    (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ ∞ u) :
    (∑ p, ∫ x, ‖partialDeriv p (sectorExteriorTensor j w u) x‖ ^ 2) =
      (∑ p, ∫ X, partialDeriv p w X ^ 2) * (∫ y, ‖u y‖ ^ 2) +
      (∫ X, w X ^ 2) * ∑ p, ∫ y, ‖partialDeriv p u y‖ ^ 2 := by
  rw [(oneLeaves j).sum_coordinates, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [(sectorExteriorTensor_partialDeriv j hw hu _).1 p, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    exact integral_leaving_mul_staying j (fun X => partialDeriv p w X ^ 2) (fun y => ‖u y‖ ^ 2)
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [(sectorExteriorTensor_partialDeriv j hw hu _).2 p, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    exact integral_leaving_mul_staying j (fun X => w X ^ 2) (fun y => ‖partialDeriv p u y‖ ^ 2)

/-- Energy bound for the smooth labeled product. The separation condition is
needed only where the density of that product is nonzero. -/
lemma energyForm_sectorExteriorTensor_le {mol : Molecule} {w : Config 1 → ℝ} {u : Config n → ℂ}
    (hw : IsTest w) (hu : IsTest u) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ x, sectorExteriorTensor j w u x ≠ 0 → ∀ i,
      d ≤ dist (pos x j) (pos ((oneLeaves j).staying x) i)) :
    energyForm mol (sectorExteriorTensor j w u)
        (fun p => partialDeriv p (sectorExteriorTensor j w u)) ≤
      (∫ X, w X ^ 2) * energyForm mol u (fun p => partialDeriv p u) +
        (1 / 2 * (∑ p, ∫ X, partialDeriv p w X ^ 2) + (n : ℝ) / d * (∫ X, w X ^ 2)) *
          (∫ y, ‖u y‖ ^ 2) := by
  let e := oneLeaves j
  let v := sectorExteriorTensor j w u
  let c : ℝ := (n : ℝ) / d
  let g (y : Config n) := (mol.coulombEnergy y + c) * ‖u y‖ ^ 2
  have hw2 : Integrable fun X => w X ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hw.hasH1Gradient.integrable_sq
  have hg : Integrable g := ((hu.hasH1Gradient.integrable_coulomb mol).add
    (hu.hasH1Gradient.integrable_sq.const_mul c)).congr (ae_of_all _ fun y => by
      simp only [g, add_mul, Pi.add_apply])
  have hf : Integrable fun x => w (e.leaving x) ^ 2 * g (e.staying x) := by
    rw [← e.measurePreserving_join.integrable_comp_emb (measurableEmbedding_sectorJoin j)]
    simpa only [Function.comp_def, e.leaving_join, e.staying_join, Measure.volume_eq_prod] using
      hw2.mul_prod hg
  have hv := (isTest_sectorExteriorTensor j hw hu).hasH1Gradient
  have hle : (∫ x, mol.coulombEnergy x * ‖v x‖ ^ 2) ≤
      (∫ X, w X ^ 2) * ((∫ y, mol.coulombEnergy y * ‖u y‖ ^ 2) + c * ∫ y, ‖u y‖ ^ 2) := by
    calc
      (∫ x, mol.coulombEnergy x * ‖v x‖ ^ 2) ≤
          ∫ x, w (e.leaving x) ^ 2 * g (e.staying x) := by
        refine integral_mono (hv.integrable_coulomb mol) hf fun x => ?_
        have hfx : w (e.leaving x) ^ 2 * g (e.staying x) =
            (mol.coulombEnergy (e.staying x) + c) * ‖v x‖ ^ 2 := by
          simp only [g, v, sectorExteriorTensor, e, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        rw [hfx]
        by_cases hx : v x = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_right
            (coulombEnergy_le_staying_add_separation j x hd (hsep x hx)) (sq_nonneg _)
      _ = _ := by
        rw [integral_leaving_mul_staying j (fun X => w X ^ 2) g]
        unfold g
        simp_rw [add_mul]
        rw [integral_add (hu.hasH1Gradient.integrable_coulomb mol)
          (hu.hasH1Gradient.integrable_sq.const_mul c), integral_const_mul]
  rw [hv.energyForm_eq, hu.hasH1Gradient.energyForm_eq, integral_kinetic_sectorExteriorTensor j
    hw.smooth hu.smooth]
  change _ ≤ _ + (1 / 2 * _ + c * _) * _
  linarith only [hle]


/-- The exterior spin and the complete spin configuration of the other electrons. -/
def sectorExteriorSpins : Spins (n + 1) ≃ Fin 2 × Spins n :=
  (Equiv.arrowCongr (oneLeaves j).symm (Equiv.refl (Fin 2))).trans
    ((Equiv.sumArrowEquivProdArrow (Fin 1) (Fin n) (Fin 2)).trans
      (Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin 2)) (Equiv.refl (Spins n))))

lemma sectorExteriorSpins_fst (σ : Spins (n + 1)) : (sectorExteriorSpins j σ).1 = σ j := by
  change σ ((oneLeaves j) (.inl default)) = _
  rw [oneLeaves_inl]

lemma sectorExteriorSpins_snd (σ : Spins (n + 1)) (i : Fin n) :
    (sectorExteriorSpins j σ).2 i = σ ((oneLeaves j) (.inr i)) := rfl

/-- The tagged product with exterior spin fixed to `0`. -/
def sectorExteriorSpinTensor (w : Config 1 → ℝ) (u : Spins n → Config n → ℂ)
    (σ : Spins (n + 1)) : Config (n + 1) → ℂ :=
  if (sectorExteriorSpins j σ).1 = 0 then
    sectorExteriorTensor j w (u (sectorExteriorSpins j σ).2)
  else 0

lemma isTest_sectorExteriorSpinTensor {w : Config 1 → ℝ} {u : Spins n → Config n → ℂ}
    (hw : IsTest w) (hu : ∀ σ, IsTest (u σ)) (σ : Spins (n + 1)) :
    IsTest (sectorExteriorSpinTensor j w u σ) := by
  unfold sectorExteriorSpinTensor
  split_ifs
  · exact isTest_sectorExteriorTensor j hw (hu _)
  · exact ⟨contDiff_const, HasCompactSupport.zero⟩

/-- Squared norm of the tagged tensor after summing over all spin configurations. -/
lemma sectorNormSq_sectorExteriorSpinTensor (w : Config 1 → ℝ) (u : Spins n → Config n → ℂ) :
    sectorNormSq (sectorExteriorSpinTensor j w u) = (∫ X, w X ^ 2) * sectorNormSq u := by
  unfold sectorNormSq
  rw [← Equiv.sum_comp (sectorExteriorSpins j).symm]
  simp only [sectorExteriorSpinTensor, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (0 : Fin 2)]
  · simp only [ite_true, integral_sq_sectorExteriorTensor, Finset.mul_sum]
  · intro i hi
    simp [hi]

/-- Only one tagged product can be nonzero at a configuration when the
exterior and interior one-particle regions are disjoint. -/
lemma sectorExteriorSpinTensor_unique_tag {w : Config 1 → ℝ} {u : Spins n → Config n → ℂ}
    {A B : Set R3} (hAB : Disjoint A B)
    (hw : ∀ X, w X ≠ 0 → pos X 0 ∈ B)
    (hu : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A)
    {j k : Fin (n + 1)} (hjk : j ≠ k) (σ : Spins (n + 1)) (x : Config (n + 1))
    (hj : sectorExteriorSpinTensor j w u σ x ≠ 0) :
    sectorExteriorSpinTensor k w u σ x = 0 := by
  by_contra hk
  have hleft {t : Fin (n + 1)} (ht : sectorExteriorSpinTensor t w u σ x ≠ 0) :
      w ((oneLeaves t).leaving x) ≠ 0 := by
    intro hz
    by_cases hs : (sectorExteriorSpins t σ).1 = 0
    · exact ht (by simp [sectorExteriorSpinTensor, hs, sectorExteriorTensor, hz])
    · exact ht (by simp [sectorExteriorSpinTensor, hs])
  have hright {t : Fin (n + 1)} (ht : sectorExteriorSpinTensor t w u σ x ≠ 0) :
      u (sectorExteriorSpins t σ).2 ((oneLeaves t).staying x) ≠ 0 := by
    intro hz
    by_cases hs : (sectorExteriorSpins t σ).1 = 0
    · exact ht (by simp [sectorExteriorSpinTensor, hs, sectorExteriorTensor, hz])
    · exact ht (by simp [sectorExteriorSpinTensor, hs])
  have hB := hw _ (hleft hj)
  rw [(oneLeaves j).pos_leaving, oneLeaves_inl] at hB
  obtain ⟨i, hi⟩ := exists_oneLeaves_inr hjk
  have hA := hu _ _ (hright hk) i
  rw [(oneLeaves k).pos_staying, hi] at hA
  exact Set.disjoint_left.mp hAB hA hB


/-- The sign of sending the base labeling to the labeling with exterior tag `j`. -/
def sectorExteriorTagSign : ℂ :=
  ((Perm.sign ((oneLeaves (0 : Fin (n + 1))).symm.trans (oneLeaves j)) : ℤ) : ℂ)

private lemma sectorExterior_reindex (τ : Perm (Fin (n + 1))) :
    ∃ π : Perm (Fin n), (∀ i, τ ((oneLeaves j) (.inr i)) = (oneLeaves (τ j)) (.inr (π i))) ∧
      exteriorSign π = exteriorSign τ * sectorExteriorTagSign j * sectorExteriorTagSign (τ j) := by
  let a := oneLeaves j
  let b := oneLeaves (τ j)
  let c := oneLeaves (0 : Fin (n + 1))
  let q : Perm (Fin 1 ⊕ Fin n) := a.trans (τ.trans b.symm)
  have hq (i : Fin 1) : q (.inl i) = .inl i := by
    apply b.injective
    change b (b.symm (τ (a (.inl i)))) = b (.inl i)
    rw [b.apply_symm_apply, oneLeaves_inl, oneLeaves_inl]
  have hmaps : Set.MapsTo q (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, (hq i).symm⟩
  obtain ⟨⟨σ, π⟩, hp⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
  have hp' : Equiv.sumCongr σ π = q := hp
  have hσ : σ = 1 := Subsingleton.elim _ _
  rw [hσ] at hp'
  refine ⟨π, fun i => ?_, ?_⟩
  · have h := congrArg (fun e : Perm (Fin 1 ⊕ Fin n) => b (e (.inr i))) hp'
    simpa only [Equiv.sumCongr_apply, Sum.map_inr, q, Equiv.trans_apply, b.apply_symm_apply] using
      h.symm
  · have hdivide :
        c.permCongr q = ((c.symm.trans a).trans τ).trans (b.symm.trans c) := by
      ext z
      rfl
    have hsign :
        Perm.sign π = Perm.sign (b.symm.trans c) *
          (Perm.sign τ * Perm.sign (c.symm.trans a)) := by
      have h := congrArg Perm.sign hdivide
      rw [Perm.sign_permCongr, ← hp', Perm.sign_sumCongr, Perm.sign_one, one_mul,
        Perm.sign_trans, Perm.sign_trans] at h
      exact h
    have hinv : Perm.sign (b.symm.trans c) = Perm.sign (c.symm.trans b) := by
      change Perm.sign ((c.symm.trans b)⁻¹) = _
      exact Perm.sign_inv _
    rw [hinv] at hsign
    simp only [exteriorSign, sectorExteriorTagSign]
    push_cast [hsign]
    ring

/-- Summing exactly one signed tensor for each exterior label antisymmetrizes
the product of an already antisymmetric interior state and the exterior orbital. -/
def sectorExteriorWave (w : Config 1 → ℝ) (u : Spins n → Config n → ℂ)
    (σ : Spins (n + 1)) (x : Config (n + 1)) : ℂ :=
  ∑ j : Fin (n + 1), sectorExteriorTagSign j * sectorExteriorSpinTensor j w u σ x

lemma sectorExteriorWave_antisymmetric {w : Config 1 → ℝ} {u : Spins n → Config n → ℂ}
    (hu : IsAntisymmetric u) : IsAntisymmetric (sectorExteriorWave w u) := by
  intro τ σ
  classical
  have hterm (j : Fin (n + 1)) : ∀ᵐ x, sectorExteriorSpinTensor j w u (σ ∘ τ) (permute τ x) =
      exteriorSign τ * sectorExteriorTagSign j * sectorExteriorTagSign (τ j) *
        sectorExteriorSpinTensor (τ j) w u σ x := by
    obtain ⟨π, hπ, hSign⟩ := sectorExterior_reindex j τ
    let a := oneLeaves j
    let b := oneLeaves (τ j)
    have hl (x : Config (n + 1)) : a.leaving (permute τ x) = b.leaving x := by
      apply ext_pos
      intro i
      rw [a.pos_leaving, b.pos_leaving, pos_permute, oneLeaves_inl, oneLeaves_inl]
    have hr (x : Config (n + 1)) : a.staying (permute τ x) = permute π (b.staying x) := by
      apply ext_pos
      intro i
      rw [a.pos_staying, pos_permute, pos_permute, b.pos_staying]
      exact congrArg (pos x) (hπ i)
    have hs : (sectorExteriorSpins j (σ ∘ τ)).2 = (sectorExteriorSpins (τ j) σ).2 ∘ π := by
      funext i
      rw [sectorExteriorSpins_snd, Function.comp_apply, Function.comp_apply, sectorExteriorSpins_snd]
      exact congrArg σ (hπ i)
    have h := hu π (sectorExteriorSpins (τ j) σ).2
    have hmp : QuasiMeasurePreserving b.staying volume volume := by
      let E := ((WithLp.prodContinuousLinearEquiv 2 ℝ (Config 1) (Config n)).symm.toHomeomorph.trans
        b.joinL.toHomeomorph).toMeasurableEquiv
      have hmE : MeasurePreserving E volume volume := b.measurePreserving_join
      have hsnd : QuasiMeasurePreserving (@Prod.snd (Config 1) (Config n)) volume volume := by
        rw [Measure.volume_eq_prod]
        exact Measure.quasiMeasurePreserving_snd
      exact hsnd.comp (MeasurePreserving.symm E hmE).quasiMeasurePreserving
    filter_upwards [hmp.ae h] with x hx
    rw [← hSign]
    unfold sectorExteriorSpinTensor
    simp only [sectorExteriorSpins_fst, Function.comp_apply, hs]
    split_ifs with hspin
    · simp only [sectorExteriorTensor, ← show a = oneLeaves j from rfl,
        ← show b = oneLeaves (τ j) from rfl, hl, hr, hx, Complex.real_smul]
      unfold exteriorSign
      ring
    · simp
  filter_upwards [ae_all_iff.2 hterm] with x hx
  change sectorExteriorWave w u (σ ∘ τ) (permute τ x) =
    exteriorSign τ * sectorExteriorWave w u σ x
  simp only [sectorExteriorWave, Finset.mul_sum]
  rw [← Equiv.sum_comp τ (fun k => exteriorSign τ *
    (sectorExteriorTagSign k * sectorExteriorSpinTensor k w u σ x))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hx j]
  have hsq : sectorExteriorTagSign j * sectorExteriorTagSign j = 1 := exteriorSign_sq _
  calc
    _ = (sectorExteriorTagSign j * sectorExteriorTagSign j) *
        (exteriorSign τ * (sectorExteriorTagSign (τ j) * sectorExteriorSpinTensor (τ j) w u σ x)) := by ring
    _ = _ := by rw [hsq, one_mul]


private lemma sectorExteriorTagSign_norm (j : Fin (n + 1)) : ‖sectorExteriorTagSign j‖ = 1 := by
  unfold sectorExteriorTagSign
  rcases Int.units_eq_one_or
    (Perm.sign ((oneLeaves (0 : Fin (n + 1))).symm.trans (oneLeaves j))) with h | h <;> simp [h]

private lemma norm_sq_sum_of_uniqueTerm {ι : Type*} [Fintype ι] {f : ι → ℂ}
    (h : ∀ i k, i ≠ k → f i ≠ 0 → f k = 0) :
    ‖∑ i, f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  classical
  by_cases hn : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := hn
    have hz (k : ι) (hk : k ≠ i) : f k = 0 := h i k hk.symm hi
    rw [Fintype.sum_eq_single i hz, Fintype.sum_eq_single i]
    intro k hk
    simp [hz k hk]
  · have hz (i : ι) : f i = 0 := not_not.mp (fun hf => hn ⟨i, hf⟩)
    simp [hz]

private lemma norm_sq_sectorExteriorWave {w : Config 1 → ℝ} {u : Spins n → Config n → ℂ}
    {A B : Set R3} (hAB : Disjoint A B)
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B)
    (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A)
    (σ : Spins (n + 1)) (x : Config (n + 1)) :
    ‖sectorExteriorWave w u σ x‖ ^ 2 = ∑ j, ‖sectorExteriorSpinTensor j w u σ x‖ ^ 2 := by
  unfold sectorExteriorWave
  rw [norm_sq_sum_of_uniqueTerm]
  · simp only [norm_mul, sectorExteriorTagSign_norm, one_mul]
  · intro j k hjk hj
    have hj' : sectorExteriorSpinTensor j w u σ x ≠ 0 := right_ne_zero_of_mul hj
    rw [sectorExteriorSpinTensor_unique_tag hAB hwB huA hjk σ x hj', mul_zero]

/-- Exact spin-summed norm of the wedge for disjoint interior and exterior supports. -/
lemma sectorNormSq_sectorExteriorWave {w : Config 1 → ℝ} {u : Spins n → Config n → ℂ}
    (hw : IsTest w) (hu : ∀ σ, IsTest (u σ)) {A B : Set R3} (hAB : Disjoint A B)
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B)
    (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A) :
    sectorNormSq (sectorExteriorWave w u) =
      (n + 1 : ℝ) * ((∫ X, w X ^ 2) * sectorNormSq u) := by
  have h := norm_sq_sectorExteriorWave hAB hwB huA
  simp_rw [sectorNormSq, h, integral_finsetSum _ fun j _ =>
    (isTest_sectorExteriorSpinTensor j hw hu _).hasH1Gradient.integrable_sq]
  rw [Finset.sum_comm]
  change ∑ j : Fin (n + 1), sectorNormSq (sectorExteriorSpinTensor j w u) = _
  simp only [sectorNormSq_sectorExteriorSpinTensor, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rfl

/-- Weak gradient of the signed wedge, in the same tagged order. -/
def sectorExteriorWaveGrad (w : Config 1 → ℝ) (u : Spins n → Config n → ℂ)
    (σ : Spins (n + 1)) (p : Fin (n + 1) × Fin 3) (x : Config (n + 1)) : ℂ :=
  ∑ j, sectorExteriorTagSign j * partialDeriv p (sectorExteriorSpinTensor j w u σ) x

lemma hasH1Gradient_sectorExteriorWave {w : Config 1 → ℝ} {u : Spins n → Config n → ℂ}
    (hw : IsTest w) (hu : ∀ σ, IsTest (u σ)) (σ : Spins (n + 1)) :
    HasH1Gradient (sectorExteriorWave w u σ) (sectorExteriorWaveGrad w u σ) := by
  refine HasH1Gradient.sum Finset.univ fun j _ => ?_
  simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
    ((isTest_sectorExteriorSpinTensor j hw hu σ).hasH1Gradient.clm
      ((sectorExteriorTagSign j) • ContinuousLinearMap.id ℝ ℂ))

private def separatedTagSupport (A B : Set R3) (j : Fin (n + 1)) : Set (Config (n + 1)) :=
  {x | pos x j ∈ B} ∩ ⋂ i : Fin n, {x | pos ((oneLeaves j).staying x) i ∈ A}

private lemma isClosed_separatedTagSupport {A B : Set R3} (hA : IsClosed A) (hB : IsClosed B)
    (j : Fin (n + 1)) : IsClosed (separatedTagSupport A B j) :=
  (hB.preimage (continuous_pos j)).inter
    (isClosed_iInter fun i => hA.preimage
      ((continuous_pos i).comp (oneLeaves j).stayingL.continuous))

private lemma mem_separatedTagSupport_of_tensor_ne_zero {w : Config 1 → ℝ}
    {u : Spins n → Config n → ℂ} {A B : Set R3}
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B)
    (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A)
    (j : Fin (n + 1)) (σ : Spins (n + 1)) (x : Config (n + 1))
    (hx : sectorExteriorSpinTensor j w u σ x ≠ 0) : x ∈ separatedTagSupport A B j := by
  have hs : (sectorExteriorSpins j σ).1 = 0 := by
    by_contra hs
    exact hx (by simp [sectorExteriorSpinTensor, hs])
  have hw' : w ((oneLeaves j).leaving x) ≠ 0 := by
    intro hz
    exact hx (by simp [sectorExteriorSpinTensor, sectorExteriorTensor, hs, hz])
  have hu' : u (sectorExteriorSpins j σ).2 ((oneLeaves j).staying x) ≠ 0 := by
    intro hz
    exact hx (by simp [sectorExteriorSpinTensor, sectorExteriorTensor, hs, hz])
  refine ⟨?_, Set.mem_iInter.mpr (huA _ _ hu')⟩
  have hh := hwB _ hw'
  rwa [(oneLeaves j).pos_leaving, oneLeaves_inl] at hh

private lemma disjoint_separatedTagSupport {A B : Set R3} (hAB : Disjoint A B)
    {j k : Fin (n + 1)} (hjk : j ≠ k) : Disjoint (separatedTagSupport A B j)
      (separatedTagSupport A B k) := by
  refine Set.disjoint_left.mpr fun x hxj hxk => ?_
  obtain ⟨i, hi⟩ := exists_oneLeaves_inr hjk
  have hA : pos ((oneLeaves k).staying x) i ∈ A := Set.mem_iInter.mp hxk.2 i
  rw [(oneLeaves k).pos_staying, hi] at hA
  exact Set.disjoint_left.mp hAB hA hxj.1

private lemma norm_sq_sectorExteriorWaveGrad {w : Config 1 → ℝ} {u : Spins n → Config n → ℂ}
    {A B : Set R3} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B)
    (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A)
    (σ : Spins (n + 1)) (p : Fin (n + 1) × Fin 3) (x : Config (n + 1)) :
    ‖sectorExteriorWaveGrad w u σ p x‖ ^ 2 =
      ∑ j, ‖partialDeriv p (sectorExteriorSpinTensor j w u σ) x‖ ^ 2 := by
  have hzero (j : Fin (n + 1)) : ∀ x ∉ separatedTagSupport A B j,
      partialDeriv p (sectorExteriorSpinTensor j w u σ) x = 0 :=
    partialDeriv_eq_zero_of_notMem (isClosed_separatedTagSupport hA hB j)
      (fun z hz => not_not.mp (fun hn => hz (mem_separatedTagSupport_of_tensor_ne_zero hwB huA j σ z hn))) p
  unfold sectorExteriorWaveGrad
  rw [norm_sq_sum_of_uniqueTerm]
  · simp only [norm_mul, sectorExteriorTagSign_norm, one_mul]
  · intro j k hjk hj
    have hj' : x ∈ separatedTagSupport A B j := by
      by_contra h
      exact hj (by rw [hzero j x h, mul_zero])
    have hk : x ∉ separatedTagSupport A B k :=
      fun h => Set.disjoint_left.mp (disjoint_separatedTagSupport hAB hjk) hj' h
    rw [hzero k x hk, mul_zero]


private lemma energyForm_sectorExteriorWave {mol : Molecule} {w : Config 1 → ℝ}
    {u : Spins n → Config n → ℂ} (hw : IsTest w) (hu : ∀ σ, IsTest (u σ))
    {A B : Set R3} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B) (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A)
    (σ : Spins (n + 1)) :
    energyForm mol (sectorExteriorWave w u σ) (sectorExteriorWaveGrad w u σ) =
      ∑ j, energyForm mol (sectorExteriorSpinTensor j w u σ)
        (fun p => partialDeriv p (sectorExteriorSpinTensor j w u σ)) := by
  unfold energyForm
  rw [← integral_finsetSum _ fun j _ => by
    have h := (isTest_sectorExteriorSpinTensor j hw hu σ).hasH1Gradient
    exact h.integrable_kinetic.add (h.integrable_coulomb mol)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp_rw [norm_sq_sectorExteriorWave hAB hwB huA, norm_sq_sectorExteriorWaveGrad hA hB hAB hwB huA]
  rw [Finset.sum_comm (f := fun p j => ‖partialDeriv p (sectorExteriorSpinTensor j w u σ) x‖ ^ 2)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

private lemma sum_energyForm_sectorExteriorSpinTensor_le {mol : Molecule} {w : Config 1 → ℝ}
    {u : Spins n → Config n → ℂ} (hw : IsTest w) (hu : ∀ σ, IsTest (u σ)) {d : ℝ} (hd : 0 < d)
    {A B : Set R3} (hsep : ∀ a ∈ A, ∀ b ∈ B, d ≤ dist b a)
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B) (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A) :
    (∑ σ, energyForm mol (sectorExteriorSpinTensor j w u σ)
      (fun p => partialDeriv p (sectorExteriorSpinTensor j w u σ))) ≤
      (∫ X, w X ^ 2) * (∑ σ, energyForm mol (u σ) (fun p => partialDeriv p (u σ))) +
        (1 / 2 * (∑ p, ∫ X, partialDeriv p w X ^ 2) + (n : ℝ) / d * (∫ X, w X ^ 2)) *
          sectorNormSq u := by
  rw [← Equiv.sum_comp (sectorExteriorSpins j).symm]
  simp only [sectorExteriorSpinTensor, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (0 : Fin 2)]
  · simp only [ite_true, sectorNormSq]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => energyForm_sectorExteriorTensor_le j hw (hu σ) hd
      fun x hx i => ?_
    have hl : w ((oneLeaves j).leaving x) ≠ 0 := by
      intro hz
      exact hx (by simp [sectorExteriorTensor, hz])
    have hr : u σ ((oneLeaves j).staying x) ≠ 0 := by
      intro hz
      exact hx (by simp [sectorExteriorTensor, hz])
    have h := hwB _ hl
    rw [(oneLeaves j).pos_leaving, oneLeaves_inl] at h
    exact hsep _ (huA _ _ hr _) _ h
  · intro i hi
    simp [hi, energyForm, partialDeriv]

/-- A smooth normalized antisymmetric interior wave can be extended by one
exterior orbital. The energy cost is bounded by the exterior kinetic energy
and the maximum Coulomb repulsion across the separated supports. -/
theorem exists_normalizedState_addExterior {mol : Molecule} {w : Config 1 → ℝ}
    {u : Spins n → Config n → ℂ} (hw : IsTest w) (hu : ∀ σ, IsTest (u σ))
    (hwNorm : (∫ X, w X ^ 2) = 1) (huNorm : sectorNormSq u = 1)
    (ha : IsAntisymmetric u) {d : ℝ} (hd : 0 < d)
    {A B : Set R3} (hA : IsClosed A) (hB : IsClosed B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, d ≤ dist b a)
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B) (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A) :
    ∃ t : State mol (n + 1), t.IsNormalized ∧ t.energy ≤
      (∑ σ, energyForm mol (u σ) (fun p => partialDeriv p (u σ))) +
        1 / 2 * (∑ p, ∫ X, partialDeriv p w X ^ 2) + (n : ℝ) / d := by
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun x h1 h2 => by
    have := hsep x h1 x h2
    rw [dist_self] at this
    exact hd.not_ge this
  let s := State.of (mol := mol) (sectorExteriorWave w u) (sectorExteriorWaveGrad w u)
    (hasH1Gradient_sectorExteriorWave hw hu) (sectorExteriorWave_antisymmetric ha)
  have hs : s.normSq = (n + 1 : ℝ) := by
    change sectorNormSq (sectorExteriorWave w u) = _
    rw [sectorNormSq_sectorExteriorWave hw hu hAB hwB huA, hwNorm, huNorm, mul_one, mul_one]
  let M := (∑ σ, energyForm mol (u σ) (fun p => partialDeriv p (u σ))) +
        1 / 2 * (∑ p, ∫ X, partialDeriv p w X ^ 2) + (n : ℝ) / d
  have he : s.energy ≤ (n + 1 : ℝ) * M := by
    simp only [State.energy_eq, s, State.of, energyForm_sectorExteriorWave hw hu hA hB hAB hwB huA]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin (n + 1), M := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa only [M, hwNorm, huNorm, mul_one, one_mul, add_assoc] using
          (sum_energyForm_sectorExteriorSpinTensor_le j hw hu hd hsep hwB huA (mol := mol))
      _ = _ := by simp [nsmul_eq_mul, Nat.cast_add]
  let c := (Real.sqrt (n + 1 : ℝ))⁻¹
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have hc : c ^ 2 * (n + 1 : ℝ) = 1 := by
    rw [inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  refine ⟨s.comb s c 0, ?_, ?_⟩
  · change (s.comb s c 0).normSq = 1
    calc
      _ = c ^ 2 * s.normSq := by
        simp only [State.normSq, State.comb, State.of, zero_smul, add_zero, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul, Finset.mul_sum]
      _ = 1 := by rw [hs, hc]
  · change (s.comb s c 0).energy ≤ M
    have h := s.excess_comb s 0 c 0
    simp only [State.excess, zero_mul, sub_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero] at h
    rw [h]
    calc
      _ ≤ c ^ 2 * ((n + 1 : ℝ) * M) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = M := by rw [← mul_assoc, hc, one_mul]

end Tensor

end MolecularGround.Fractional
