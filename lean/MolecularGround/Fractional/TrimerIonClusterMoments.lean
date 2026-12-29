module

public import MolecularGround.Fractional.TrimerIonEigenTail
public import MolecularGround.Fractional.TrimerExteriorIonicForm
public import MolecularGround.Analysis.LocalizedSpinLift

/-! Finite scalar low-cluster moments in the physical two-spectator sector. -/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem ionic_coulomb_permute (mol : Molecule) {n : ℕ}
    (π : Equiv.Perm (Fin n)) (x : Config n) :
    mol.coulombEnergy x = mol.coulombEnergy (permute π x) := by
  have h := coulombEnergy_sub_staying mol (permDivision π) x
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, neg_zero, add_zero,
    mul_zero, sub_eq_zero] at h
  exact h

private theorem permute_eigen {mol : Molecule} {n : ℕ} {E : ℝ}
    {f : Config n → ℂ} {df : Fin n × Fin 3 → Config n → ℂ}
    (h : IsH2Solution mol E f df) (π : Equiv.Perm (Fin n)) :
    ∃ dg, IsH2Solution mol E (fun x => f (permute π x)) dg := by
  let l := fun x => (2 * (mol.coulombEnergy x - E)) • f x
  have hh : HasH2Laplacian f df l := h
  have hp := hh.comp_isometry (permuteL π)
  have he : (fun x => l (permuteL π x)) =
      (fun x => (2 * (mol.coulombEnergy x - E)) • f (permute π x)) := by
    funext x
    simp only [l, permuteL_apply, ← ionic_coulomb_permute mol π x]
  rw [he] at hp
  exact ⟨_, by simpa only [IsH2Solution, permuteL_apply] using hp⟩

private theorem spinOrbit2 (σ : Spins 2) :
    (∃ π : Equiv.Perm (Fin 2), σ = distinctSpins (by decide : 2 ≤ 2) ∘ π) ↔
      σ 0 ≠ σ 1 := by
  have h : ∀ σ : Spins 2, (∃ π : Equiv.Perm (Fin 2),
      σ = distinctSpins (by decide : 2 ≤ 2) ∘ π) ↔ σ 0 ≠ σ 1 := by decide +kernel
  exact h σ

private theorem spinOrbitCoeff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    |((Equiv.Perm.sign π : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

private theorem spinOrbitMass :
    (∑ σ : Spins 2, if σ 0 = σ 1 then (0 : ℝ) else 1) = 2 := by
  have hu : (Finset.univ : Finset (Spins 2)) = {![0,0], ![0,1], ![1,0], ![1,1]} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

private theorem scalar_spinLift_norm (f : Config 2 → ℂ) (σ : Spins 2) :
    (∫ y, ‖spinLift (by decide : 2 ≤ 2) f σ y‖ ^ 2) =
      (if σ 0 = σ 1 then 0 else 1) * (∫ y, ‖f y‖ ^ 2) := by
  classical
  by_cases h : ∃ π : Equiv.Perm (Fin 2), σ = distinctSpins (by decide : 2 ≤ 2) ∘ π
  · rw [ite_eq_right ((spinOrbit2 σ).mp h), one_mul]
    simp only [spinLift, dite_eq_left h, norm_smul, Real.norm_eq_abs, spinOrbitCoeff, one_mul]
    change (∫ y, (fun x => ‖f x‖ ^ 2) (permute h.choose⁻¹ y)) = _
    have hm : MeasurableEmbedding (permute h.choose⁻¹) := by
      rw [← funext (permuteL_apply h.choose⁻¹)]
      exact (permuteL h.choose⁻¹).toHomeomorph.measurableEmbedding
    exact (measurePreserving_permute h.choose⁻¹).integral_comp hm (fun x : Config 2 => ‖f x‖ ^ 2)
  · rw [ite_eq_left (not_ne_iff.mp (mt (spinOrbit2 σ).mpr h))]
    simp [spinLift, h]

private theorem spinLift_h2 {mol : Molecule} {E : ℝ}
    {f : Config 2 → ℂ} {df : Fin 2 × Fin 3 → Config 2 → ℂ}
    (hf : IsH2Solution mol E f df) (c : ℝ) (σ : Spins 2) :
    ∃ dg, IsH2Solution mol E (fun y => c • spinLift (by decide : 2 ≤ 2) f σ y) dg := by
  classical
  by_cases h : ∃ π : Equiv.Perm (Fin 2), σ = distinctSpins (by decide : 2 ≤ 2) ∘ π
  · obtain ⟨dg, hperm⟩ := permute_eigen hf h.choose⁻¹
    let a := ((Equiv.Perm.sign h.choose : ℤ) : ℝ)
    have hp : HasH2Laplacian (fun x => f (permute h.choose⁻¹ x)) dg
        (fun x => (2 * (mol.coulombEnergy x - E)) • f (permute h.choose⁻¹ x)) := hperm
    have ht := hp.const_smul (c * a)
    have he (x : Config 2) :
        (c * a) • ((2 * (mol.coulombEnergy x - E)) • f (permute h.choose⁻¹ x)) =
          (2 * (mol.coulombEnergy x - E)) • (c • spinLift (by decide : 2 ≤ 2) f σ x) := by
      simp only [spinLift, dite_eq_left h, a, smul_smul]
      congr 1
      ring
    rw [show (fun x => (c * a) • ((2 * (mol.coulombEnergy x - E)) • f (permute h.choose⁻¹ x))) =
      fun x => (2 * (mol.coulombEnergy x - E)) • (c • spinLift (by decide : 2 ≤ 2) f σ x) from funext he] at ht
    refine ⟨fun i x => (c * a) • dg i x, ?_⟩
    simpa only [IsH2Solution, spinLift, dite_eq_left h, a, smul_smul] using ht
  · refine ⟨fun _ _ => 0, ?_⟩
    have hz : HasH2Laplacian (fun _ : Config 2 => (0 : ℂ)) (fun _ _ => 0) (fun _ => 0) :=
      ⟨⟨MemLp.zero, fun _ => MemLp.zero, by intro η hη i; simp⟩,
          MemLp.zero, by intro η hη; simp⟩
    simpa only [spinLift, dite_eq_right h, smul_zero, IsH2Solution] using hz

private theorem scaledSpinLift_antisymmetric (c : ℝ) (f : Config 2 → ℂ) :
    IsAntisymmetric (fun σ y => c • spinLift (by decide : 2 ≤ 2) f σ y) := by
  intro π σ
  filter_upwards [spinLift_antisymmetric (by decide : 2 ≤ 2) f π σ] with y hy
  rw [hy]
  exact smul_comm _ (_ : ℂ) _

/-- A normalized scalar eigenmode yields a normalized antisymmetric
opposite-spin ionic eigenstate. The selected component is f divided by sqrt 2. -/
theorem scalarIonEigen_to_physical {mol : Molecule} {E : ℝ}
    {f : Config 2 → ℂ} {df : Fin 2 × Fin 3 → Config 2 → ℂ}
    (hf : IsH2Solution mol E f df) (hn : (∫ y, ‖f y‖ ^ 2) = 1) :
    ∃ s : State mol 2, s.normSq = 1 ∧
      (∀ σ, IsH2Solution mol E (s.ψ σ) (s.grad σ)) ∧
      s.ψ (distinctSpins (by decide : 2 ≤ 2)) = fun y => (Real.sqrt 2)⁻¹ • f y := by
  let c := (Real.sqrt 2)⁻¹
  let ψ := fun σ y => c • spinLift (by decide : 2 ≤ 2) f σ y
  choose g hg using spinLift_h2 hf c
  let s : State mol 2 := State.of ψ g (fun σ => (hg σ).hasH1Gradient)
    (scaledSpinLift_antisymmetric c f)
  refine ⟨s, ?_, hg, ?_⟩
  · have hC : c ^ 2 = 1 / 2 := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    change (∑ σ, ∫ y, ‖c • spinLift (by decide : 2 ≤ 2) f σ y‖ ^ 2) = 1
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul,
      scalar_spinLift_norm, hn, mul_one, ← Finset.mul_sum, hC, spinOrbitMass]
    norm_num
  · change (fun y => c • spinLift (by decide : 2 ≤ 2) f (distinctSpins _) y) = _
    rw [spinLift_selected]

private theorem scalar_orbitEnergy (mol : Molecule) (π : Equiv.Perm (Fin 2)) (c : ℝ)
    (f : Config 2 → ℂ) (df : Fin 2 × Fin 3 → Config 2 → ℂ) :
    energyForm mol (fun x => c • f (permute π x))
      (fun i x => c • df ((Equiv.prodCongr π (Equiv.refl (Fin 3))).symm i) (permute π x)) =
      c ^ 2 * energyForm mol f df := by
  have hm : MeasurableEmbedding (permute π) := by
    rw [← funext (permuteL_apply π)]
    exact (permuteL π).toHomeomorph.measurableEmbedding
  unfold energyForm
  conv_rhs =>
    rw [← (measurePreserving_permute π).integral_comp hm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
  rw [Equiv.sum_comp (Equiv.prodCongr π (Equiv.refl (Fin 3))).symm
    (fun j => ‖df j (permute π x)‖ ^ 2), ionic_coulomb_permute mol π x]
  ring

private theorem spinLift_orbit_eq {hn : (2 : ℕ) ≤ 2} (f : Config 2 → ℂ) (σ : Spins 2)
    (h : ∃ π : Equiv.Perm (Fin 2), σ = distinctSpins hn ∘ π) :
    spinLift hn f σ = fun y => ((Equiv.Perm.sign h.choose : ℤ) : ℝ) • f (permute h.choose⁻¹ y) := by
  funext y
  simp only [spinLift, dite_eq_left h]

private theorem spinLift_offOrbit_eq {hn : (2 : ℕ) ≤ 2} (f : Config 2 → ℂ) (σ : Spins 2)
    (h : ¬ ∃ π : Equiv.Perm (Fin 2), σ = distinctSpins hn ∘ π) :
    spinLift hn f σ = fun _ => 0 := by
  funext y
  simp only [spinLift, dite_eq_right h]

/-- The physical two-electron ground energy is a lower form bound on all
scalar spectator H¹ waves. The opposite-spin lift pays no energy loss. -/
theorem scalarIonicForm_groundFloor {mol : Molecule} {ion : State mol 2} (hi : ion.IsGround)
    {f : Config 2 → ℂ} {df : Fin 2 × Fin 3 → Config 2 → ℂ} (hf : HasH1Gradient f df) :
    ion.energy * (∫ y, ‖f y‖ ^ 2) ≤ energyForm mol f df := by
  classical
  let hn : (2 : ℕ) ≤ 2 := le_rfl
  let g := fun σ q y =>
    if h : ∃ π : Equiv.Perm (Fin 2), σ = distinctSpins hn ∘ π then
      ((Equiv.Perm.sign h.choose : ℤ) : ℝ) •
        df ((Equiv.prodCongr h.choose⁻¹ (Equiv.refl (Fin 3))).symm q) (permute h.choose⁻¹ y)
    else 0
  have hH (σ : Spins 2) : HasH1Gradient (spinLift hn f σ) (g σ) := by
    by_cases or : ∃ π : Equiv.Perm (Fin 2), σ = distinctSpins hn ∘ π
    · have hG := hf.reindex (Equiv.prodCongr or.choose⁻¹ (Equiv.refl (Fin 3))).symm
      change HasH1Gradient (fun x => f (permuteL or.choose⁻¹ x))
        (fun q x => df ((Equiv.prodCongr or.choose⁻¹ (Equiv.refl (Fin 3))).symm q)
          (permuteL or.choose⁻¹ x)) at hG
      simpa only [g, spinLift_orbit_eq f σ or, dite_eq_left or, permuteL_apply] using
        hG.const_smul (((Equiv.Perm.sign or.choose : ℤ) : ℝ))
    · have h0 : HasH1Gradient (fun _ : Config 2 => (0 : ℂ)) (fun _ _ => 0) :=
        ⟨MemLp.zero, fun _ => MemLp.zero, by intro η hη i; simp⟩
      simpa only [g, spinLift_offOrbit_eq f σ or, dite_eq_right or] using h0
  let s : State mol 2 := State.of (spinLift hn f) g hH (spinLift_antisymmetric hn f)
  have hNorm : s.normSq = 2 * ∫ y, ‖f y‖ ^ 2 := by
    change (∑ σ, ∫ y, ‖spinLift hn f σ y‖ ^ 2) = _
    simp only [scalar_spinLift_norm, ← Finset.sum_mul, spinOrbitMass]
  have hq (σ : Spins 2) : energyForm mol (s.ψ σ) (s.grad σ) =
      (if σ 0 = σ 1 then 0 else 1) * energyForm mol f df := by
    by_cases or : ∃ π : Equiv.Perm (Fin 2), σ = distinctSpins hn ∘ π
    · rw [ite_eq_right ((spinOrbit2 σ).mp or), one_mul]
      have hS : (((Equiv.Perm.sign or.choose : ℤ) : ℝ)) ^ 2 = 1 := by
        rw [← sq_abs, spinOrbitCoeff, one_pow]
      simpa only [s, State.of, g, spinLift_orbit_eq f σ or, dite_eq_left or, hS, one_mul] using
        scalar_orbitEnergy mol or.choose⁻¹ (((Equiv.Perm.sign or.choose : ℤ) : ℝ)) f df
    · rw [ite_eq_left (not_ne_iff.mp (mt (spinOrbit2 σ).mpr or)), zero_mul]
      simp [s, State.of, g, spinLift_offOrbit_eq f σ or, or, energyForm]
  have hEnergy : s.energy = 2 * energyForm mol f df := by
    rw [s.energy_eq]
    simp only [hq, ← Finset.sum_mul, spinOrbitMass]
  have h : 0 ≤ s.excess ion.energy := s.excess_nonneg hi.2.le
  rw [State.excess, hEnergy, hNorm] at h
  linarith only [h]

/-- The uniform physical eigenstate moments also hold for arbitrary
normalized scalar eigenmodes in the ionic low-energy band. -/
theorem equilateralIonScalarEigen_uniform_firstMoment :
    ∃ D₀ C : ℝ, 1 ≤ D₀ ∧ 0 ≤ C ∧ ∀ D ≥ D₀, ∀ (g : EquilateralTrimer D),
      (∀ a, ‖g.position a‖ ≤ D) → ∀ (f : Config 2 → ℂ) (df : Fin 2 × Fin 3 → Config 2 → ℂ) (E : ℝ),
      E ≤ -7 / 8 → (∫ y, ‖f y‖ ^ 2) = 1 → IsH2Solution g.molecule E f df →
      ∀ j : Fin 2,
      let U := fun y => ‖pos y j‖ • f y
      MemLp U 2 volume ∧ (∫ y, ‖U y‖ ^ 2) ≤ C * D ^ 2 := by
  obtain ⟨D₀, C, hD₀, hC, hM⟩ := equilateralIonEigen_uniform_firstMoment
  refine ⟨D₀, 2 * C, hD₀, by positivity, fun D hD g hN f df E hE hn hf j => ?_⟩
  obtain ⟨s, hs, hSol, hSelected⟩ := scalarIonEigen_to_physical hf hn
  let τ := distinctSpins (by decide : 2 ≤ 2)
  let c := (Real.sqrt 2)⁻¹
  let U := fun y => ‖pos y j‖ • f y
  have he : (fun y => ‖pos y j‖ • s.ψ τ y) = fun y => c • U y := by
    rw [show s.ψ τ = fun y => c • f y from hSelected]
    exact funext fun y => smul_comm _ _ _
  obtain ⟨hU, hBound⟩ := hM D hD g hN s E hE hs hSol j τ
  change MemLp (fun y => ‖pos y j‖ • s.ψ τ y) 2 volume at hU
  change (∫ y, ‖‖pos y j‖ • s.ψ τ y‖ ^ 2) ≤ C * D ^ 2 at hBound
  rw [he] at hU
  simp_rw [congrFun he] at hBound
  have hu : MemLp U 2 volume := (hU.const_smul (Real.sqrt 2)).ae_eq (ae_of_all _ fun y => by
    change Real.sqrt 2 • (c • U y) = U y
    dsimp only [c]
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos_of_pos (by norm_num)).ne', one_smul])
  have hc : c ^ 2 = 1 / 2 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul, hc] at hBound
  exact ⟨hu, by linarith only [hBound]⟩

private def ionFirstMomentWeight (y : Config 2) : ℝ := ∑ j : Fin 2, ‖pos y j‖

private theorem scalarFirstMoment_form {D C : ℝ} (hD : 0 < D) {f : Config 2 → ℂ}
    (hf : MemLp f 2 volume) (hn : (∫ y, ‖f y‖ ^ 2) = 1)
    (hM : ∀ j : Fin 2, let U := fun y => ‖pos y j‖ • f y
      MemLp U 2 volume ∧ (∫ y, ‖U y‖ ^ 2) ≤ C * D ^ 2) :
    Integrable (fun y => ionFirstMomentWeight y * ‖f y‖ ^ 2) ∧
      (∫ y, ionFirstMomentWeight y * ‖f y‖ ^ 2) ≤ (C + 1) * D := by
  have ha (j : Fin 2) : Integrable (fun y => ‖pos y j‖ * ‖f y‖ ^ 2) :=
    (integrable_inner_of_memLp (hM j).1 hf).congr
      (ae_of_all _ fun y => by simp only [real_inner_smul_left, real_inner_self_eq_norm_sq])
  have hB (j : Fin 2) : (∫ y, ‖pos y j‖ * ‖f y‖ ^ 2) ≤ (C + 1) * D / 2 := by
    let U := fun y => ‖pos y j‖ • f y
    have h1 := ((hM j).1.integrable_norm_pow two_ne_zero).const_mul (1 / (2 * D))
    have h2 := (hf.integrable_norm_pow two_ne_zero).const_mul (D / 2)
    have h := integral_mono (ha j) (h1.add h2) fun y => by
      change ‖pos y j‖ * ‖f y‖ ^ 2 ≤ (1 / (2 * D)) * ‖U y‖ ^ 2 + (D / 2) * ‖f y‖ ^ 2
      apply (mul_le_mul_iff_left₀ (show 0 < 2 * D by positivity)).mp
      simp only [U, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (pos y j)), mul_pow]
      field_simp [hD.ne']
      nlinarith only [mul_nonneg (sq_nonneg (‖pos y j‖ - D)) (sq_nonneg ‖f y‖)]
    simp only [Pi.add_apply] at h
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul, hn, mul_one] at h
    refine h.trans ?_
    calc
      _ ≤ (1 / (2 * D)) * (C * D ^ 2) + D / 2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left (hM j).2 (show 0 ≤ 1 / (2 * D) by positivity)) _
      _ = _ := by field_simp [hD.ne']
  simp only [ionFirstMomentWeight, Fin.sum_univ_two, add_mul]
  refine ⟨(ha 0).add (ha 1), ?_⟩
  rw [integral_add (ha 0) (ha 1)]
  linarith only [hB 0, hB 1]

/-- A finite scalar coefficient sum inherits a first-moment form bound
with the dimension factor explicit. No choice of basis vectors is made. -/
private theorem scalarFirstMoment_finiteSpan {ι : Type*} [Fintype ι] {L : ℝ}
    (f : ι → Config 2 → ℂ) (c : ι → ℂ)
    (hf : ∀ i, MemLp (f i) 2 volume)
    (hInt : ∀ i, Integrable fun y => ionFirstMomentWeight y * ‖f i y‖ ^ 2)
    (hBound : ∀ i, (∫ y, ionFirstMomentWeight y * ‖f i y‖ ^ 2) ≤ L) :
    let p := fun y => ∑ i, c i • f i y
    Integrable (fun y => ionFirstMomentWeight y * ‖p y‖ ^ 2) ∧
      (∫ y, ionFirstMomentWeight y * ‖p y‖ ^ 2) ≤
        (Fintype.card ι : ℝ) * L * ∑ i, ‖c i‖ ^ 2 := by
  let p := fun y => ∑ i, c i • f i y
  let k := (Fintype.card ι : ℝ)
  let W := ionFirstMomentWeight
  have hW (y : Config 2) : 0 ≤ W y := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hp : MemLp p 2 volume := memLp_finsetSum Finset.univ fun i _ => (hf i).const_smul (c i)
  have hMaj (y : Config 2) : W y * ‖p y‖ ^ 2 ≤
      k * ∑ i, ‖c i‖ ^ 2 * (W y * ‖f i y‖ ^ 2) := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
      (fun i => ‖c i‖ * ‖f i y‖)
    have hN : ‖p y‖ ≤ ∑ i, ‖c i‖ * ‖f i y‖ := by
      simpa only [p, norm_smul] using norm_sum_le Finset.univ (fun i => c i • f i y)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      mul_pow] at hCS
    have h := (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans hCS
    refine (mul_le_mul_of_nonneg_left h (hW y)).trans_eq ?_
    rw [← mul_assoc, mul_comm (W y), mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hAux := fun i => (hInt i).const_mul (‖c i‖ ^ 2)
  have hMajInt := (integrable_finsetSum Finset.univ fun i _ => hAux i).const_mul k
  have hP : Integrable (fun y => W y * ‖p y‖ ^ 2) := hMajInt.mono'
    ((continuous_finsetSum _ fun j _ => (continuous_pos j).norm).aestronglyMeasurable.mul
      (hp.aestronglyMeasurable.norm.pow 2)) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (hW y) (sq_nonneg _))]
        exact hMaj y)
  have H := integral_mono hP hMajInt hMaj
  change (∫ y, W y * ‖p y‖ ^ 2) ≤
    ∫ y, k * ∑ i, ‖c i‖ ^ 2 * (W y * ‖f i y‖ ^ 2) at H
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hAux i)] at H
  simp only [integral_const_mul] at H
  refine ⟨hP, H.trans ?_⟩
  calc
    _ ≤ k * ∑ i, ‖c i‖ ^ 2 * L :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hBound i) (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; dsimp only [k]; ring

private theorem scalarEigen_energyForm {mol : Molecule} {E : ℝ}
    {f : Config 2 → ℂ} {df : Fin 2 × Fin 3 → Config 2 → ℂ} (hf : IsH2Solution mol E f df) :
    energyForm mol f df = E * ∫ y, ‖f y‖ ^ 2 := by
  let l := fun y => (2 * (mol.coulombEnergy y - E)) • f y
  have h : HasH2Laplacian f df l := hf
  have hH := h.hasH1Gradient
  have hG := h.integral_inner_gradient hH
  simp only [real_inner_self_eq_norm_sq] at hG
  have h1 := hH.integrable_coulomb mol
  have h2 := hH.integrable_sq.const_mul E
  have hL : (∫ y, ⟪l y, f y⟫_ℝ) =
      2 * ((∫ y, mol.coulombEnergy y * ‖f y‖ ^ 2) - E * ∫ y, ‖f y‖ ^ 2) := by
    rw [← integral_const_mul E, ← integral_sub h1 h2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [l, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [hL] at hG
  unfold energyForm
  rw [integral_add hH.integrable_kinetic h1, integral_const_mul,
    integral_finsetSum _ fun q _ => hH.integrable_gradient_sq q]
  linarith only [hG]

/-- A scalar low basis and a componentwise scalar energy/mass split
supply the physical spin-summed low/high data for the exterior form.
The spectral input is the split for each scalar wave, and all moment
control comes from the exact eigenmode estimates. -/
theorem equilateralIon_clusterLowHigh :
    ∃ D₀ C : ℝ, 1 ≤ D₀ ∧ 0 ≤ C ∧
      ∀ D ≥ D₀, ∀ (mol : EquilateralTrimer D), (∀ k, ‖mol.position k‖ ≤ D) →
      ∀ (ion : State mol.molecule 2), ion.IsGround →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 9 →
      ∀ (f : ι → Config 2 → ℂ) (df : ι → Fin 2 × Fin 3 → Config 2 → ℂ) (E : ι → ℝ),
      (∀ i, E i ≤ -7/8) → (∀ i, (∫ y, ‖f i y‖ ^ 2) = 1) →
      (∀ i, IsH2Solution mol.molecule (E i) (f i) (df i)) →
      ∀ (δ : ℝ),
      (∀ (v : Config 2 → ℂ) (dv : Fin 2 × Fin 3 → Config 2 → ℂ), HasH1Gradient v dv →
        ∃ (c : ι → ℂ) (hi : Config 2 → ℂ), MemLp hi 2 volume ∧
          (∀ᵐ y, v y = (∑ i, c i • f i y) + hi y) ∧
          (∫ y, ‖v y‖ ^ 2) = (∑ i, ‖c i‖ ^ 2) + (∫ y, ‖hi y‖ ^ 2) ∧
          (∑ i, E i * ‖c i‖ ^ 2) + (ion.energy + δ) * (∫ y, ‖hi y‖ ^ 2) ≤
            energyForm mol.molecule v dv) →
      ∀ s : State mol.molecule 2, ∃ lo hi : Spins 2 → Config 2 → ℂ,
        (∀ σ, ∀ᵐ y, s.ψ σ y = lo σ y + hi σ y) ∧
        (∀ σ, MemLp (hi σ) 2 volume) ∧
        (∀ σ, Integrable (fun y => (∑ j : Fin 2, ‖pos y j‖) * ‖lo σ y‖ ^ 2) volume) ∧
        (∑ σ, ∫ y, (∑ j : Fin 2, ‖pos y j‖) * ‖lo σ y‖ ^ 2) ≤ C * D * s.normSq ∧
        ion.energy * s.normSq + δ * (∑ σ, ∫ y, ‖hi σ y‖ ^ 2) ≤ s.energy := by
  classical
  obtain ⟨D₀, K, hD₀, hK, hF⟩ := equilateralIonScalarEigen_uniform_firstMoment
  refine ⟨D₀, 9 * (K + 1), hD₀, by positivity,
    fun D hD mol hN ion hIon ι _ hCard f df E hLow hNorm hEigen δ hSplit s => ?_⟩
  have hDpos : 0 < D := zero_lt_one.trans_le (hD₀.trans hD)
  have hCard' : (Fintype.card ι : ℝ) ≤ 9 := by exact_mod_cast hCard
  have hLp (i : ι) : MemLp (f i) 2 volume := (hEigen i).hasH1Gradient.memLp
  have hM (i : ι) := scalarFirstMoment_form hDpos (hLp i) (hNorm i)
    (hF D hD mol hN (f i) (df i) (E i) (hLow i) (hNorm i) (hEigen i))
  have hE (i : ι) : ion.energy ≤ E i := by
    have h := scalarIonicForm_groundFloor hIon (hEigen i).hasH1Gradient
    rwa [scalarEigen_energyForm (hEigen i), hNorm i, mul_one, mul_one] at h
  choose c hi hHi hSp hMass hForm using fun σ =>
    hSplit (s.ψ σ) (s.grad σ) (s.hasH1Gradient σ)
  let lo := fun σ y => ∑ i, c σ i • f i y
  have hLo (σ : Spins 2) := scalarFirstMoment_finiteSpan f (c σ) hLp (fun i => (hM i).1)
    (fun i => (hM i).2)
  refine ⟨lo, hi, hSp, hHi, fun σ => (hLo σ).1, ?_, ?_⟩
  · change (∑ σ, ∫ y, ionFirstMomentWeight y * ‖lo σ y‖ ^ 2) ≤ _
    change _ ≤ (9 * (K + 1)) * D * (∑ σ, ∫ y, ‖s.ψ σ y‖ ^ 2)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => (hLo σ).2.trans ?_
    have hc : (∑ i, ‖c σ i‖ ^ 2) ≤ ∫ y, ‖s.ψ σ y‖ ^ 2 := by
      rw [hMass]
      exact le_add_of_nonneg_right (by positivity)
    have hCD : 0 ≤ (K + 1) * D := by positivity
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hCard' hCD) hc (by positivity)
      (by positivity)).trans_eq (by ring)
  · have hs (σ : Spins 2) :
        ion.energy * (∫ y, ‖s.ψ σ y‖ ^ 2) + δ * (∫ y, ‖hi σ y‖ ^ 2) ≤
          energyForm mol.molecule (s.ψ σ) (s.grad σ) := by
      have hb : ion.energy * (∑ i, ‖c σ i‖ ^ 2) ≤ ∑ i, E i * ‖c σ i‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hE i) (sq_nonneg _)
      rw [hMass]
      exact (show ion.energy * ((∑ i, ‖c σ i‖ ^ 2) + ∫ y, ‖hi σ y‖ ^ 2) +
          δ * (∫ y, ‖hi σ y‖ ^ 2) =
          ion.energy * (∑ i, ‖c σ i‖ ^ 2) + (ion.energy + δ) * (∫ y, ‖hi σ y‖ ^ 2) by ring).le.trans
        ((add_le_add_left hb _).trans (hForm σ))
    rw [s.energy_eq, State.normSq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hs σ

end MolecularGround.Fractional.ReciprocalCrossing
