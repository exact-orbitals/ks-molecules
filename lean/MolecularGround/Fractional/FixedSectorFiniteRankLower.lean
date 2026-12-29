module

public import MolecularGround.Fractional.OneBodyFiniteRankLower
public import MolecularGround.Fractional.SectorCompactCore
public import MolecularGround.Fractional.SectorReducedProbe

/-! The one-body finite-rank form bound lifts to interacting number sectors. -/

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ}

private def attractiveSlotForm (mol : Molecule) {k : ℕ} (j : Fin k) (f : Config k → ℂ) : ℝ :=
  (1 / 2) * (∑ a, ∫ x, ‖partialDeriv (j, a) f x‖ ^ 2) -
    ∫ x, mol.potential (pos x j) * ‖f x‖ ^ 2

private theorem sum_attractiveSlotForm_le_energyForm (mol : Molecule) {k : ℕ}
    {f : Config k → ℂ} (hf : IsTest f) :
    (∑ j, attractiveSlotForm mol j f) ≤ energyForm mol f (fun p => partialDeriv p f) := by
  have hg := hf.hasH1Gradient
  rw [hg.energyForm_eq, Fintype.sum_prod_type]
  simp only [attractiveSlotForm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have ha : (∑ j, ∫ x, mol.potential (pos x j) * ‖f x‖ ^ 2) =
      ∫ x, (∑ j, mol.potential (pos x j)) * ‖f x‖ ^ 2 := by
    rw [integral_congr_ae (ae_of_all _ fun x => Finset.sum_mul _ _ _)]
    exact (integral_finsetSum Finset.univ fun j _ => hg.integrable_potential mol j).symm
  rw [ha, sub_eq_add_neg, ← integral_neg]
  refine add_le_add_right (integral_mono ?_ (hg.integrable_coulomb mol) ?_) _
  · have hi := (integrable_finsetSum Finset.univ fun j _ => hg.integrable_potential mol j).neg
    refine hi.congr (ae_of_all _ fun x => ?_)
    change -(∑ j, mol.potential (pos x j) * ‖f x‖ ^ 2) =
      -((∑ j, mol.potential (pos x j)) * ‖f x‖ ^ 2)
    rw [Finset.sum_mul]
  · intro x
    simp only [Molecule.coulombEnergy, ← neg_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun l _ => by split_ifs <;> positivity)

private theorem attractiveSlotForm_slice (mol : Molecule)
    {f : Config (n + 1) → ℂ} (hf : IsTest f) (j : Fin (n + 1)) :
    Integrable (fun z => potentialForm (fun y => -mol.potential y)
      (fun y => f (sectorSlotJoin j (y, z)))) ∧
    attractiveSlotForm mol j f =
      ∫ z, potentialForm (fun y => -mol.potential y) (fun y => f (sectorSlotJoin j (y, z))) := by
  let K : Config (n + 1) → ℝ := fun x => (1 / 2) * ∑ a, ‖partialDeriv (j, a) f x‖ ^ 2
  let V : Config (n + 1) → ℝ := fun x => mol.potential (pos x j) * ‖f x‖ ^ 2
  have hg := hf.hasH1Gradient
  have hD (a : Fin 3) := hg.integrable_gradient_sq (j, a)
  have hK : Integrable K := (integrable_finsetSum Finset.univ fun a _ => hD a).const_mul _
  have hV : Integrable V := hg.integrable_potential mol j
  have hF : attractiveSlotForm mol j f = ∫ x, K x - V x := by
    rw [integral_sub hK hV]
    unfold K V attractiveSlotForm
    rw [integral_const_mul, integral_finsetSum Finset.univ fun a _ => hD a]
  have hmp : MeasurePreserving (sectorSlotJoin j) (volume.prod volume) volume :=
    measurePreserving_sectorSlotJoin j
  let K' : R3 × Config n → ℝ := K ∘ sectorSlotJoin j
  let V' : R3 × Config n → ℝ := V ∘ sectorSlotJoin j
  have hiK : Integrable K' (volume.prod volume) := hmp.integrable_comp_of_integrable hK
  have hiV : Integrable V' (volume.prod volume) := hmp.integrable_comp_of_integrable hV
  have hslice : (fun z => ∫ y, (K' - V') (y, z)) =ᵐ[volume] fun z =>
      potentialForm (fun y => -mol.potential y) (fun y => f (sectorSlotJoin j (y, z))) := by
    filter_upwards [hiK.prod_left_ae, hiV.prod_left_ae] with z hzK hzV
    change (∫ y, K' (y, z) - V' (y, z)) = _
    rw [integral_sub hzK hzV]
    simp only [potentialForm, partialDeriv_sectorSlotSlice hf.smooth, neg_mul, integral_neg,
      sub_eq_add_neg, K', V', K, V, Function.comp_apply, pos_sectorSlotJoin, integral_const_mul]
  refine ⟨(hiK.sub hiV).integral_prod_right.congr hslice, ?_⟩
  rw [hF, ← hmp.integral_comp (sectorSlotJoin_embedding j)]
  change (∫ p, (K' - V') p ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ (hiK.sub hiV)]
  exact integral_congr_ae hslice

private theorem integral_slice_norm_sq {f : Config (n + 1) → ℂ}
    (hf : MemLp f 2 volume) (j : Fin (n + 1)) :
    (∫ z, ∫ y, ‖f (sectorSlotJoin j (y, z))‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have hmp : MeasurePreserving (sectorSlotJoin j) (volume.prod volume) volume :=
    measurePreserving_sectorSlotJoin j
  have hi := hmp.integrable_comp_of_integrable (hf.integrable_norm_pow two_ne_zero)
  rw [← hmp.integral_comp (sectorSlotJoin_embedding j)]
  change _ = ∫ p, ((fun x => ‖f x‖ ^ 2) ∘ sectorSlotJoin j) p ∂(volume.prod volume)
  exact (integral_prod_symm _ hi).symm

private theorem slice_inner_norm_eq {u : R3 → ℂ} {f : Config (n + 1) → ℂ}
    (j : Fin (n + 1)) (z : Config n) :
    ‖∫ y, inner ℂ (f (sectorSlotJoin j (y, z))) (u y)‖ = ‖sliceOverlap u j f z‖ := by
  have h (y : R3) : inner ℂ (f (sectorSlotJoin j (y, z))) (u y) =
      conj (inner ℂ (u y) (f (sectorSlotJoin j (y, z)))) := (inner_conj_symm _ _).symm
  simp only [h, integral_conj, Complex.norm_conj, sliceOverlap]

private theorem attractiveSlotForm_lower_of_core (mol : Molecule) {δ : ℝ}
    (F : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → R3 → ℂ)
    (hg : ∀ i ∈ F, MemLp (g i) 2 volume)
    (hcore : ∀ v : R3 → ℂ, IsTest v → -(δ * (∫ y, ‖v y‖ ^ 2)) -
      ∑ i ∈ F, c i * ‖∫ y, inner ℂ (v y) (g i y)‖ ^ 2 ≤
        potentialForm (fun x => -mol.potential x) v)
    {f : Config (n + 1) → ℂ} (hf : IsTest f) (j : Fin (n + 1)) :
    -(δ * (∫ x, ‖f x‖ ^ 2)) -
      ∑ i ∈ F, c i * (∫ z, ‖sliceOverlap (g i) j f z‖ ^ 2) ≤ attractiveSlotForm mol j f := by
  have hf2 := hf.hasH1Gradient.memLp
  have hm : MeasurePreserving (sectorSlotJoin j) (volume.prod volume) volume :=
    measurePreserving_sectorSlotJoin j
  have im : Integrable (fun z => ∫ y, ‖f (sectorSlotJoin j (y, z))‖ ^ 2) :=
    (hm.integrable_comp_of_integrable (hf2.integrable_norm_pow two_ne_zero)).integral_prod_right
  have ip (i : ℕ) (hi : i ∈ F) :=
    (memLp_sliceOverlap (hg i hi) hf2 j).integrable_norm_pow two_ne_zero
  obtain ⟨iR, hR⟩ := attractiveSlotForm_slice mol hf j
  have iM : Integrable (fun z => -(δ * (∫ y, ‖f (sectorSlotJoin j (y, z))‖ ^ 2))) :=
    (im.const_mul δ).neg
  have iP : Integrable (fun z => ∑ i ∈ F, c i * ‖sliceOverlap (g i) j f z‖ ^ 2) :=
    integrable_finsetSum _ fun i hi => (ip i hi).const_mul (c i)
  have iL : Integrable (fun z => -(δ * (∫ y, ‖f (sectorSlotJoin j (y, z))‖ ^ 2)) -
      ∑ i ∈ F, c i * ‖sliceOverlap (g i) j f z‖ ^ 2) := iM.sub iP
  have hle := integral_mono iL iR fun z => by
    simpa only [slice_inner_norm_eq] using
      hcore (fun y => f (sectorSlotJoin j (y, z))) (isTest_sectorSlotSlice hf j z)
  rw [integral_sub iM iP,
    integral_neg, integral_const_mul, integral_slice_norm_sq hf2 j,
    integral_finsetSum _ fun i hi => (ip i hi).const_mul _] at hle
  simpa only [integral_const_mul, ← hR] using hle


/-- A bound by two on a spatial probe of norm at most one, for the normalized
antisymmetric compact core. The probe sums over spins and electron slots. -/
def CompactSectorProbeCap : Prop :=
  ∀ (n : ℕ) (ψ : Spins n → Config n → ℂ), (∀ σ, IsTest (ψ σ)) →
    IsAntisymmetric ψ → sectorNormSq ψ = 1 →
    ∀ u : R3 → ℂ, MemLp u 2 volume → (∫ x, ‖u x‖ ^ 2) ≤ 1 →
      (sectorProbe u ψ).re ≤ 2

private theorem sectorCoreEnergy_ge_finite_rank (mol : Molecule) {δ : ℝ}
    (F : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → R3 → ℂ)
    (hc : ∀ i ∈ F, 0 ≤ c i) (hg : ∀ i ∈ F, MemLp (g i) 2 volume)
    (hcore : ∀ v : R3 → ℂ, IsTest v → -(δ * (∫ y, ‖v y‖ ^ 2)) -
      ∑ i ∈ F, c i * ‖∫ y, inner ℂ (v y) (g i y)‖ ^ 2 ≤
        potentialForm (fun x => -mol.potential x) v)
    {ψ : Spins (n + 1) → Config (n + 1) → ℂ}
    (hψ : ∀ σ, IsTest (ψ σ)) (hN : sectorNormSq ψ = 1)
    (hprobe : ∀ i ∈ F, (sectorProbe (g i) ψ).re ≤ 2) :
    -(δ * ((n + 1 : ℕ) : ℝ)) - 2 * ∑ i ∈ F, c i ≤
      ∑ σ, energyForm mol (ψ σ) (fun p => partialDeriv p (ψ σ)) := by
  let A (i : ℕ) (j : Fin (n + 1)) (σ : Spins (n + 1)) : ℝ :=
    ∫ z, ‖sliceOverlap (g i) j (ψ σ) z‖ ^ 2
  let M (σ : Spins (n + 1)) : ℝ := ∫ x, ‖ψ σ x‖ ^ 2
  have hmass : (∑ σ, M σ) = 1 := hN
  have htotal : (∑ σ, ∑ j : Fin (n + 1), (-(δ * M σ) - ∑ i ∈ F, c i * A i j σ)) ≤
      ∑ σ, energyForm mol (ψ σ) (fun p => partialDeriv p (ψ σ)) := by
    refine Finset.sum_le_sum fun σ _ => (Finset.sum_le_sum fun j _ => ?_).trans
      (sum_attractiveSlotForm_le_energyForm mol (hψ σ))
    exact attractiveSlotForm_lower_of_core mol F c g hg hcore (hψ σ) j
  have hsum : (∑ σ, ∑ j : Fin (n + 1), ∑ i ∈ F, c i * A i j σ) =
      ∑ i ∈ F, c i * (∑ j, ∑ σ, A i j σ) := by
    conv_lhs =>
      rw [Finset.sum_comm]
      enter [2, j]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hprobe' (i : ℕ) (hi : i ∈ F) : (∑ j, ∑ σ, A i j σ) ≤ 2 := by
    have hp := hprobe i hi
    rw [sectorProbe_eq_sliceOverlap (hg i hi) (fun σ => (hψ σ).hasH1Gradient.memLp),
      Complex.ofReal_re] at hp
    exact hp
  have hcorr : (∑ i ∈ F, c i * (∑ j, ∑ σ, A i j σ)) ≤ 2 * ∑ i ∈ F, c i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (hprobe' i hi) (hc i hi)).trans_eq
      (mul_comm _ _)
  simp only [Finset.sum_sub_distrib] at htotal
  rw [hsum] at htotal
  have hm : (∑ σ, ∑ _j : Fin (n + 1), -(δ * M σ)) = -(δ * ((n + 1 : ℕ) : ℝ)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg,
      ← neg_mul, ← mul_assoc, ← Finset.mul_sum, hmass, mul_one]
    ring
  rw [hm] at htotal
  linarith

/-- A spatial Pauli probe bound on the compact core suffices for uniform
linear lower bounds on all normalized Coulomb trials. -/
theorem exists_stateEnergy_ge_linear_of_compactProbeCap (mol : Molecule)
    (hcap : CompactSectorProbeCap) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (s : State mol k), s.IsNormalized →
      -(δ * (k : ℝ)) - C ≤ s.energy := by
  obtain ⟨F, c, g, hc, hg, hn, hcore⟩ := exists_coulomb_finite_rank_lower mol δ hδ
  let C : ℝ := 2 * ∑ i ∈ F, c i
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Finset.sum_nonneg hc)
  refine ⟨C, hC, fun k s hs => ?_⟩
  cases k with
  | zero =>
      simp only [Nat.cast_zero, mul_zero, neg_zero, zero_sub]
      have hzero : s.energy = 0 := by simp [State.energy, Molecule.coulombEnergy]
      rw [hzero]
      exact neg_nonpos.mpr hC
  | succ k =>
      obtain ⟨u, hu, ha, hN, hlim⟩ := State.exists_normalized_smoothCompact_energyApproximants s hs
      have hE : Tendsto (fun m => ∑ σ, energyForm mol (u m σ)
          (fun p => partialDeriv p (u m σ))) atTop (𝓝 s.energy) := by
        simpa only [zero_mul, add_zero] using hlim 0
      refine ge_of_tendsto hE (Eventually.of_forall fun m => ?_)
      exact sectorCoreEnergy_ge_finite_rank mol F c g hc hg hcore (hu m) (hN m)
        (fun i hi => hcap (k + 1) (u m) (hu m) (ha m) (hN m) (g i) (hg i hi) (hn i hi))

/-- Apply the uniform trial bound to the variational integer ground energies. -/
theorem exists_groundEnergy_ge_linear_of_compactProbeCap (mol : Molecule)
    (hcap : CompactSectorProbeCap) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ((-(δ * (k : ℝ)) - C : ℝ) : EReal) ≤ groundEnergy mol k := by
  obtain ⟨C, hC, h⟩ := exists_stateEnergy_ge_linear_of_compactProbeCap mol hcap δ hδ
  exact ⟨C, hC, fun k => le_iInf fun s => EReal.coe_le_coe_iff.2 (h k s.1 s.2)⟩

/-- The compact spatial probe cap proves the required sublinearity without
constructing a reduced density matrix. -/
theorem integerGroundEnergy_ratio_tendsto_of_compactProbeCap (mol : Molecule)
    (hcap : CompactSectorProbeCap) :
    Tendsto (fun k : ℕ => (groundEnergy mol k).toReal / (k : ℝ)) atTop (𝓝 0) := by
  obtain ⟨E, hE⟩ := exists_real_integerGroundEnergies mol
  have hreal (k : ℕ) : (groundEnergy mol k).toReal = E k := by
    rw [← hE, EReal.toReal_coe]
  simp only [hreal]
  apply energy_ratio_tendsto_zero
  · intro k
    apply EReal.coe_le_coe_iff.1
    rw [hE, EReal.coe_zero, ← groundEnergy_vacuum mol]
    exact groundEnergy_antitone mol (Nat.zero_le k)
  · intro δ hδ
    obtain ⟨C, _, h⟩ := exists_groundEnergy_ge_linear_of_compactProbeCap mol hcap δ hδ
    exact ⟨C, fun k => EReal.coe_le_coe_iff.1 (by rw [hE]; exact h k)⟩

end MolecularGround.Fractional
