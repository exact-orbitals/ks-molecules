module

public import MolecularGround.Analysis.CosineCutoffs

/-!
# Ground states with the same density

Let `γ` and `η` be density matrices with the same continuous density `ρ` and with finite kinetic
energies `T` and `T'`. If `γ` has the energy `E` in the potential `v`, then `η` has an energy of at
most `E + T' - T` (`DensityMatrix.exists_energy_le`). The potential energy `∫ v ρ` need not exist as
an integral. But after a cutoff `cos θ` both matrices have the same potential energy
`∫ v cos² θ ρ`. So this term drops out of the difference, and the limit is taken in the form domain.

Hence two ground states with the same density, each in a potential of its own, are ground states in
both potentials (`DensityMatrix.isGround_of_common_density`).
-/

open MeasureTheory Filter Topology UniformSpace
open scoped ENNReal InnerProductSpace

public section

namespace MolecularGround

namespace DensityMatrix

variable {N : ℕ} {ρ v v' : R3 → ℝ} {E T T' : ℝ}

/-- The cut orbitals in the form domain, and the sum of the squares of their norms. -/
lemma exists_cut_vectors (γ : DensityMatrix ℝ N) (d : RealFormData) (hρ : γ.HasDensity ρ)
    (hc : Continuous ρ) {g : ℕ → Fin 3 → R3 → ℝ}
    (hg : ∀ i, γ.occupation i ≠ 0 → HasH1Gradient (γ.orbital i) (g i)) {θ : R3 → ℝ} {B : ℝ}
    (h : IsCosCutoff θ B) (hs : Summable fun i => γ.occupation i *
      (1 / 2 * ∫ x, ∑ a, cutGradient θ (γ.orbital i) (g i) a x ^ 2)) :
    ∃ Z : ℕ → Completion d.Test,
      (∀ i, γ.occupation i ≠ 0 →
        d.formEmbed (Z i) =ᵐ[volume] fun x => Real.cos (θ x) * γ.orbital i x) ∧
      HasSum (fun i => γ.occupation i * ‖Z i‖ ^ 2) (∑' i, γ.occupation i *
        (1 / 2 * ∫ x, ∑ a, cutGradient θ (γ.orbital i) (g i) a x ^ 2) +
          ∫ x, (d.v x + d.shift) * (Real.cos (θ x) ^ 2 * ρ x)) := by
  have hL := fun i hi => IsLocalH1.of_hasH1Gradient (hg i hi) (hρ.locallyMemLp_orbital hc hi)
  choose! Z hZ using fun i hi => d.exists_cut_vector h (hL i hi)
  have hv := d.locallyIntegrable.add (locallyIntegrable_const d.shift)
  refine ⟨Z, fun i hi => by rw [hZ i hi]; exact MemLp.coeFn_toLp _,
    (hs.hasSum.add (γ.hasSum_cutPotential hρ hc hv h.isTest)).congr_fun fun i => ?_⟩
  by_cases hi : γ.occupation i = 0
  · simp [hi]
  have h1 := h.isLocalH1 (hL i hi)
  have h2 := (integral_formDensity hv 0 h1 h.hasCompactSupport h1).2
  rw [← real_inner_self_eq_norm_sq, d.inner_of_compact h1 h1 h.hasCompactSupport
    h.hasCompactSupport (hZ i hi) (hZ i hi), ← mul_add]
  simp only [formDensity, Pi.add_apply, zero_mul, sub_zero, ← sq] at h2
  simp only [formDensity, sub_neg_eq_add, ← sq, h2]
  rfl

/-- **The energy in a potential with the same density.** -/
theorem exists_energy_le {γ η : DensityMatrix ℝ N} (hγ : γ.HasDensity ρ) (hη : η.HasDensity ρ)
    (hc : Continuous ρ) (hv : InClosableClass ℝ v) (hE : γ.HasEnergy v E)
    (hT : γ.HasKineticEnergy T) (hT' : η.HasKineticEnergy T') :
    ∃ E', η.HasEnergy v E' ∧ E' ≤ E + T' - T := by
  obtain ⟨e, he, hE⟩ := hE
  obtain ⟨g, hg, hT⟩ := hT
  obtain ⟨g', hg', hT'⟩ := hT'
  let d := formDataOfInC2 v hv
  obtain ⟨θ, B, h, h0, hB⟩ := exists_cosCutoff
  replace h0 := fun x => (h0 ‖x‖).mono fun k hk => hk x le_rfl
  obtain ⟨M, hM⟩ := hB.bddAbove_range
  replace hM := fun k => hM ⟨k, rfl⟩
  obtain ⟨s1, l1⟩ := γ.tendsto_cutKinetic hg hT h h0 hM
  obtain ⟨s2, l2⟩ := η.tendsto_cutKinetic hg' hT' h h0 hM
  choose Y hY hYs using fun k => γ.exists_cut_vectors d hγ hc hg (h k) (s1 k)
  choose Z hZ hZs using fun k => η.exists_cut_vectors d hη hc hg' (h k) (s2 k)
  choose! y hy hye using fun i hi => γ.exists_orbital_vector d hi (he i hi)
  choose! x hx using fun i hi => (⟨_, (η.memLp i hi).coeFn_toLp⟩ :
    ∃ x : Lp ℝ 2 (volume : Measure R3), x =ᵐ[volume] η.orbital i)
  -- the cutoff raises the energy of `γ` by at most `N B / 2`
  have h1 : ∀ k, _ ≤ E + d.shift * N + B k / 2 * N := fun k => by
    refine hasSum_le (fun i => ?_) (hYs k) (((hE.add (γ.trace.mul_left d.shift))).add
      (γ.trace.mul_left (B k / 2)))
    by_cases hi : γ.occupation i = 0
    · simp [hi]
    have h2 : d.formEmbed (y i) =ᵐ[volume] γ.orbital i :=
      hy i hi ▸ (γ.memLp i hi).coeFn_toLp
    have h3 := d.norm_sq_le_of_cut (h k) (y := y i) (z := Y k i)
      ((hY k i hi).trans (h2.mono fun x hx => by simp only [hx]))
    rw [hye i hi, hy i hi, ← integral_norm_sq_eq_norm_toLp, γ.integral_norm_sq_orbital hi] at h3
    linarith [mul_le_mul_of_nonneg_left h3 (γ.occupation_nonneg i)]
  -- the limit of the cut orbitals of `η`
  obtain ⟨z, hz, hzs⟩ := exists_limit_of_sum_le d.formEmbed η.occupation_nonneg (u := Z) (x := x)
    (fun i hi => tendsto_cut h0 fun k => (hZ k i hi).trans ((hx i hi).mono fun x hx => by
      simp only [hx])) ((l2.sub l1).add (((hB.div_const 2).mul_const (N : ℝ)).const_add
        (E + d.shift * N))) fun k s => by
      have h2 := sum_le_hasSum s (fun i _ => mul_nonneg (η.occupation_nonneg i) (sq_nonneg _))
        (hZs k)
      linarith [h1 k]
  have h2 : ∀ i, 0 ≤ η.occupation i * ‖z i‖ ^ 2 := fun i =>
    mul_nonneg (η.occupation_nonneg i) (sq_nonneg _)
  refine ⟨_, ⟨fun i => ‖z i‖ ^ 2 - d.shift, fun i hi =>
    η.hasClosedFormValue_orbital d hi (hz i hi ▸ hx i hi), (((summable_of_sum_le h2 hzs).hasSum.sub
      (η.trace.mul_left d.shift))).congr_fun fun i => by ring⟩, ?_⟩
  linarith [Real.tsum_le_of_sum_le h2 hzs]

/-- **Two ground states with the same density** are ground states in both potentials. -/
theorem isGround_of_common_density {γ η : DensityMatrix ℝ N} (hγ : γ.HasDensity ρ)
    (hη : η.HasDensity ρ) (hc : Continuous ρ) (hv : InClosableClass ℝ v)
    (hv' : InClosableClass ℝ v') (hG : γ.IsGround v) (hG' : η.IsGround v')
    (hT : γ.HasKineticEnergy T) (hT' : η.HasKineticEnergy T') : γ.IsGround v' := by
  obtain ⟨E, hE, hmin⟩ := hG
  obtain ⟨E', hE', hmin'⟩ := hG'
  obtain ⟨F, hF, hFE⟩ := exists_energy_le hγ hη hc hv hE hT hT'
  obtain ⟨F', hF', hFE'⟩ := exists_energy_le hη hγ hc hv' hE' hT' hT
  exact ⟨F', hF', fun δ D hD => by linarith [hmin η F hF, hmin' δ D hD]⟩

end DensityMatrix

end MolecularGround
