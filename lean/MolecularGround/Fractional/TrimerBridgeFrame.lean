module

public import MolecularGround.Fractional.TrimerBridgeGram
public import MolecularGround.Fractional.TrimerLowestReflection

/-! The all-even hypothesis for the trimer bridge concerns the actual
normalized factor of the least-kinetic inverse. -/

open Filter MeasureTheory Topology
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

namespace EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- If every occupied orbital is even, the whole actual real factor is
even almost everywhere. No bound on the number of orbitals is used. -/
theorem realTraceFactor_even_of_occupied {N T : ℝ} {ρ : R3 → ℝ} {X : DensityMatrix ℝ N}
    {d : ℕ → Fin 3 → R3 → ℝ} {e : ℕ → OrbitalFactorSpace}
    {U : R3 → OrbitalFactorSpace} {G : Fin 3 → R3 → OrbitalFactorSpace}
    (hU : RealTraceOrbitalFactor (ρ := ρ) (T := T) (X := X) d e U G)
    (hAll : ∀ i, X.occupation i ≠ 0 → X.orbital i ∘ g.reflect =ᵐ[volume] X.orbital i) :
    U ∘ g.reflect =ᵐ[volume] U := by
  classical
  have hp := g.oneBodyMirror_measurePreserving.quasiMeasurePreserving
  have he : ∀ i, ∀ᵐ x, √(X.occupation i) * X.orbital i (g.reflect x) =
      √(X.occupation i) * X.orbital i x := by
    intro i
    by_cases hi : X.occupation i = 0
    · simp [hi]
    · exact (hAll i hi).mono fun x hx => congrArg (fun a => √(X.occupation i) * a) hx
  have hcoord : ∀ᵐ x, ∀ i, ⟪e i, U (g.reflect x)⟫_ℝ = ⟪e i, U x⟫_ℝ := by
    filter_upwards [hU.coordinates, hp.ae hU.coordinates, ae_all_iff.2 he] with x h₁ h₂ h₃ i
    rw [(h₁ i).1, (h₂ i).1, h₃ i]
  have htail := hU.valueSeries.tendsto_tailMap hU.orthonormal
  filter_upwards [htail, hp.ae htail, hcoord] with x h₁ h₂ h₃
  have hle (S : Finset ℕ) : ‖U (g.reflect x) - U x‖ ≤
      ‖tailMap e S (U (g.reflect x))‖ + ‖tailMap e S (U x)‖ := by
    have hdiff : tailMap e S (U (g.reflect x)) - tailMap e S (U x) = U (g.reflect x) - U x := by
      simp only [tailMap_apply, h₃]
      abel
    rw [← hdiff]
    exact norm_sub_le _ _
  have hh := h₂.add h₁
  rw [add_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (ge_of_tendsto hh (Eventually.of_forall hle)) (norm_nonneg _)))

private theorem normalized_frame_kinetic {ρ : R3 → ℝ} {T : ℝ}
    {U : R3 → OrbitalFactorSpace} {G : Fin 3 → R3 → OrbitalFactorSpace}
    (hU : IsFactor U G ρ T) (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x)
    {ds : Fin 3 → R3 → ℝ} (hs : HasH1Gradient (fun x => √(ρ x)) ds) :
    ∃ dW : Fin 3 → R3 → OrbitalFactorSpace,
      IsLocalH1 Set.univ (fun x => (√(ρ x))⁻¹ • U x) dW ∧
      Integrable (fun x => ρ x * ∑ i, ‖dW i x‖ ^ 2) ∧
      (∫ x, ρ x * ∑ i, ‖dW i x‖ ^ 2) ≤ 2 * T - ∫ x, ∑ i, ds i x ^ 2 := by
  let s : R3 → ℝ := fun x => √(ρ x)
  let W : R3 → OrbitalFactorSpace := fun x => (s x)⁻¹ • U x
  let dw : Fin 3 → R3 → OrbitalFactorSpace :=
    fun i x => (s x)⁻¹ • G i x + (-(s x ^ 2)⁻¹ * ds i x) • U x
  have hs0 (x : R3) : 0 < s x := Real.sqrt_pos.2 (hp x)
  have hsc : Continuous s := hρ.sqrt
  have hnorm : ∀ᵐ x, ‖U x‖ = s x := hU.density.mono fun x hx => by
    change ‖U x‖ = √(ρ x)
    rw [← hx, Real.sqrt_sq (norm_nonneg _)]
  have hb : LocallyMemLp Set.univ U ∞ := by
    intro K _ hK
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hsc.continuousOn
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    refine MemLp.of_bound hU.gradient.memLp.aestronglyMeasurable.restrict C
      ((ae_restrict_iff' hK.measurableSet).2 (hnorm.mono fun x hx hxK => ?_))
    exact hx.trans_le ((le_abs_self _).trans (hC x hxK))
  have hsL : IsLocalH1 Set.univ s ds :=
    IsLocalH1.of_hasH1Gradient hs (.of_continuousOn hsc.continuousOn)
  have hUloc := IsLocalH1.of_hasH1Gradient hU.gradient hb
  have hinv := hsL.inv isOpen_univ fun K _ hK => by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x, _, hx⟩ := hK.exists_isMinOn hne hsc.continuousOn
      exact ⟨s x, hs0 x, ae_of_all _ fun y hy => hx hy⟩
  have hW : IsLocalH1 Set.univ W dw := hinv.smul isOpen_univ hUloc
  have hu1 : ∀ᵐ x, ‖W x‖ = 1 := hnorm.mono fun x hx => by
    change ‖(s x)⁻¹ • U x‖ = 1
    rw [norm_smul, hx, norm_inv, Real.norm_of_nonneg (hs0 x).le,
      inv_mul_cancel₀ (hs0 x).ne']
  have hGu (x : R3) (i : Fin 3) : G i x = s x • dw i x + ds i x • W x := by
    have h0 := (hs0 x).ne'
    simp only [dw, W, smul_add, smul_smul, mul_inv_cancel₀ h0, one_smul, add_assoc, ← add_smul]
    rw [show s x * (-(s x ^ 2)⁻¹ * ds i x) + ds i x * (s x)⁻¹ = 0 by field_simp; ring,
      zero_smul, add_zero]
  have he : (fun x => ρ x * ∑ i, ‖dw i x‖ ^ 2) =ᵐ[volume]
      (fun x => ∑ i, ‖G i x‖ ^ 2) - fun x => ∑ i, ds i x ^ 2 := by
    filter_upwards [hu1, hW.inner_gradient_eq_zero hu1] with x hx ho
    have he' (i : Fin 3) : ‖G i x‖ ^ 2 = ρ x * ‖dw i x‖ ^ 2 + ds i x ^ 2 := by
      rw [hGu x i, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (W x) (dw i x), ho i]
      simp only [norm_smul, hx, mul_pow, Real.norm_eq_abs, sq_abs, s, Real.sq_sqrt (hp x).le]
      ring
    simp only [Pi.sub_apply, he', Finset.sum_add_distrib, ← Finset.mul_sum, add_sub_cancel_right]
  have hGI : Integrable (fun x => ∑ i, ‖G i x‖ ^ 2) := integrable_finsetSum _
    fun i _ => (hU.gradient.memLp_gradient i).integrable_norm_pow two_ne_zero
  have hsI : Integrable (fun x => ∑ i, ds i x ^ 2) := integrable_finsetSum _
    fun i _ => (hs.memLp_gradient i).integrable_sq
  refine ⟨dw, hW, (hGI.sub hsI).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  change (∫ x, (∑ i, ‖G i x‖ ^ 2) - ∑ i, ds i x ^ 2) ≤ _
  rw [integral_sub hGI hsI, integral_finsetSum _
    fun i _ => (hU.gradient.memLp_gradient i).integrable_norm_pow two_ne_zero]
  linarith [hU.kinetic]

/-- The cap-two normalized unit frame of the physical inverse is even
under the hypothetical absence of an odd occupied direction. -/
theorem exists_even_normalized_bridgeFrame {N T : ℝ} {ρ v : R3 → ℝ}
    {X : DensityMatrix ℝ N} {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ}
    (h : SolvesLocalPotentialEquations ρ v X T d F ε) (hρ : ∀ x, 0 < ρ x)
    (hρeven : ρ ∘ g.reflect =ᵐ[volume] ρ)
    (hAll : ∀ i, X.occupation i ≠ 0 → X.orbital i ∘ g.reflect =ᵐ[volume] X.orbital i) :
    ∃ W : R3 → OrbitalFactorSpace, (∀ᵐ x, ‖W x‖ = 1) ∧ W ∘ g.reflect =ᵐ[volume] W ∧
      ∀ z : OrbitalFactorSpace,
        Integrable (fun x => ρ x * ⟪z, W x⟫_ℝ ^ 2) ∧
          (∫ x, ρ x * ⟪z, W x⟫_ℝ ^ 2) ≤ 2 * ‖z‖ ^ 2 := by
  obtain ⟨e, U, G, hU⟩ := h.exists_realTraceOrbitalFactor
  let W : R3 → OrbitalFactorSpace := fun x => (√(ρ x))⁻¹ • U x
  refine ⟨W, ?_, ?_, factor_normalized_gram_cap hU.factor hρ⟩
  · filter_upwards [hU.factor.density] with x hx
    have hnorm : ‖U x‖ = √(ρ x) := by rw [← hx, Real.sqrt_sq (norm_nonneg _)]
    have hp := Real.sqrt_pos.2 (hρ x)
    simp only [W, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), hnorm, inv_mul_cancel₀ hp.ne']
  · filter_upwards [hρeven, g.realTraceFactor_even_of_occupied hU hAll] with x hx hUx
    change ρ (g.reflect x) = ρ x at hx
    change U (g.reflect x) = U x at hUx
    simp [W, Function.comp_apply, hx, hUx]

/-- The actual even minimizing frame has controlled excess kinetic energy.
Every admissible factor trial bounds its weighted frame energy. -/
theorem exists_even_bridgeFrame_with_kinetic {N T : ℝ} {ρ v : R3 → ℝ}
    {X : DensityMatrix ℝ N} {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ}
    (h : SolvesLocalPotentialEquations ρ v X T d F ε) (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x)
    (hρeven : ρ ∘ g.reflect =ᵐ[volume] ρ) (hN : ∫ x, ρ x = N)
    {ds : Fin 3 → R3 → ℝ} (hs : HasH1Gradient (fun x => √(ρ x)) ds)
    (hAll : ∀ i, X.occupation i ≠ 0 → X.orbital i ∘ g.reflect =ᵐ[volume] X.orbital i) :
    ∃ (W : R3 → OrbitalFactorSpace) (dW : Fin 3 → R3 → OrbitalFactorSpace),
      IsLocalH1 Set.univ W dW ∧ (∀ᵐ x, ‖W x‖ = 1) ∧ W ∘ g.reflect =ᵐ[volume] W ∧
      (∀ z : OrbitalFactorSpace, Integrable (fun x => ρ x * ⟪z, W x⟫_ℝ ^ 2) ∧
        (∫ x, ρ x * ⟪z, W x⟫_ℝ ^ 2) ≤ 2 * ‖z‖ ^ 2) ∧
      Integrable (fun x => ρ x * ∑ i, ‖dW i x‖ ^ 2) ∧
      (∀ (W' : R3 → OrbitalFactorSpace) (G' : Fin 3 → R3 → OrbitalFactorSpace) (K : ℝ),
        IsFactor W' G' ρ K → (∫ x, ρ x * ∑ i, ‖dW i x‖ ^ 2) ≤
          2 * K - ∫ x, ∑ i, ds i x ^ 2) := by
  obtain ⟨e, U, G, hU⟩ := h.exists_realTraceOrbitalFactor
  obtain ⟨dW, hWL, hWi, hWt⟩ := normalized_frame_kinetic hU.factor hρ hp hs
  let W : R3 → OrbitalFactorSpace := fun x => (√(ρ x))⁻¹ • U x
  refine ⟨W, dW, hWL, ?_, ?_, factor_normalized_gram_cap hU.factor hp, hWi, ?_⟩
  · filter_upwards [hU.factor.density] with x hx
    have hnorm : ‖U x‖ = √(ρ x) := by rw [← hx, Real.sqrt_sq (norm_nonneg _)]
    have hpos := Real.sqrt_pos.2 (hp x)
    simp only [W, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), hnorm, inv_mul_cancel₀ hpos.ne']
  · filter_upwards [hρeven, g.realTraceFactor_even_of_occupied hU hAll] with x hx hUx
    change ρ (g.reflect x) = ρ x at hx
    change U (g.reflect x) = U x at hUx
    simp [W, Function.comp_apply, hx, hUx]
  · intro W' G' K htrial
    have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
    have : SecondCountableTopology (Lp ℝ 2 (volume : Measure R3)) := inferInstance
    obtain ⟨Y, K', hYρ, hYK, hle⟩ := exists_densityMatrix_of_factor htrial hN
    linarith [h.least.2.2 Y K' hYρ hYK]

end EquilateralTrimer

end MolecularGround.Fractional
