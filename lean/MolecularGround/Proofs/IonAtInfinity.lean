module

public import MolecularGround.Analysis.Compactness
public import MolecularGround.Analysis.EscapePatch
public import MolecularGround.Proofs.PatchEstimates

/-!
# The ion at infinity

From a localized eigenvector electrons leave at the rate `D`, in directions near a unit vector `ν`.
There the weight `e^F` with `F = D|X| + δ escapeWeight (4/κ) ν k X` makes the eigenvector large:
for `k → ∞` its norm grows without bound, because no direction near `ν` admits a rate above `D`,
while the norm of the source stays bounded. So the weighted eigenvector varies slowly with `X` and
nearly solves the equation of the electrons that stay (`exists_farState`). A slice of it is a nearly
bound ion, and local compactness gives the localized eigenvector (`ionAtInfinity`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- A bounded multiple of a function that vanishes. -/
lemma VanishesWhen.of_norm_le {j : Fin n} {p : R3} {w v : Config n → ℂ} (h : VanishesWhen j p w)
    (hw : MemLp w 2 volume) {M : ℝ} (hvw : ∀ x, ‖v x‖ ≤ M * ‖w x‖) : VanishesWhen j p v := by
  have h1 := h.const_mul (M ^ 2)
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [← mul_div_assoc, ← integral_const_mul]
    refine div_le_div_of_nonneg_right (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((hw.integrable_norm_pow two_ne_zero).integrableOn.const_mul _) (ae_of_all _ fun x => ?_))
        (by positivity)
    simp only
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvw x) 2

lemma Division.leaving_permStaying (e : Division n m q) (π : Equiv.Perm (Fin q)) (x : Config n) :
    e.leaving (permute (e.permStaying π) x) = e.leaving x := by
  conv_lhs => rw [← e.join_leaving_staying x, e.permute_join, e.leaving_join]

/-- The algebra of the choice of the parameters. -/
private lemma far_algebra {C₀ B ε M d : ℝ} (hM : 0 ≤ M)
    (hd : C₀ * d ≤ ε / 2) (hMB : 2 * (C₀ * B) ≤ ε * M) :
    C₀ * (d * M + B) ≤ ε * M := by
  nlinarith [mul_le_mul_of_nonneg_right hd hM]

/-- **States far away.** -/
theorem exists_farState (hS : StayingEstimate) (hV : SlowVariation) {mol : Molecule} {E D : ℝ}
    {Ψ : Spins n → Config n → ℂ} {e : Division n m q} {𝒞 : Set (Config m)}
    (hΨ : IsLocalizedEigenvector mol E Ψ) (h : IsEscape Ψ e D 𝒞) :
    ∃ β > 0, ∃ C > 0, ∀ ε > 0, ∃ U G lU,
      IsFarState mol e (E + 1 / 2 * D ^ 2) β C ε {p | VanishesAt p Ψ} U G lU := by
  have hD := h.rate_pos
  choose g hg using fun σ => (hΨ.solution σ).exists_isH2Solution
  have hw := fun σ => (hg σ).hasH1Gradient.memLp
  -- The directions.
  obtain ⟨ν, hν, κ₁, hκ₁, hκ₁', hcone⟩ := exists_direction h.cone h.leaving_pos
  have hKc := isCompact_unitCap ν κ₁
  have hK𝒞 : unitCap ν κ₁ ⊆ 𝒞 := fun X hX => hcone X
    (norm_ne_zero_iff.1 (by rw [hX.1]; exact one_ne_zero)) (by rw [hX.1, mul_one]; exact hX.2)
  choose b₁ hb₁ hb₁w using fun σ => h.weight σ _ hK𝒞 hKc
  obtain ⟨b, hb, hbb⟩ := exists_pos_forall_le hb₁
  have hwt : ∀ σ, ∀ ε > 0, MemLp (fun x =>
      Real.exp ((D - ε) * ‖e.leaving x‖ + b * ‖e.staying x‖) • Ψ σ x) 2
        (volume.restrict {x | e.leaving x ∈ coneOver (unitCap ν κ₁)}) := by
    intro σ ε hε
    refine (hb₁w σ ε hε).mono ?_ (ae_of_all _ fun x => ?_)
    · have : Continuous fun x => Real.exp ((D - ε) * ‖e.leaving x‖ + b * ‖e.staying x‖) :=
        Real.continuous_exp.comp ((continuous_const.mul e.continuous_leaving.norm).add
          (continuous_const.mul e.continuous_staying.norm))
      exact this.aestronglyMeasurable.smul (hw σ).aestronglyMeasurable.restrict
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have := mul_le_mul_of_nonneg_right (hbb σ) (norm_nonneg (e.staying x))
      linarith
  -- The estimates.
  obtain ⟨β, hβ, a, ha, δ₀, hδ₀, R₀, hR₀, C₀, hC₀, hest⟩ := exists_patch_estimates hS hV mol e E
    h.leaving_pos hD h.cone hKc hK𝒞 (by positivity : 0 < b / 4)
  set κ := min κ₁ (a ^ 2 / 8) with hκdef
  have hκ : 0 < κ := by positivity
  have hκκ₁ : κ ≤ κ₁ := min_le_left _ _
  have hκ' : κ ≤ 1 / 2 := hκκ₁.trans hκ₁'
  have hκa : 8 * κ ≤ a ^ 2 := by
    have := min_le_right κ₁ (a ^ 2 / 8)
    linarith
  obtain ⟨Cf, hCf, hf⟩ := exists_escapeWeight_bound (4 / κ) ν
  refine ⟨β, hβ, 2 * C₀ + 1, by positivity, fun ε hε => ?_⟩
  -- The parameters.
  set δ := min δ₀ (ε / (4 * (C₀ + 1))) with hδdef
  have hδ : 0 < δ := by positivity
  set R := max R₀ (4 * (C₀ + 1) / ε) with hRdef
  have hR : 1 ≤ R := hR₀.trans (le_max_left _ _)
  have hR0 : 0 < R := by linarith
  have hdR : C₀ * (δ + 1 / R) ≤ ε / 2 := by
    have h1 : δ ≤ ε / (4 * (C₀ + 1)) := min_le_right _ _
    have h2 : 1 / R ≤ ε / (4 * (C₀ + 1)) := by
      rw [one_div_le hR0 (by positivity), one_div_div]
      exact le_max_right _ _
    have h3 : (C₀ + 1) * (ε / (4 * (C₀ + 1))) = ε / 4 := by field_simp
    have h4 : 0 < ε / (4 * (C₀ + 1)) := by positivity
    nlinarith
  set δ' := min (δ / (Cf + 1)) (min D (b / 4 * (κ / 4))) with hδ'def
  have hδ' : 0 < δ' := by positivity
  have hδD : δ' ≤ D := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ' * (4 / κ) ≤ b / 4 := by
    have h1 : δ' ≤ b / 4 * (κ / 4) := (min_le_right _ _).trans (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hδf : δ' * Cf ≤ δ := by
    have h1 : δ' ≤ δ / (Cf + 1) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hfb : ∀ (k : ℕ) (X : Config m), X ≠ 0 → ∀ j ∈ Finset.Icc 1 4,
      ‖iteratedFDeriv ℝ j (fun X => δ' * escapeWeight (4 / κ) ν k X) X‖ ≤
        δ * ‖X‖ ^ (1 - j : ℤ) := by
    intro k X hX j hj
    have h1 : ContDiffAt ℝ j (escapeWeight (4 / κ) ν k) X :=
      ((contDiffOn_escapeWeight (4 / κ) ν k).contDiffAt
        (isOpen_compl_singleton.mem_nhds hX)).of_le (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ j (δ' • escapeWeight (4 / κ) ν k) X‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply h1, norm_smul, Real.norm_of_nonneg hδ'.le]
    refine (mul_le_mul_of_nonneg_left (hf k X hX j hj) hδ'.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδf (zpow_nonneg (norm_nonneg _) _)
  -- The patches.
  obtain ⟨ψ, φ, Cφ, -, hφ, hφs⟩ := exists_isCutoff e ν hκ (by linarith : 0 < 2 * R)
  choose lv B₁ hpatch using fun σ => exists_escapePatch (hg σ) hν hκ hκ' hκκ₁ ha hκa hb hδ' hδD
    hδb hR hφ hfb (hwt σ)
  have hB₁ : ∀ σ, 0 ≤ B₁ σ := fun σ =>
    (integral_nonneg fun _ => sq_nonneg _).trans (hpatch σ 0).2.2.2.2.2.1
  set B := ∑ σ, B₁ σ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun σ _ => hB₁ σ
  let U : ℕ → Spins n → Config n → ℂ := fun k σ x =>
    Real.exp (e.escapeExponent D δ' κ ν k x) • φ x • Ψ σ x
  have hU := fun k σ => hest δ ⟨hδ, min_le_left _ _⟩ R (le_max_left _ _) _ _ _ _ (hpatch σ k).1
    (hpatch σ k).2.1 (hpatch σ k).2.2.1 (hpatch σ k).2.2.2.1 (hpatch σ k).2.2.2.2.1 (B₁ σ)
    (hpatch σ k).2.2.2.2.2.1 (hpatch σ k).2.2.2.2.2.2
  choose G lU hUH hUβ hUβ' hUG hUR hUR' using hU
  have hUm : ∀ k σ, MemLp (U k σ) 2 volume := fun k σ => (hUH k σ).hasH1Gradient.memLp
  -- The norms are not bounded.
  obtain ⟨k, hk⟩ : ∃ k, 2 * (C₀ * B) / ε + B < ∑ σ, ∫ x, ‖U k σ x‖ ^ 2 := by
    by_contra hc
    push Not at hc
    have hsub : roundCone ν (κ / 8) ⊆ 𝒞 := by
      intro X hX
      change (1 - κ / 8) * ‖X‖ < ⟪ν, X⟫_ℝ at hX
      refine hcone X (fun h0 => ?_) (le_trans (mul_le_mul_of_nonneg_right (by linarith)
        (norm_nonneg _)) hX.le)
      rw [h0, norm_zero, mul_zero, inner_zero_right] at hX
      exact lt_irrefl _ hX
    obtain ⟨σ, hσ⟩ := h.no_gain _ hsub (isDirectionCone_roundCone h.cone hν (by positivity) hsub)
      (κ / 4) (by positivity) (δ' / 2) (by positivity)
    refine hσ (memLp_of_bounded_patches (hg σ) hκ hκ' hδ' hD.le hφ
      (B := 2 * (C₀ * B) / ε + B) (fun k => hUm k σ)
      fun k => ?_)
    exact (Finset.single_le_sum (f := fun σ => ∫ x, ‖U k σ x‖ ^ 2)
      (fun σ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ σ)).trans (hc k)
  set M := ∑ σ, ∫ x, ‖U k σ x‖ ^ 2 with hM
  have hBε : 0 ≤ 2 * (C₀ * B) / ε := by positivity
  have hMB : B ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hMB' : 2 * (C₀ * B) ≤ ε * M := by
    have h1 : 2 * (C₀ * B) / ε ≤ M := by linarith
    rwa [div_le_iff₀ hε, mul_comm M] at h1
  have hbound : ∑ σ, C₀ * ((δ + 1 / R) * (∫ x, ‖U k σ x‖ ^ 2) + B₁ σ) ≤ ε * M := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact far_algebra hM0.le hdR hMB'
  refine ⟨U k, G k, lU k, hUH k, fun π σ => ?_, hM0, hUβ k, ?_, ?_, hUR k, ?_,
    fun p hp σ j ρ => ?_⟩
  · filter_upwards [hΨ.antisymmetric (e.permStaying π) σ] with x hx
    have h1 : e.escapeExponent D δ' κ ν k (permute (e.permStaying π) x) =
        e.escapeExponent D δ' κ ν k x := by
      simp only [Division.escapeExponent, Division.exponent, e.leaving_permStaying]
    simp only [U]
    rw [h1, hφs x _ (norm_permute _ x) (e.leaving_permStaying π x), hx, e.sign_permStaying]
    simp only [Complex.real_smul]
    ring
  · refine (Finset.sum_le_sum fun σ _ => hUβ' k σ).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    change C₀ * (M + B) ≤ _
    nlinarith
  · exact (Finset.sum_le_sum fun σ _ => hUG k σ).trans hbound
  · exact (Finset.sum_le_sum fun σ _ => hUR' k σ).trans hbound
  · refine VanishesWhen.of_norm_le (hp σ (e (.inr j))) (hw σ)
      (M := Real.exp (2 * δ' * k + D * |ρ|)) fun x => ?_
    by_cases hx : x ∈ {x : Config n | ‖e.leaving x‖ < ρ}
    swap
    · rw [Set.indicator_of_notMem hx, norm_zero]
      positivity
    rw [Set.indicator_of_mem hx]
    simp only [U]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (hφ.nonneg x)]
    refine mul_le_mul (Real.exp_le_exp.2 ?_)
      (mul_le_of_le_one_left (norm_nonneg _) (hφ.le_one x))
      (mul_nonneg (hφ.nonneg x) (norm_nonneg _)) (Real.exp_pos _).le
    refine (escapeExponent_le hκ hν hδ'.le k x).trans ?_
    have h1 : ‖e.leaving x‖ ≤ |ρ| := (le_of_lt hx).trans (le_abs_self ρ)
    have h2 := mul_le_mul_of_nonneg_left h1 hD.le
    have h3 := mul_nonneg hδ'.le (norm_nonneg (e.leaving x))
    linarith

/-- **The ion at infinity.** -/
theorem ionAtInfinity (hS : StayingEstimate) (hV : SlowVariation) (hLC : LocalCompactness) :
    IonAtInfinity := by
  intro mol n m q E D Ψ e 𝒞 hΨ h
  obtain ⟨β, hβ, C, hC, hfar⟩ := exists_farState hS hV hΨ h
  obtain ⟨ε₀, hε₀, K, hK, hnear⟩ := exists_nearlyIon e
  refine exists_localizedEigenvector hLC mol hβ (C := 16 * C) (Z := {p | VanishesAt p Ψ})
    fun ε hε => ?_
  obtain ⟨U, G, lU, hU⟩ := hfar (min ε₀ (ε / K)) (by positivity)
  obtain ⟨w, g, l, hw⟩ := hnear mol _ β C _ _ U G lU hC (by positivity) (min_le_left _ _) hU
  have h1 := mul_le_mul_of_nonneg_left (min_le_right ε₀ (ε / K)) hK.le
  rw [mul_div_cancel₀ _ hK.ne'] at h1
  exact ⟨w, g, l, hw.memH2, hw.antisymmetric, hw.pos, hw.memLp_weight, hw.weight_le,
    hw.residual_le.trans (mul_le_mul_of_nonneg_right h1 hw.pos.le), hw.zero⟩

end MolecularGround
