module

public import MolecularGround.Fractional.TrimerOddSectorFloor
public import MolecularGround.Fractional.TrimerBridgeOddReduction

/-! The positive mirror half-space, its odd test extension and the
Dirichlet form floor of the actual zero-gauge inverse. -/

open MeasureTheory
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- A signed coordinate proportional to distance from the mirror. -/
def mirrorHeight (x : R3) : ℝ :=
  ⟪x - g.position 1, g.position 2 - g.position 1⟫_ℝ - ‖g.position 2 - g.position 1‖ ^ 2 / 2

/-- One of the two open half-spaces separated by the mirror. -/
def positiveMirrorHalf : Set R3 := {x | 0 < g.mirrorHeight x}

theorem mirrorHeight_reflect (x : R3) : g.mirrorHeight (g.reflect x) = -g.mirrorHeight x := by
  let b := g.position 2 - g.position 1
  have hb : b ≠ 0 := sub_ne_zero.mpr fun he => (by decide : (2 : Fin 3) ≠ 1) (g.injective he)
  have hsq : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  unfold mirrorHeight reflect
  change ⟪x - (2 * ⟪x - g.position 1, b⟫_ℝ / ‖b‖ ^ 2 - 1) • b - g.position 1, b⟫_ℝ - ‖b‖ ^ 2 / 2 =
    -(⟪x - g.position 1, b⟫_ℝ - ‖b‖ ^ 2 / 2)
  rw [sub_right_comm, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem reflect_eq_self_of_mirrorHeight_zero {x : R3} (hx : g.mirrorHeight x = 0) :
    g.reflect x = x := by
  let b := g.position 2 - g.position 1
  have hb : b ≠ 0 := sub_ne_zero.mpr fun he => (by decide : (2 : Fin 3) ≠ 1) (g.injective he)
  have hsq : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  change ⟪x - g.position 1, b⟫_ℝ - ‖b‖ ^ 2 / 2 = 0 at hx
  have he : 2 * ⟪x - g.position 1, b⟫_ℝ / ‖b‖ ^ 2 - 1 = 0 := by
    rw [sub_eq_zero, div_eq_iff hsq]
    linarith
  change x - (2 * ⟪x - g.position 1, b⟫_ℝ / ‖b‖ ^ 2 - 1) • b = x
  rw [he, zero_smul, sub_zero]

/-- A nonzero real odd orbital has nonzero restriction to the open
positive side. Its values on the fixed plane vanish by oddness. -/
theorem odd_nonzero_on_positiveMirrorHalf {u : R3 → ℝ}
    (hOdd : ∀ x, u (g.reflect x) = -u x) (hNe : ¬ u =ᵐ[volume] 0) :
    ¬ ∀ᵐ x, x ∈ g.positiveMirrorHalf → u x = 0 := by
  intro he
  have he' := g.oneBodyMirror_measurePreserving.quasiMeasurePreserving.ae he
  apply hNe
  filter_upwards [he, he'] with x hx hx'
  change u x = 0
  rcases lt_trichotomy 0 (g.mirrorHeight x) with hp | hz | hn
  · exact hx hp
  · have h := hOdd x
    rw [g.reflect_eq_self_of_mirrorHeight_zero hz.symm] at h
    linarith
  · have hmem : g.reflect x ∈ g.positiveMirrorHalf := by
      change 0 < g.mirrorHeight (g.reflect x)
      rw [g.mirrorHeight_reflect]
      linarith
    have h := hx' hmem
    rw [hOdd x, neg_eq_zero] at h
    exact h

private theorem mirrorHeight_continuous : Continuous g.mirrorHeight := by
  unfold mirrorHeight
  fun_prop

theorem isOpen_positiveMirrorHalf : IsOpen g.positiveMirrorHalf :=
  isOpen_lt continuous_const g.mirrorHeight_continuous

/-- The spatial mirror is smooth on the entire one-electron space. -/
theorem mirror_contDiff : ContDiff ℝ ∞ g.reflect := by
  have he : g.reflect = fun x => g.mirrorDirection (x - g.position 1) + g.position 2 := by
    funext x
    unfold reflect mirrorDirection
    dsimp only
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      real_inner_comm, two_smul, sub_smul, one_smul, mul_div_assoc, two_mul, add_smul]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    abel_nf
  rw [he]
  exact (g.mirrorDirection.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const

private theorem realTest_reflect {f : R3 → ℝ} (hf : IsTest f) : IsTest (f ∘ g.reflect) :=
  ⟨hf.smooth.comp g.mirror_contDiff, hf.compact.comp_homeomorph g.oneBodyMirror.toHomeomorph⟩

/-- Odd extension of a compact interior Dirichlet test by subtraction of
its reflected copy. -/
def oddDirichletTest (f : R3 → ℝ) (x : R3) : ℝ := f x - f (g.reflect x)

theorem oddDirichletTest_isTest {f : R3 → ℝ} (hf : IsTest f) : IsTest (g.oddDirichletTest f) :=
  isTest_sub hf (g.realTest_reflect hf)

theorem oddDirichletTest_isOdd (f : R3 → ℝ) (x : R3) :
    g.oddDirichletTest f (g.reflect x) = -g.oddDirichletTest f x := by
  unfold oddDirichletTest
  rw [g.reflect_involutive]
  ring

private theorem realPotentialForm_reflect_even {v f : R3 → ℝ}
    (hv : v ∘ g.reflect =ᵐ[volume] v) (hf : IsTest f) :
    potentialForm v (f ∘ g.reflect) = potentialForm v f := by
  have hC := g.potentialForm_reflect v (hf.clm Complex.ofRealCLM)
  have hv' : potentialForm (v ∘ g.reflect) (f ∘ g.reflect) = potentialForm v (f ∘ g.reflect) := by
    unfold potentialForm
    congr 1
    exact integral_congr_ae (hv.mono fun x hx => by
      change v (g.reflect x) * _ = v x * _
      rw [show v (g.reflect x) = v x from hx])
  rw [← hv']
  rw [← potentialForm_ofReal (v ∘ g.reflect) (g.realTest_reflect hf), ← potentialForm_ofReal v hf]
  exact hC

/-- Reflection of compact positive-side supports has disjoint support and
the odd extension exactly doubles the form energy. -/
theorem potentialForm_oddDirichletTest {v f : R3 → ℝ}
    (hv : v ∘ g.reflect =ᵐ[volume] v) (hV : LocallyIntegrable v volume)
    (hf : IsTest f) (hSupp : tsupport f ⊆ g.positiveMirrorHalf) :
    potentialForm v (g.oddDirichletTest f) = 2 * potentialForm v f := by
  let fr : R3 → ℝ := f ∘ g.reflect
  have hfr := g.realTest_reflect hf
  have hDisj : Disjoint (tsupport f) (tsupport fr) := by
    refine Set.disjoint_left.2 fun x hx hy => ?_
    have hr : g.reflect x ∈ tsupport f := by
      have hh := tsupport_comp_eq_preimage f g.oneBodyMirror.toHomeomorph
      exact Set.mem_preimage.mp (hh ▸ hy)
    have h₁ := hSupp hx
    have h₂ := hSupp hr
    change 0 < g.mirrorHeight x at h₁
    change 0 < g.mirrorHeight (g.reflect x) at h₂
    rw [g.mirrorHeight_reflect] at h₂
    linarith
  have hfI : Integrable (fun x => v x * ‖f x‖ ^ 2) := by
    have hc : HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
      hf.compact.comp_left (g := fun z : ℝ => ‖z‖ ^ 2) (by simp)
    exact integrable_mul_of_bounded hV ((hf.smooth.continuous.norm.pow 2).memLp_top_of_hasCompactSupport hc volume) hc
  have hfrI : Integrable (fun x => v x * ‖fr x‖ ^ 2) := by
    have hc : HasCompactSupport (fun x => ‖fr x‖ ^ 2) :=
      hfr.compact.comp_left (g := fun z : ℝ => ‖z‖ ^ 2) (by simp)
    exact integrable_mul_of_bounded hV ((hfr.smooth.continuous.norm.pow 2).memLp_top_of_hasCompactSupport hc volume) hc
  have hcases (x : R3) : x ∉ tsupport f ∨ x ∉ tsupport fr :=
    not_and_or.mp (fun hx => Set.disjoint_left.mp hDisj hx.1 hx.2)
  have hK (a : Fin 3) (x : R3) : ‖partialDeriv a (f - fr) x‖ ^ 2 =
      ‖partialDeriv a f x‖ ^ 2 + ‖partialDeriv a fr x‖ ^ 2 := by
    rw [partialDeriv_sub hf hfr]
    rcases hcases x with hx | hx
    · rw [partialDeriv_eq_zero_of_notMem_tsupport hx, zero_sub, norm_neg, norm_zero,
        zero_pow two_ne_zero, zero_add]
    · rw [partialDeriv_eq_zero_of_notMem_tsupport hx, sub_zero, norm_zero,
        zero_pow two_ne_zero, add_zero]
  have hVeq (x : R3) : v x * ‖(f - fr) x‖ ^ 2 = v x * ‖f x‖ ^ 2 + v x * ‖fr x‖ ^ 2 := by
    rcases hcases x with hx | hx
    · simp [Pi.sub_apply, image_eq_zero_of_notMem_tsupport hx]
    · simp [Pi.sub_apply, image_eq_zero_of_notMem_tsupport hx]
  change potentialForm v (f - fr) = _
  have hrEq : potentialForm v fr = potentialForm v f := g.realPotentialForm_reflect_even hv hf
  unfold potentialForm at hrEq ⊢
  simp_rw [hK, Finset.sum_add_distrib, hVeq]
  rw [integral_add (integrable_finsetSum _ fun a _ => (hf.partialDeriv a).memLp.integrable_norm_pow two_ne_zero)
    (integrable_finsetSum _ fun a _ => (hfr.partialDeriv a).memLp.integrable_norm_pow two_ne_zero),
    integral_add hfI hfrI]
  linarith

/-- The positive half-space Dirichlet core has zero as a lower form
bound in the actual Fermi gauge. -/
theorem dirichlet_core_nonneg {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
    {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ}
    (h : SolvesLocalPotentialEquations ρ v X T d F ε)
    (hρ : Continuous ρ) (hN : 2 < N) (hN' : N < 4) (hv : v ∘ g.reflect =ᵐ[volume] v)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C)
    {f : R3 → ℝ} (hf : IsTest f) (hSupp : tsupport f ⊆ g.positiveMirrorHalf) :
    0 ≤ potentialForm v f := by
  have ht := g.oddDirichletTest_isTest hf
  have hodd := ae_of_all (volume : Measure R3) (g.oddDirichletTest_isOdd f)
  have h0 := g.odd_compact_form_nonneg h hρ hN hN' hv hvb
    (IsLocalH1.of_contDiff ht.smooth) ht.compact hodd
  have hFloor : 0 ≤ potentialForm v (g.oddDirichletTest f) := by
    simpa only [potentialForm, Real.norm_eq_abs, sq_abs] using h0
  rw [g.potentialForm_oddDirichletTest hv h.locallyIntegrable hf hSupp] at hFloor
  linarith

end MolecularGround.Fractional.EquilateralTrimer
