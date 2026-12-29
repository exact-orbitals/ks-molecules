module

public import MolecularGround.Fractional.TrimerMirrorGround
public import MolecularGround.Analysis.LocalizedSpinLift

/-! Three-electron spatial comparison and the fermionic trimer. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

private def pick (σ : Spins 3) : Equiv.Perm (Fin 3) :=
  Equiv.swap 2 (if σ 2 = 1 then 2 else if σ 1 = 1 then 1 else 0)

private def weight (σ : Spins 3) : ℤ :=
  if (Finset.univ.filter fun i => σ i = 0).card = 2 then Equiv.Perm.sign (pick σ) else 0

set_option maxHeartbeats 1500000 in
private lemma pick_cases :
    ∀ (π : Equiv.Perm (Fin 3)) (σ : Spins 3),
      (weight (σ ∘ π) = 0 ∧ weight σ = 0) ∨
      (π * pick (σ ∘ π) = pick σ ∧ weight (σ ∘ π) = Equiv.Perm.sign π * weight σ) ∨
      (π * pick (σ ∘ π) = pick σ * Equiv.swap 0 1 ∧
        weight (σ ∘ π) = -(Equiv.Perm.sign π * weight σ)) := by
  decide +kernel

private lemma pick_antisymmetric (f : Config 3 → ℂ)
    (hf : ∀ᵐ x, f (permute (Equiv.swap 0 1) x) = -f x) :
    IsAntisymmetric (fun σ x => (weight σ : ℝ) • f (permute (pick σ) x)) := by
  intro π σ
  filter_upwards [(measurePreserving_permute (pick σ)).quasiMeasurePreserving.ae hf] with x hx
  rw [permute_comp]
  rcases pick_cases π σ with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp [h₁,h₂]
  · simp [h₁,h₂,Complex.real_smul,mul_assoc]
  · rw [h₁, ← permute_comp, hx, h₂]
    simp [Complex.real_smul,mul_assoc]

private lemma orbit_energy (mol : Molecule) (π : Equiv.Perm (Fin 3)) (c : ℝ)
    (f : Config 3 → ℂ) (df : Fin 3 × Fin 3 → Config 3 → ℂ) :
    energyForm mol (fun x => c • f (permute π x))
      (fun i x => c • df ((Equiv.prodCongr π (Equiv.refl (Fin 3))).symm i) (permute π x)) =
      c ^ 2 * energyForm mol f df := by
  have hV (x : Config 3) : mol.coulombEnergy x = mol.coulombEnergy (permute π x) := by
    have h2 := coulombEnergy_sub_staying mol (permDivision π) x
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, neg_zero, add_zero,
      mul_zero, sub_eq_zero] at h2
    exact h2
  have hm : MeasurableEmbedding (permute π) := by
    rw [← funext (permuteL_apply π)]
    exact (permuteL π).toHomeomorph.measurableEmbedding
  unfold energyForm
  conv_rhs =>
    rw [← (measurePreserving_permute π).integral_comp hm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
  rw [Equiv.sum_comp (Equiv.prodCongr π (Equiv.refl (Fin 3))).symm
    (fun j => ‖df j (permute π x)‖ ^ 2), hV x]
  ring

/-- One transposition-odd scalar trial supplies a fermionic upper bound.
The construction copies it into the three spin strings of projection one half. -/
theorem ground_le_of_odd_trial {B : ℝ} {f : Config 3 → ℂ} {df : Fin 3 × Fin 3 → Config 3 → ℂ}
    (hf : HasH1Gradient f df) (hodd : ∀ᵐ x, f (permute (Equiv.swap 0 1) x) = -f x)
    (hn : 0 < ∫ x, ‖f x‖ ^ 2)
    (he : energyForm g.molecule f df ≤ B * ∫ x, ‖f x‖ ^ 2) :
    groundEnergy g.molecule 3 ≤ (B : EReal) := by
  have h1 (σ : Spins 3) : HasH1Gradient (fun x => (weight σ : ℝ) • f (permute (pick σ) x))
      (fun i x => (weight σ : ℝ) • df ((Equiv.prodCongr (pick σ)
        (Equiv.refl (Fin 3))).symm i) (permute (pick σ) x)) := by
    have hH := hf.reindex (Equiv.prodCongr (pick σ) (Equiv.refl (Fin 3))).symm
    change HasH1Gradient (fun x => f (permuteL (pick σ) x))
      (fun i x => df ((Equiv.prodCongr (pick σ) (Equiv.refl (Fin 3))).symm i)
        (permuteL (pick σ) x)) at hH
    simp only [permuteL_apply] at hH
    exact hH.const_smul _
  let t : State g.molecule 3 := .of _ _ h1 (pick_antisymmetric f hodd)
  have hm (σ : Spins 3) : (∫ x, ‖t.ψ σ x‖ ^ 2) = (weight σ : ℝ) ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
    have hme : MeasurableEmbedding (permute (pick σ)) := by
      rw [← funext (permuteL_apply _)]
      exact (permuteL _).toHomeomorph.measurableEmbedding
    simp only [t, State.of, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
    rw [(measurePreserving_permute (pick σ)).integral_comp hme (fun x => ‖f x‖ ^ 2)]
  have hp : 0 < t.normSq := by
    unfold State.normSq
    simp_rw [hm]
    refine Finset.sum_pos' (fun _ _ => mul_nonneg (sq_nonneg _) hn.le)
      ⟨![0,0,1], Finset.mem_univ _, ?_⟩
    rw [show weight ![0,0,1] = 1 from by decide]
    simpa using hn
  have ht : t.energy ≤ B * t.normSq := by
    rw [t.energy_eq, State.normSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [hm, mul_left_comm B]
    exact (orbit_energy _ (pick σ) (weight σ : ℝ) f df).trans_le
      (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  obtain ⟨s, hs⟩ := g.exists_neutral_ground
  have hx := t.excess_nonneg hs.2.le
  rw [State.excess, sub_nonneg] at hx
  rw [← hs.2]
  exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_right (hx.trans ht) hp)

private lemma perm_integral (π : Equiv.Perm (Fin 3)) (f : Config 3 → ℂ) :
    (∫ x, f (permute π x)) = ∫ x, f x := by
  rw [← funext (permuteL_apply π)]
  exact (permuteL π).measurePreserving.integral_comp (permuteL π).toHomeomorph.measurableEmbedding f

private lemma cycle_integral (f : Config 3 → ℂ) :
    (∫ x, f (g.cycleConfig x)) = ∫ x, f x := by
  have h (k : EquilateralTrimer D) (w : Config 3 → ℂ) :
      (∫ x, w (k.reflectConfig x)) = ∫ x, w x := by
    let e : Config 3 ≃ᵐ Config 3 :=
      ⟨⟨k.reflectConfig, k.reflectConfig, k.reflectConfig_involutive, k.reflectConfig_involutive⟩,
        k.reflectConfig_mp.measurable, k.reflectConfig_mp.measurable⟩
    exact k.reflectConfig_mp.integral_comp e.measurableEmbedding w
  unfold cycleConfig
  rw [h g (fun y => f (g.otherMirror.reflectConfig (g.reflectConfig (g.otherMirror.reflectConfig y)))),
    h g.otherMirror (fun y => f (g.otherMirror.reflectConfig (g.reflectConfig y))),
    h g (fun y => f (g.otherMirror.reflectConfig y)), h g.otherMirror f]

private lemma cycle_mp : MeasurePreserving (g.cycleConfig (n := 3)) volume volume :=
  g.otherMirror.reflectConfig_mp.comp (g.reflectConfig_mp.comp
    (g.otherMirror.reflectConfig_mp.comp g.reflectConfig_mp))

/-- Every spin string repeats a spin. Thus its amplitude is orthogonal to
the permutation-trivial spatial mode. -/
theorem trivial_orthogonal (s : State g.molecule 3) (σ : Spins 3) (h : Config 3 → ℂ)
    (hh : ∀ π, ∀ᵐ x, h (permute π x) = h x) :
    (∫ x, ⟪h x, s.ψ σ x⟫_ℂ) = 0 := by
  have hp : ∀ τ : Spins 3, ∃ π : Equiv.Perm (Fin 3),
      τ ∘ π = τ ∧ (Equiv.Perm.sign π : ℤ) = -1 := by decide +kernel
  obtain ⟨π, hπ, he⟩ := hp σ
  have h₁ := perm_integral π (fun x => ⟪h x, s.ψ σ x⟫_ℂ)
  have h₂ : (∫ x, ⟪h (permute π x), s.ψ σ (permute π x)⟫_ℂ) =
      -(∫ x, ⟪h x, s.ψ σ x⟫_ℂ) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hh π, s.antisymmetric π σ] with x hx hy
    rw [hπ, he] at hy
    simp [hx, hy]
  linear_combination (h₂ - h₁) / 2

private lemma int_pair {f w : Config 3 → ℂ} (hf : MemLp f 2 volume) (hw : MemLp w 2 volume) :
    Integrable (fun x => ⟪f x, w x⟫_ℂ) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hw.toLp w)).congr ?_
  filter_upwards [hf.coeFn_toLp, hw.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- The standard representation has vanishing cyclic average. -/
theorem standard_orthogonal {f w : Config 3 → ℂ} (hf : MemLp f 2 volume)
    (hw : MemLp w 2 volume) (hfix : ∀ᵐ x, w (g.cycleConfig x) = w x)
    (hstd : ∀ᵐ x, f x + f (g.cycleConfig x) + f (g.cycleConfig (g.cycleConfig x)) = 0) :
    (∫ x, ⟪f x, w x⟫_ℂ) = 0 := by
  let C := g.cycleConfig (n := 3)
  have h (v : Config 3 → ℂ) : (∫ x, ⟪v (C x), w x⟫_ℂ) = ∫ x, ⟪v x, w x⟫_ℂ := by
    rw [← g.cycle_integral (fun x => ⟪v x, w x⟫_ℂ)]
    refine integral_congr_ae ?_
    filter_upwards [hfix] with x hx
    rw [hx]
  have hx : (∫ x, (⟪f x, w x⟫_ℂ + ⟪f (C x), w x⟫_ℂ) + ⟪f (C (C x)), w x⟫_ℂ) = 0 := by
    rw [← integral_zero (α := Config 3) (G := ℂ) (μ := volume)]
    refine integral_congr_ae ?_
    filter_upwards [hstd] with x he
    rw [← inner_add_left, ← inner_add_left, show f x + f (C x) + f (C (C x)) = 0 from he,
      inner_zero_left]
  have i₁ : Integrable (fun x => ⟪f (C x), w x⟫_ℂ) :=
    int_pair (hf.comp_measurePreserving g.cycle_mp) hw
  have i₂ : Integrable (fun x => ⟪f (C (C x)), w x⟫_ℂ) :=
    int_pair (hf.comp_measurePreserving (g.cycle_mp.comp g.cycle_mp)) hw
  have i₀ := int_pair hf hw
  have i₀₁ : Integrable (fun x => ⟪f x, w x⟫_ℂ + ⟪f (C x), w x⟫_ℂ) := i₀.add i₁
  rw [integral_add i₀₁ i₂, integral_add i₀ i₁, h (fun x => f (C x)), h f] at hx
  linear_combination hx / 3

/-- Scalar comparison at the alternating level. Only the trivial mode and
the four standard modes must be removed from the spatial quadratic form. -/
structure SpatialFloor (A : ℝ) where
  trivial : Config 3 → ℂ
  standard : Fin 4 → Config 3 → ℂ
  symmetric : ∀ π, ∀ᵐ x, trivial (permute π x) = trivial x
  mem : ∀ i, MemLp (standard i) 2 volume
  average : ∀ i, ∀ᵐ x, standard i x + standard i (g.cycleConfig x) +
    standard i (g.cycleConfig (g.cycleConfig x)) = 0
  lower : ∀ (w : Config 3 → ℂ) (dw : Fin 3 × Fin 3 → Config 3 → ℂ), HasH1Gradient w dw →
    (∫ x, ⟪trivial x, w x⟫_ℂ) = 0 → (∀ i, (∫ x, ⟪standard i x, w x⟫_ℂ) = 0) →
    A * (∫ x, ‖w x‖ ^ 2) ≤ energyForm g.molecule w dw

theorem SpatialFloor.cycle_lower {g : EquilateralTrimer D} {A : ℝ} (F : g.SpatialFloor A)
    (s : State g.molecule 3) (hs : s.IsNormalized)
    (hc : ∀ σ, ∀ᵐ x, s.ψ σ (g.cycleConfig x) = s.ψ σ x) : A ≤ s.energy := by
  have hσ (σ) := F.lower (s.ψ σ) (s.grad σ) (s.hasH1Gradient σ)
    (g.trivial_orthogonal s σ _ F.symmetric)
    (fun i => g.standard_orthogonal (F.mem i) (s.hasH1Gradient σ).memLp (hc σ) (F.average i))
  have ht := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hσ σ
  unfold State.IsNormalized at hs
  rw [← Finset.mul_sum, hs, mul_one, ← s.energy_eq] at ht
  exact ht

theorem neutralExchange_of_spatial {E a b : ℝ} (h : ExchangeComparison a b)
    (F : g.SpatialFloor (E + a)) {f : Config 3 → ℂ} {df : Fin 3 × Fin 3 → Config 3 → ℂ}
    (hf : HasH1Gradient f df) (hodd : ∀ᵐ x, f (permute (Equiv.swap 0 1) x) = -f x)
    (hn : 0 < ∫ x, ‖f x‖ ^ 2)
    (he : energyForm g.molecule f df ≤ (E + b) * ∫ x, ‖f x‖ ^ 2) :
    Nonempty g.NeutralExchange :=
  ⟨⟨E,a,b,h,g.ground_le_of_odd_trial hf hodd hn he,fun s hs => F.cycle_lower s hs.1⟩⟩

end MolecularGround.Fractional.EquilateralTrimer
