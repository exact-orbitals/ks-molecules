module

public import MolecularGround.Fractional.TrimerFilledLowest

/-! Reflection of the real local orbital equation and evenness of a lowest
orbital. -/

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- The linear part of the trimer reflection. -/
def mirrorDirection : R3 ≃ₗᵢ[ℝ] R3 :=
  (ℝ ∙ (g.position 2 - g.position 1))ᗮ.reflection

/-- The affine reflection written through its linear isometry. -/
theorem reflect_affine_forGradient (x : R3) : g.reflect x =
    g.mirrorDirection (x - g.position 1) + g.position 2 := by
  unfold reflect mirrorDirection
  dsimp only
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    real_inner_comm, two_smul, sub_smul, one_smul, mul_div_assoc, two_mul, add_smul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  abel_nf

/-- A weak gradient transported by reflection of its argument. -/
def mirrorGradient (d : Fin 3 → R3 → ℝ) (i : Fin 3) (x : R3) : ℝ :=
  ∑ j, g.mirrorDirection (EuclideanSpace.single i 1) j * d j (g.reflect x)

/-- Reflection transports the weak H¹ gradient by the same isometry. -/
theorem hasH1Gradient_mirror {u : R3 → ℝ} {d : Fin 3 → R3 → ℝ}
    (h : HasH1Gradient u d) : HasH1Gradient (u ∘ g.reflect) (g.mirrorGradient d) := by
  have h' := ((h.translate (g.position 2)).comp_isometry g.mirrorDirection).translate (-g.position 1)
  unfold mirrorGradient
  simpa only [Function.comp_def, ← sub_eq_add_neg, ← g.reflect_affine_forGradient, mirrorGradient,
    smul_eq_mul] using h'

private theorem locallyMemLp_mirror {u : R3 → ℝ} {p : ℝ≥0∞}
    (h : LocallyMemLp Set.univ u p) : LocallyMemLp Set.univ (u ∘ g.reflect) p := by
  intro K _ hK
  have hK' := hK.image g.oneBodyMirror.continuous
  exact ((h _ (Set.subset_univ _) hK').comp_measurePreserving
    (g.oneBodyMirror_measurePreserving.restrict_preimage hK'.measurableSet)).mono_measure
      (Measure.restrict_mono (Set.subset_preimage_image _ K) le_rfl)

private theorem mirrorDirection_symm_coeff (i j : Fin 3) :
    g.mirrorDirection (EuclideanSpace.single i 1) j =
      g.mirrorDirection (EuclideanSpace.single j 1) i := by
  have he := g.mirrorDirection.inner_map_eq_flip
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [show g.mirrorDirection.symm = g.mirrorDirection from Submodule.reflection_symm] at he
  rw [real_inner_comm (EuclideanSpace.single j 1) (g.mirrorDirection (EuclideanSpace.single i 1)),
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at he
  simpa using he

/-- Local real orbital equations reflect through the same common potential. -/
theorem orbitalSolution_mirror {v u : R3 → ℝ} {d : Fin 3 → R3 → ℝ} {E : ℝ}
    (hv : v ∘ g.reflect =ᵐ[volume] v) (h : IsOrbitalSolution v u d E) :
    IsOrbitalSolution v (u ∘ g.reflect) (g.mirrorGradient d) E := by
  refine ⟨g.hasH1Gradient_mirror h.hasH1Gradient, g.locallyMemLp_mirror h.bounded, ?_⟩
  intro a da ha hca
  have ha' := IsLocalH1.of_hasH1Gradient (g.hasH1Gradient_mirror (ha.hasH1Gradient hca))
    (g.locallyMemLp_mirror ha.bounded)
  have hca' := hca.comp_homeomorph g.oneBodyMirror.toHomeomorph
  have he := h.equation _ _ ha' hca'
  have mp := g.oneBodyMirror_measurePreserving
  have emb := g.oneBodyMirror.toHomeomorph.measurableEmbedding
  have hkin : (∫ x, ∑ i, da i x * g.mirrorGradient d i x) =
      ∫ x, ∑ i, g.mirrorGradient da i x * d i x := by
    rw [← mp.integral_comp emb (fun x => ∑ i, g.mirrorGradient da i x * d i x)]
    congr 1
    funext x
    simp only [mirrorGradient, g.reflect_involutive, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [g.mirrorDirection_symm_coeff i j]
    ring
  have hpot : (∫ x, v x * (a x * (u ∘ g.reflect) x)) =
      ∫ x, v x * ((a ∘ g.reflect) x * u x) := by
    simp only [Function.comp_apply]
    rw [← mp.integral_comp emb (fun x => v x * (a (g.reflect x) * u x))]
    exact integral_congr_ae (hv.mono fun x hx => by
      change v (g.reflect x) = v x at hx
      change v x * (a x * u (g.reflect x)) = v (g.reflect x) * (a (g.reflect (g.reflect x)) * u (g.reflect x))
      rw [hx, g.reflect_involutive])
  have hmass : (∫ x, a x * (u ∘ g.reflect) x) = ∫ x, (a ∘ g.reflect) x * u x := by
    simp only [Function.comp_apply]
    rw [← mp.integral_comp emb (fun x => a (g.reflect x) * u x)]
    simp only [g.reflect_involutive]
  rw [hkin, hpot, hmass]
  exact he

/-- Subtract two local orbital solutions at the same energy. -/
theorem orbitalSolution_sub {v u w : R3 → ℝ} {du dw : Fin 3 → R3 → ℝ} {E : ℝ}
    (hv : LocallyIntegrable v volume) (hu : IsOrbitalSolution v u du E)
    (hw : IsOrbitalSolution v w dw E) :
    IsOrbitalSolution v (fun x => u x - w x) (fun i x => du i x - dw i x) E := by
  refine ⟨hu.hasH1Gradient.sub hw.hasH1Gradient, hu.bounded.sub hw.bounded, ?_⟩
  intro a da ha hca
  have huI := integral_formDensity hv E ha hca hu.isLocalH1
  have hwI := integral_formDensity hv E ha hca hw.isLocalH1
  have hd := IsLocalH1.of_hasH1Gradient (hu.hasH1Gradient.sub hw.hasH1Gradient) (hu.bounded.sub hw.bounded)
  have hdI := integral_formDensity hv E ha hca hd
  have hsub (x : R3) :
      formDensity v E a da (fun y => u y - w y) (fun i y => du i y - dw i y) x =
        formDensity v E a da u du x - formDensity v E a da w dw x := by
    simp only [formDensity, mul_sub, Finset.sum_sub_distrib]
    ring
  have hzU : (∫ x, formDensity v E a da u du x) = 0 := by
    rw [huI.2, hu.equation a da ha hca, sub_self]
  have hzW : (∫ x, formDensity v E a da w dw x) = 0 := by
    rw [hwI.2, hw.equation a da ha hca, sub_self]
  have hzD := integral_congr_ae (ae_of_all (volume : Measure R3) hsub)
  rw [integral_sub huI.1 hwI.1, hzU, hzW, sub_self, hdI.2] at hzD
  exact sub_eq_zero.mp hzD

/-- Every real lowest orbital of a mirror-even local potential is even.
Its odd difference with its reflection would be another lowest orbital,
whose constant sign is incompatible with oddness. -/
theorem lowest_orbital_mirror_even {v u : R3 → ℝ} {d : Fin 3 → R3 → ℝ} {E : ℝ}
    (hv : v ∘ g.reflect =ᵐ[volume] v) (hV : LocallyIntegrable v volume)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C)
    (h : IsOrbitalSolution v u d E)
    (hlower : ∀ a da, IsLocalH1 Set.univ a da → HasCompactSupport a →
      E * ∫ x, a x ^ 2 ≤ 1 / 2 * (∫ x, ∑ k, da k x ^ 2) + ∫ x, v x * a x ^ 2) :
    u ∘ g.reflect =ᵐ[volume] u := by
  let w : R3 → ℝ := fun x => u x - u (g.reflect x)
  have hw := orbitalSolution_sub hV h (g.orbitalSolution_mirror hv h)
  obtain ⟨c, hc, hs⟩ := orbital_constant_sign hw (hw.abs hV hlower) hV hvb
  have hs' : ∀ᵐ x, c * w (g.reflect x) = ‖w (g.reflect x)‖ :=
    g.oneBodyMirror_measurePreserving.quasiMeasurePreserving.ae hs
  have hodd (x : R3) : w (g.reflect x) = -w x := by
    simp only [w, g.reflect_involutive]
    ring
  filter_upwards [hs, hs'] with x hx hx'
  change c * w x = ‖w x‖ at hx
  rw [hodd, norm_neg] at hx'
  have hzero : w x = 0 := by
    rcases hc with rfl | rfl <;> linarith
  exact (sub_eq_zero.mp hzero).symm

/-- The unique fully occupied line of the real inverse is mirror-even. -/
theorem exists_filled_evenLowest {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
    {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ}
    (h : SolvesLocalPotentialEquations ρ v X T d F ε)
    (hρ : Continuous ρ) (hN : 2 < N) (hN' : N < 4)
    (hv : v ∘ g.reflect =ᵐ[volume] v)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C) :
    ∃ i, X.occupation i = 2 ∧ ε i < 0 ∧
      (∀ j, X.occupation j = 2 → j = i) ∧ X.orbital i ∘ g.reflect =ᵐ[volume] X.orbital i := by
  obtain ⟨i, _, hi, hε, huniq, _, _, _⟩ := h.exists_filled_negativeLowest hρ hN hN' hvb
  have hi₀ : X.occupation i ≠ 0 := by rw [hi]; norm_num
  refine ⟨i, hi, hε, huniq, g.lowest_orbital_mirror_even hv h.locallyIntegrable hvb
    (h.isOrbitalSolution hρ hi₀) fun a da ha hca => ?_⟩
  have hform := h.lower a da (ha.memLp_top hca) hca (ha.hasH1Gradient hca)
  have hB := mul_le_mul_of_nonpos_left (h.sum_sq_integral_le (ha.hasH1Gradient hca).memLp) hε.le
  refine hB.trans (le_trans ?_ hform)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => by rw [huniq j ((h.filled j).1 hj)]

/-- An occupied orbital that fails to be mirror-even produces a nonzero
odd local solution at Fermi zero by taking its odd part. -/
theorem odd_part_zero_mode {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
    {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ}
    (h : SolvesLocalPotentialEquations ρ v X T d F ε)
    (hρ : Continuous ρ) (hN : 2 < N) (hN' : N < 4)
    (hv : v ∘ g.reflect =ᵐ[volume] v)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C)
    {i : ℕ} (hi : X.occupation i ≠ 0)
    (hne : ¬ X.orbital i ∘ g.reflect =ᵐ[volume] X.orbital i) :
    ∃ (u : R3 → ℝ) (du : Fin 3 → R3 → ℝ),
      IsOrbitalSolution v u du 0 ∧ (∀ x, u (g.reflect x) = -u x) ∧ ¬ u =ᵐ[volume] 0 := by
  obtain ⟨j, _, _, hj, he⟩ := g.exists_filled_evenLowest h hρ hN hN' hv hvb
  have hiF : i ∉ F := fun hiF => hne ((hj i ((h.filled i).1 hiF)).symm ▸ he)
  have hsol := h.isOrbitalSolution hρ hi
  rw [(h.energy i hi).2 hiF] at hsol
  let u : R3 → ℝ := fun x => X.orbital i x - X.orbital i (g.reflect x)
  refine ⟨u, _, orbitalSolution_sub h.locallyIntegrable hsol (g.orbitalSolution_mirror hv hsol), ?_, ?_⟩
  · intro x
    simp only [u, g.reflect_involutive]
    ring
  · intro hz
    exact hne (hz.mono fun x hx => (sub_eq_zero.mp hx).symm)

end MolecularGround.Fractional.EquilateralTrimer
