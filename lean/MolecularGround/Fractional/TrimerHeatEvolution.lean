module

public import MolecularGround.Fractional.TrimerHeatCalculus

/-! Scalar heat evolution for the interacting three-electron Hamiltonian. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

namespace HeatResolvent
open HeatCalculus

variable {mol : Molecule} (H : HeatResolvent mol) (E : ℝ)

private theorem heat_smul (A : HeatSpace →L[ℂ] HeatSpace) (c : ℝ) (u : HeatSpace) :
    A (c • u) = c • A u := (A.restrictScalars ℝ).map_smul c u

def evolution (t : ℝ) (v : HeatSpace) : HeatSpace :=
  Real.exp ((H.c + E)*t) • heat H.B t v

theorem evolution_zero (v : HeatSpace) : H.evolution E 0 v = v := by
  simp [evolution, heat_zero H.B H.positive]

theorem evolution_add {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (v : HeatSpace) :
    H.evolution E (t+r) v = H.evolution E t (H.evolution E r v) := by
  simp only [evolution, heat_add H.B H.positive ht hr, mul_add, Real.exp_add,
    mul_apply_eq_comp, heat_smul, mul_smul]

theorem evolution_continuous (v : HeatSpace) :
    ContinuousOn (fun t => H.evolution E t v) (Set.Ici 0) := by
  unfold evolution
  apply ContinuousOn.smul (f := fun t : ℝ => Real.exp ((H.c + E)*t)) (g := fun t => heat H.B t v)
  · fun_prop
  · exact heat_continuous H.B H.positive H.injective v

/-- For every strictly positive time the solution is in the domain of H.
Its strong derivative is minus the shifted Hamiltonian. -/
theorem evolution_strong (v : HeatSpace) {t : ℝ} (ht : 0 < t) :
    ∃ (V : HeatSpace) (G : Fin 3 × Fin 3 → Config 3 → ℂ) (l : Config 3 → ℂ),
      HasH2Laplacian (H.evolution E t v) G l ∧
      V =ᵐ[volume] mol.shifted E (H.evolution E t v) l ∧
      HasDerivAt (fun r => H.evolution E r v) (-V) t := by
  obtain ⟨W,hW,hd⟩ := heat_deriv H.B H.positive ht
  let f : HeatSpace := Real.exp ((H.c + E)*t) • W v
  have hf : H.B f = H.evolution E t v := by
    unfold f evolution
    rw [heat_smul, ← hW, mul_apply_eq_comp]
  obtain ⟨G,l,hG,hl⟩ := H.solves f
  rw [hf] at hG hl
  refine ⟨f - (H.c + E) • H.evolution E t v, G, l, hG, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub f ((H.c + E) • H.evolution E t v),
      Lp.coeFn_smul (H.c + E) (H.evolution E t v)] with x hx hy
    rw [hx, Pi.sub_apply, hy, Pi.smul_apply, ← hl x]
    simp only [Molecule.shifted]
    module
  · let ev := (ContinuousLinearMap.apply ℂ HeatSpace v : (HeatSpace →L[ℂ] HeatSpace) →L[ℂ]
        HeatSpace).restrictScalars ℝ
    have h1 : HasDerivAt (fun r => heat H.B r v) (-(W v)) t :=
      ev.hasFDerivAt.comp_hasDerivAt t hd
    have h2 := (((hasDerivAt_id' t).const_mul (H.c + E)).exp).smul h1
    refine h2.congr_deriv ?_
    unfold f evolution
    module

end HeatResolvent

variable {D : ℝ}

/-- The initial representative is fixed pointwise to retain its support. -/
theorem exists_heatPath (g : EquilateralTrimer D) (H : HeatResolvent g.molecule)
    (E R T : ℝ) (f : Config 3 → ℂ) (hf : MemLp f 2 volume)
    (hn : (∫ x, ‖f x‖ ^ 2) = 1)
    (hs : ∀ x, f x ≠ 0 → ∀ i, dist (pos x i) (g.position i) ≤ R) :
    ∃ P : WeightedHeatPath g E R T, ∀ t, H.evolution E t (hf.toLp f) =ᵐ[volume] P.u t := by
  let U := fun t => H.evolution E t (hf.toLp f)
  let w (t : ℝ) : Config 3 → ℂ := if t = 0 then f else ⇑(U t)
  have hU (t) : U t =ᵐ[volume] w t := by
    by_cases ht : t = 0
    · subst t
      simp only [U,w,H.evolution_zero,↓reduceIte]
      exact hf.coeFn_toLp
    · simp only [w,ht,↓reduceIte]
      exact .rfl
  have hpos (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
      ∃ (V : HeatSpace) (G : Fin 3 × Fin 3 → Config 3 → ℂ) (l : Config 3 → ℂ),
        HasH2Laplacian (w t) G l ∧ V =ᵐ[volume] g.molecule.shifted E (w t) l ∧
        HasDerivAt U (-V) t := by
    simp only [w,ht.1.ne',↓reduceIte]
    exact H.evolution_strong E _ ht.1
  choose! V G l h using hpos
  exact ⟨weightedHeatPathOfStrong g R U V w G l hU (fun t ht => (h t ht).1)
    (fun t ht => (h t ht).2.1) ((H.evolution_continuous E _).mono fun _ h => h.1)
    (fun t ht => (h t ht).2.2)
    (by simpa only [w,↓reduceIte] using hn) (by simpa only [w,↓reduceIte] using hs), hU⟩

/-- Three-cycle suppression for the actual nine-dimensional evolution. -/
theorem eventually_physical_heat_entry (M : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (H : HeatResolvent g.molecule) (E T : ℝ),
      (E : EReal) ≤ groundEnergy g.molecule 3 → 0 ≤ T → T ≤ 2*M*D →
      ∀ (f : Config 3 → ℂ) (hf : MemLp f 2 volume), (∫ x, ‖f x‖ ^ 2) = 1 →
      (∀ x, f x ≠ 0 → ∀ i, dist (pos x i) (g.position i) ≤ 2*√D) →
      ∀ (π : Equiv.Perm (Fin 3)), (∀ i, π i ≠ i) → ∀ v : Config 3 → ℂ,
      MemLp v 2 volume → (∫ x, ‖v x‖ ^ 2) = 1 →
      (∀ x, v x ≠ 0 → ∀ i, dist (pos x i) (g.position (π i)) ≤ 2*√D) →
      |∫ x, ⟪v x, H.evolution E T (hf.toLp f) x⟫_ℝ| ≤ Real.exp (-3*D + (12+21*M)*√D) := by
  filter_upwards [eventually_plateau_entry M] with D h g H E T hE hT ht f hf hn hs π hp v hv hvn hvs
  obtain ⟨P,hP⟩ := exists_heatPath g H E (2*√D) T f hf hn hs
  have he : (∫ x, ⟪v x, H.evolution E T (hf.toLp f) x⟫_ℝ) = ∫ x, ⟪v x,P.u T x⟫_ℝ :=
    integral_congr_ae (by filter_upwards [hP T] with x hx; rw [hx])
  rw [he]
  exact h g E T hE hT ht P π hp v hv hvn hvs

end MolecularGround.Fractional.Trimer
