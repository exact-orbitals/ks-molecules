module

public import MolecularGround.Fractional.TrimerPhysicalExchange
public import MolecularGround.Fractional.TrimerLowSectorUpper
public import MolecularGround.Fractional.ContactSectorDensity

/-! Fixed ground members and the whole interval of physical mixtures. -/

open MeasureTheory Filter

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D t : ℝ} {g : EquilateralTrimer D}

structure PhysicalPair (g : EquilateralTrimer D) where
  neutral : State g.molecule 3
  ion : State g.molecule 2
  hn : g.IsNeutralMember neutral
  hi : g.IsIonSinglet ion
  real_ion : ∀ σ x, (ion.ψ σ x).im = 0

theorem eventually_physicalPair :
    ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D, Nonempty (PhysicalPair g) := by
  filter_upwards [eventually_neutral_member] with D h g
  obtain ⟨s,hs⟩ := h g
  obtain ⟨u,hu,hr⟩ := g.exists_real_ionSinglet
  exact ⟨s,u,hs,hu,hr⟩

namespace PhysicalPair

variable (P : PhysicalPair g)

def density (t : ℝ) (x : R3) : ℝ :=
  (1-t) * contactSectorVectorDensity P.neutral x + t * contactSectorVectorDensity P.ion x

lemma hasDensity {mol : Molecule} {n : ℕ} (s : State mol (n+1)) :
    StateHasDensity s (contactSectorVectorDensity s) :=
  ⟨contactSectorVectorDensity_integrable s,
    fun _ h => (setIntegral_contactSectorVectorDensity s h).symm⟩

lemma integrable (t : ℝ) : Integrable (P.density t) :=
  ((hasDensity P.neutral).1.const_mul (1-t)).add ((hasDensity P.ion).1.const_mul t)

lemma nonneg (ht : 0 ≤ t) (ht' : t ≤ 1) (x : R3) : 0 ≤ P.density t x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (contactSectorVectorDensity_nonneg _ _))
    (mul_nonneg ht (contactSectorVectorDensity_nonneg _ _))

lemma region (t : ℝ) {A : Set R3} (hA : MeasurableSet A) :
    ∫ x in A, P.density t x = (1-t) * P.neutral.electronsIn A + t * P.ion.electronsIn A := by
  unfold density
  rw [integral_add ((hasDensity P.neutral).1.integrableOn.const_mul _)
    ((hasDensity P.ion).1.integrableOn.const_mul _),integral_const_mul,integral_const_mul,
    setIntegral_contactSectorVectorDensity _ hA,setIntegral_contactSectorVectorDensity _ hA]

lemma mass (t : ℝ) : ∫ x, P.density t x = 3-t := by
  unfold density
  rw [integral_add ((hasDensity P.neutral).1.const_mul _)
    ((hasDensity P.ion).1.const_mul _),integral_const_mul,integral_const_mul,
    integral_contactSectorVectorDensity _ P.hn.1.1,integral_contactSectorVectorDensity _ P.hi.1.1]
  norm_num
  ring

theorem eventually_mixture :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : PhysicalPair g),
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ Γ : FockEnsemble,
        Γ.IsTrimerMixture P.neutral P.ion t ∧ Γ.IsGround g.molecule (3-t) ∧
        Γ.HasDensity (P.density t) ∧
        (∀ n : ℕ, Γ.blockWeight n = if n = 2 then ENNReal.ofReal t else
          if n = 3 then ENNReal.ofReal (1-t) else 0) ∧
        ∀ Δ : FockEnsemble, Δ.IsGround g.molecule (3-t) → ∀ n, Δ.blockWeight n = Γ.blockWeight n := by
  obtain ⟨_,_,D₀,_,hb⟩ := energyBounds_for_ground
  filter_upwards [eventually_ge_atTop D₀] with D hD g P t ht ht'
  exact (hb D hD g _ _ P.hn.1 P.hi.1).mixture P.hn P.hi
    (hasDensity _) (hasDensity _) ht ht'

end PhysicalPair

theorem uniform_of_physical_exclusion
    (h : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ ∀ᶠ D : ℝ in atTop,
      ∀ g : EquilateralTrimer D, ∃ P : PhysicalPair g,
        ∀ t : ℝ, 0 < t → t < t₀ → ∀ v : R3 → ℝ,
          Represents (3-t) v (P.density t) → ¬ InInfinitesimalClass v) :
    UniformTrimerObstruction := by
  obtain ⟨t₀,ht,ht',hh⟩ := h
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.1 hh
  refine uniform_trimer_of_selected_ground_members ⟨D₀,t₀,ht,ht',fun D hD g => ?_⟩
  obtain ⟨P,hP⟩ := hD₀ D hD.le g
  exact ⟨_,_,_,_,P.hn,P.hi,PhysicalPair.hasDensity _,PhysicalPair.hasDensity _,hP⟩

end MolecularGround.Fractional.Trimer
