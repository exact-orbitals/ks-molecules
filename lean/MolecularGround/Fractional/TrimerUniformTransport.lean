module

public import MolecularGround.Fractional.TrimerPhysicalTransport
public import MolecularGround.Fractional.ScreenedFreeFormDuality

/-! Rigid transport of the fixed selected pair before the common mixing interval is used. -/

open Filter MeasureTheory

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

theorem uniformTrimerObstruction_of_centered
    (centered : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ ∀ᶠ D : ℝ in atTop,
      ∀ G : EquilateralTrimer D, G.position = EquilateralTrimer.centeredVertices D →
        ∃ P : PhysicalPair G, ∀ t : ℝ, 0 < t → t < t₀ →
          ∀ w : R3 → ℝ, Represents (3-t) w (P.density t) → ¬ InInfinitesimalClass w)
    (pullback : ∀ {N : ℝ} {ρ r v : R3 → ℝ} (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3),
      (fun x => ρ (p + L x)) =ᵐ[volume] r → Represents N v ρ → InInfinitesimalClass v →
        ∃ w, Represents N w r ∧ InInfinitesimalClass w) :
    UniformTrimerObstruction := by
  obtain ⟨t₀,ht₀,ht₁,h⟩ := centered
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.1
    ((h.and PhysicalPair.eventually_mixture).and (eventually_gt_atTop (0:ℝ)))
  refine ⟨D₀,t₀,ht₀,ht₁,fun D hD g => ?_⟩
  obtain ⟨⟨h,hm⟩,hd⟩ := hD₀ D hD.le
  obtain ⟨L,p,G,hG,_,hmove⟩ := exists_centered_transport g hd
  obtain ⟨P,hP⟩ := h G hG
  obtain ⟨Q,hQ⟩ := hmove P
  refine ⟨Q.neutral,Q.ion,contactSectorVectorDensity Q.neutral,contactSectorVectorDensity Q.ion,
    Q.hn,Q.hi,PhysicalPair.hasDensity _,PhysicalPair.hasDensity _,fun t ht ht' => ?_⟩
  obtain ⟨Γ,hmix,hground,hρ,hweights,_⟩ := hm g Q t ht.le (ht'.trans ht₁).le
  refine ⟨Γ,hmix,hground,hρ,hweights,fun v hrep => ?_⟩
  have hno : ¬ InInfinitesimalClass v := by
    intro hv
    obtain ⟨w,hw,hclass⟩ := pullback L p (hQ t) hrep hv
    exact hP t ht ht' w hw hclass
  exact ⟨hno,fun hk => hno hk.inInfinitesimalClass,fun hl => hno hl.inInfinitesimalClass⟩

end MolecularGround.Fractional.Trimer
