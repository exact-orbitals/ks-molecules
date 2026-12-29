module

public import MolecularGround.Fractional.TrimerLocalIonicForm
public import MolecularGround.Fractional.TrimerNeutralExteriorWeak
public import MolecularGround.Fractional.TrimerTwoScaleBarrier

/-! Weak neutral norm comparison in the nearest-site matching region. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

def neutralLocalPotential {D : ℝ} (g : EquilateralTrimer D)
    (s : State g.molecule 3) (ion : State g.molecule 2) (C : ℝ) (y : R3) : ℝ :=
  ion.energy - s.energy - 1 / siteDistance g y - 2 * C / siteDistance g y ^ 2

theorem eventually_neutralDensityLaplacian_local_lower :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D)
        (s : State g.molecule 3) (ion : State g.molecule 2), ion.IsGround →
      ∀ᵐ y : R3, 0 < siteDistance g y → siteDistance g y ≤ D^4 →
        4 / siteDistance g y ≤ δ →
        4 * neutralLocalPotential g s ion C y * densityOf s.spinor y +
          2 * neutralTaggedKinetic s y ≤ neutralDensityLaplacian s y := by
  obtain ⟨C,δ,hC,hδ,hFloor⟩ := eventually_actualTaggedLocalIonicForm
  refine ⟨C,δ,hC,hδ,?_⟩
  filter_upwards [hFloor] with D hFloor g s ion hi
  let W := neutralLocalPotential g s ion C
  have hZ (j : Fin 3) : ∀ᵐ y : R3, 0 < siteDistance g y → siteDistance g y ≤ D^4 →
      4 / siteDistance g y ≤ δ →
      W y * (∫ z, ‖s.spinor (putAt j y z)‖ ^ 2) ≤
        ∫ z, stayingFormDensity s j (putAt j y z) := by
    have hX : ∀ᵐ X : Config 1, 0 < siteDistance g (pos X 0) →
        siteDistance g (pos X 0) ≤ D^4 → 4 / siteDistance g (pos X 0) ≤ δ →
        W (pos X 0) * (∫ z, ‖s.spinor ((oneLeaves j).join X z)‖ ^ 2) ≤
          ∫ z, stayingFormDensity s j ((oneLeaves j).join X z) := by
      filter_upwards [s.exists_slice (oneLeaves j), hFloor g (oneLeaves j) s ion hi]
        with X hS hF
      intro hd hdD hGap
      exact taggedForm_sum_spin s j X hS (W (pos X 0))
        (hF _ hd hdD (siteDistance_le g _) hGap)
    have hY := measurePreserving_oneAt.quasiMeasurePreserving.ae hX
    filter_upwards [hY] with y hy
    have hp : pos (oneAt y) 0 = y := by ext i; rfl
    simpa only [Function.comp_apply, hp, putAt] using hy
  have hAll := ae_all_iff.2 hZ
  filter_upwards [hAll, neutralDensityLaplacian_tagSplit s] with y hy hs
  intro hd hdD hGap
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hy j hd hdD hGap
  rw [← Finset.mul_sum] at hSum
  change W y * densityOf s.spinor y ≤ onePoint (stayingFormDensity s) y at hSum
  change 4 * W y * densityOf s.spinor y + 2 * neutralTaggedKinetic s y ≤ _
  rw [hs]
  linarith only [hSum]

theorem eventually_neutralNormWeakLocalLower :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D),
      ∀ (s : State g.molecule 3) (ion : State g.molecule 2), s.IsGround → ion.IsGround →
      ∃ ρ : R3 → ℝ, (ρ =ᵐ[volume] densityOf s.spinor) ∧ Continuous ρ ∧
        (∀ y, 0 ≤ ρ y) ∧ (∃ G, HasH1Gradient (fun y => Real.sqrt (ρ y)) G) ∧
        ∀ η : R3 → ℝ, IsTest η → tsupport η ⊆ {y | 4 / δ < siteDistance g y ∧ siteDistance g y < D^4} →
          (∀ y, 0 ≤ η y) →
          (∫ y, 2 * neutralLocalPotential g s ion C y * Real.sqrt (ρ y) * η y) ≤
            ∫ y, Δ η y * Real.sqrt (ρ y) := by
  obtain ⟨C, δ, hC, hδ, hFloor⟩ := eventually_neutralDensityLaplacian_local_lower
  refine ⟨C, δ, hC, hδ, ?_⟩
  filter_upwards [hFloor] with D hFloor g s ion hS hI
  let Ω : Set R3 := {y | 4 / δ < siteDistance g y ∧ siteDistance g y < D^4}
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const (siteDistance_continuous g)).inter
    (isOpen_lt (siteDistance_continuous g) continuous_const)
  have hp (y : R3) (hy : y ∈ Ω) : 0 < siteDistance g y := (by positivity : 0 < 4 / δ).trans hy.1
  have hOff : Ω ⊆ (range g.molecule.position)ᶜ := by
    intro y hy ⟨i,hi⟩
    have h := siteDistance_le g y (show Fin 3 from i)
    change g.position i = y at hi
    rw [hi, sub_self, norm_zero] at h
    exact (not_le_of_gt (hp y hy)) h
  obtain ⟨ρ, hρ, hc, hNonneg, hf, hl, hGrad⟩ := neutralSmoothDensityData hS
  obtain ⟨ρ', K, hρ', hLip, _, ⟨G, hG⟩, _⟩ :=
    (neutralSpinor_groundH2 hS).exists_lipschitz_density
  have hh : HasH1Gradient (fun y => Real.sqrt (ρ y)) G :=
    hG.congr_ae ((hρ.trans hρ'.symm).mono fun _ hy => congrArg Real.sqrt hy)
  refine ⟨ρ, hρ, hc, hNonneg, ⟨G, hh⟩, ?_⟩
  have hs : ContDiffOn ℝ ∞ ρ Ω := hf.mono hOff
  have hn : ContinuousOn (siteDistance g) Ω := (siteDistance_continuous g).continuousOn
  have hv : ContinuousOn (neutralLocalPotential g s ion C) Ω :=
    (continuousOn_const.sub (continuousOn_const.div hn fun y hy => (hp y hy).ne')).sub
      (continuousOn_const.div (hn.pow 2) fun y hy => pow_ne_zero _ (hp y hy).ne')
  have hEq : ∀ᵐ y, y ∈ Ω → 0 ≤ neutralTaggedKinetic s y ∧
      4 * neutralLocalPotential g s ion C y * ρ y + 2 * neutralTaggedKinetic s y ≤ Δ ρ y ∧
      (∑ i, partialDeriv i ρ y ^ 2) ≤ 4 * ρ y * neutralTaggedKinetic s y := by
    filter_upwards [hρ, hGrad, hl.ae_eq_sum_partialDeriv hΩ hs, hFloor g s ion hI]
      with y hyρ hyG hyl hyF
    intro hy
    have hδy : 4 / siteDistance g y ≤ δ := by
      apply (div_le_iff₀ (hp y hy)).2
      simpa only [mul_comm] using (div_le_iff₀ hδ).1 hy.1.le
    refine ⟨?_, ?_, hyG (hOff hy)⟩
    · unfold neutralTaggedKinetic onePoint
      exact Finset.sum_nonneg fun j _ =>
        integral_nonneg fun z => Finset.sum_nonneg fun i _ => sq_nonneg _
    · rw [real_laplacian_sum_on hΩ hs hy, ← hyl hy, hyρ]
      exact hyF (hp y hy) hy.2.le hδy
  exact fun η hη hηs hη₀ =>
    density_sqrt_weak_lower hΩ hs (fun y _ => hNonneg y) hv hEq hη hηs hη₀

end MolecularGround.Fractional.ReciprocalCrossing
