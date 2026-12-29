module

public import MolecularGround.Fractional.TrimerNeutralNormDecay
public import MolecularGround.Fractional.TrimerTwoScaleBarrier
public import MolecularGround.Fractional.TrimerNeutralDensityFloor
public import MolecularGround.Fractional.TrimerNeutralNormKato
public import MolecularGround.Fractional.TrimerGroundWitness
import all MolecularGround.Fractional.TrimerNeutralDensityFloor

/-! Lower form of the one-electron spectator and the physical ionic root inequality. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open MolecularGround.State

variable {D : ℝ} (g : EquilateralTrimer D) (ion : State g.molecule 2)

def ionSitePotential (x : R3) :=
  (groundEnergy g.molecule 1).toReal - ion.energy - ∑ i, 1/‖x-g.position i‖

theorem ionSpectator_lower (X : Config 1) (t : State g.molecule 1) :
    ionSitePotential g ion (pos X 0) * t.normSq ≤
      (t.energy + ∑ σ, ∫ y, g.molecule.tagEnergy X y * ‖t.ψ σ y‖^2) -
        ion.energy * t.normSq := by
  obtain ⟨s,hs⟩ := (binding localCompactness g.molecule 0
    (groundEnergy_strictBinding _ _ (by
      rw [Molecule.totalCharge]; change _ < ∑ _ : Fin 3, (1:ℝ);norm_num))).1
  have he := t.excess_nonneg hs.2.le
  unfold excess at he
  let V := ∑ i, 1/‖pos X 0-g.position i‖
  have hV (y : Config 1) : -V ≤ g.molecule.tagEnergy X y := by
    simp only [Molecule.tagEnergy,Finset.univ_unique,Fin.default_eq_zero,
      Finset.sum_singleton,lt_self_iff_false,ite_false,add_zero,EquilateralTrimer.molecule,
      one_mul,V]
    change -V ≤ 1/‖pos X 0-pos y 0‖ - V
    linarith [show 0 ≤ 1/‖pos X 0-pos y 0‖ by positivity]
  have hbound : -V * t.normSq ≤ ∑ σ, ∫ y, g.molecule.tagEnergy X y * ‖t.ψ σ y‖^2 := by
    rw [normSq,Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← integral_const_mul]
    exact integral_mono ((t.hasH1Gradient σ).integrable_sq.const_mul _)
      (tagForm_integrable X (t.hasH1Gradient σ)) fun y =>
        mul_le_mul_of_nonneg_right (hV y) (sq_nonneg _)
  rw [ionSitePotential,← hs.2,EReal.toReal_coe]
  unfold V at hbound
  linarith only [he,hbound]

theorem ionDensityLaplacian_lower :
    ∀ᵐ y : R3, 4 * ionSitePotential g ion y * densityOf ion.spinor y +
      2 * neutralTaggedKinetic ion y ≤ neutralDensityLaplacian ion y := by
  have hZ (j : Fin 2) : ∀ᵐ y : R3,
      ionSitePotential g ion y * (∫ z, ‖ion.spinor (putAt j y z)‖ ^ 2) ≤
        ∫ z, stayingFormDensity ion j (putAt j y z) := by
    let e := oneLeaves j
    have hX : ∀ᵐ X : Config 1,
        ionSitePotential g ion (pos X 0) * (∫ z, ‖ion.spinor (e.join X z)‖ ^ 2) ≤
          ∫ z, stayingFormDensity ion j (e.join X z) := by
      filter_upwards [ion.exists_slice (oneLeaves j)] with X hS
      apply taggedForm_sum_spin ion j X hS
      intro τ
      obtain ⟨t,ht,hg⟩ := hS τ
      have hh := ionSpectator_lower g ion X t
      rw [energy_eq,normSq] at hh
      have hu : t.ψ = _ := funext fun σ => funext (ht σ)
      have hG : t.grad = _ := funext fun σ => funext fun p => funext (hg σ p)
      rw [hu,hG] at hh
      exact hh
    have hY := measurePreserving_oneAt.quasiMeasurePreserving.ae hX
    filter_upwards [hY] with y hy
    have hp : pos (oneAt y) 0 = y := by ext i; rfl
    simpa only [Function.comp_apply,hp,e,putAt] using hy
  filter_upwards [ae_all_iff.mpr hZ,neutralDensityLaplacian_tagSplit ion] with y hy hs
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hy j
  rw [← Finset.mul_sum] at hSum
  change ionSitePotential g ion y * densityOf ion.spinor y ≤ onePoint (stayingFormDensity ion) y at hSum
  rw [hs]
  linarith only [hSum]

theorem ionSitePotential_continuous :
    ContinuousOn (ionSitePotential g ion) {x | 0 < siteDistance g x} := by
  unfold ionSitePotential
  apply continuousOn_const.sub
  apply continuousOn_finsetSum
  intro i _
  exact continuousOn_const.div (continuous_id.sub continuous_const).norm.continuousOn
    fun x hx => ((show 0 < siteDistance g x from hx).trans_le (siteDistance_le g x i)).ne'

theorem ionNormWeakLower (hi : ion.IsGround) :
    ∃ ρ : R3 → ℝ, (ρ =ᵐ[volume] densityOf ion.spinor) ∧ Continuous ρ ∧
      (∀ y, 0 ≤ ρ y) ∧ ContDiffOn ℝ ∞ ρ (range g.molecule.position)ᶜ ∧
      (∃ G, HasH1Gradient (fun y => Real.sqrt (ρ y)) G) ∧
      (∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → Real.sqrt (ρ x) < ε) ∧
      ∀ η : R3 → ℝ, IsTest η → tsupport η ⊆ {y | 0 < siteDistance g y} →
        (∀ y, 0 ≤ η y) →
        (∫ y, 2 * ionSitePotential g ion y * Real.sqrt (ρ y) * η y) ≤
          ∫ y, Δ η y * Real.sqrt (ρ y) := by
  let Ω := {y | 0 < siteDistance g y}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (siteDistance_continuous g)
  have hOff : Ω ⊆ (range g.molecule.position)ᶜ := by
    rintro y hy ⟨i,rfl⟩
    have h := (show 0 < siteDistance g _ from hy).trans_le (siteDistance_le g _ i)
    change 0 < ‖g.position i - g.position i‖ at h
    simp at h
  obtain ⟨ρ,hρ,hc,hNonneg,hf,hl,hGrad⟩ := neutralSmoothDensityData hi
  obtain ⟨ρ',_,hρ',hLip,_,⟨G,hG⟩,_⟩ :=
    (neutralSpinor_groundH2 hi).exists_lipschitz_density
  have he : ρ = ρ' := Measure.eq_of_ae_eq (hρ.trans hρ'.symm) hc hLip.continuous
  subst ρ'
  refine ⟨ρ,hρ,hc,hNonneg,hf,⟨G,hG⟩,?_,?_⟩
  · have hInt : Integrable ρ := by
      exact (hG.memLp.integrable_norm_pow two_ne_zero).congr
        (ae_of_all _ fun y => by
          change ‖Real.sqrt (ρ y)‖ ^ 2 = ρ y
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hNonneg y)])
    intro ε hε
    obtain ⟨S, hS⟩ := uniformContinuous_integrable_decay hLip.uniformContinuous hInt (ε ^ 2)
      (by positivity)
    exact ⟨S,fun x hx => (Real.sqrt_lt' (by positivity)).2 (hS x hx)⟩
  have hs := hf.mono hOff
  have hEq : ∀ᵐ y, y ∈ Ω → 0 ≤ neutralTaggedKinetic ion y ∧
      4 * ionSitePotential g ion y * ρ y + 2 * neutralTaggedKinetic ion y ≤ Δ ρ y ∧
      (∑ i, partialDeriv i ρ y ^ 2) ≤ 4 * ρ y * neutralTaggedKinetic ion y := by
    filter_upwards [hρ,hGrad,hl.ae_eq_sum_partialDeriv hΩ hs,ionDensityLaplacian_lower g ion]
      with y hyρ hyG hyl hyF
    intro hy
    refine ⟨?_,?_,hyG (hOff hy)⟩
    · unfold neutralTaggedKinetic onePoint
      exact Finset.sum_nonneg fun j _ =>
        integral_nonneg fun z => Finset.sum_nonneg fun i _ => sq_nonneg _
    · rw [real_laplacian_sum_on hΩ hs hy,← hyl hy,hyρ]
      exact hyF
  exact fun η hη hηs hη₀ => density_sqrt_weak_lower hΩ hs (fun y _ => hNonneg y)
    (ionSitePotential_continuous g ion) hEq hη hηs hη₀

end MolecularGround.Fractional.ReciprocalCrossing
