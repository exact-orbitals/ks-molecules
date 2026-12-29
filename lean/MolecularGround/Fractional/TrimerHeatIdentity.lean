module

public import MolecularGround.Fractional.TrimerLipschitzProduct
public import MolecularGround.Fractional.TrimerPlateauFlow
public import MolecularGround.Analysis.ExteriorEstimate

/-! The exponential plateau multiplier in the strong Coulomb heat equation. -/

open MeasureTheory Filter Topology
open scoped Gradient InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D : ℝ} (g : EquilateralTrimer D) (R : ℝ)

def heatWeight (x : Config 3) := Real.exp (plateauWeight g R x)

def heatGrad (u : Config 3 → ℂ) (du : Fin 3 × Fin 3 → Config 3 → ℂ) :=
  mulGradient (heatWeight g R) u du

variable {u l : Config 3 → ℂ} {du : Fin 3 × Fin 3 → Config 3 → ℂ}

theorem weightedWave_H1 (hu : HasH1Gradient u du) :
    HasH1Gradient (weightedWave g R u) (heatGrad g R u du) := by
  obtain ⟨_,h⟩ := exp_plateau_lip g R
  exact mul_lip h (exp_plateau_bound g R) hu

private lemma grad_algebra (a d : ℝ) (v u : ℂ) :
    ‖a • v + d • u‖ ^ 2 =
      ⟪v, a • (a • v + d • u) + d • (a • u)⟫_ℝ + d ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

private lemma grad_weight_aux (x : Config 3)
    (hx : DifferentiableAt ℝ (plateauWeight g R) x) :
    ∑ i, ‖heatGrad g R u du i x‖ ^ 2 =
      (∑ i, ⟪du i x, heatGrad g R (weightedWave g R u) (heatGrad g R u du) i x⟫_ℝ) +
      ‖∇ (plateauWeight g R) x‖ ^ 2 * ‖weightedWave g R u x‖ ^ 2 := by
  rw [← sum_partialDeriv_sq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (i) : partialDeriv i (heatWeight g R) x =
      heatWeight g R x * partialDeriv i (plateauWeight g R) x := by
    unfold heatWeight
    rw [partialDeriv, hx.hasFDerivAt.exp.fderiv, smul_apply]
    rfl
  change ‖heatWeight g R x • du i x + partialDeriv i (heatWeight g R) x • u x‖^2 =
    ⟪du i x, heatWeight g R x • (heatWeight g R x • du i x +
      partialDeriv i (heatWeight g R) x • u x) +
      partialDeriv i (heatWeight g R) x • (heatWeight g R x • u x)⟫_ℝ +
      partialDeriv i (plateauWeight g R) x ^ 2 * ‖heatWeight g R x • u x‖ ^ 2
  rw [grad_algebra, h]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem shifted_weighted_energy (hu : HasH2Laplacian u du l) (E : ℝ) :
    (∫ x, ⟪g.molecule.shifted E u l x, weightedWave g R (weightedWave g R u) x⟫_ℝ) =
      energyForm g.molecule (weightedWave g R u) (heatGrad g R u du) -
      (∫ x, plateauCost g R x * ‖weightedWave g R u x‖ ^ 2) -
        E * ∫ x, ‖weightedWave g R u x‖ ^ 2 := by
  let w := weightedWave g R u
  let dw := heatGrad g R u du
  let z := weightedWave g R w
  let dz := heatGrad g R w dw
  have hw : HasH1Gradient w dw := weightedWave_H1 g R hu.hasH1Gradient
  have hz : HasH1Gradient z dz := weightedWave_H1 g R hw
  let H := g.molecule.shifted E u l
  have hi : Integrable (fun x => ⟪H x, z x⟫_ℝ) :=
    integrable_inner_of_memLp hu.memLp_shifted hz.memLp
  have hk (i) : Integrable (fun x => ⟪du i x, dz i x⟫_ℝ) :=
    integrable_inner_of_memLp (hu.hasH1Gradient.memLp_gradient i) (hz.memLp_gradient i)
  have hl := integrable_inner_of_memLp hu.memLp_laplacian hz.memLp
  have he : Integrable (fun x => 1/2 * ∑ i, ‖dw i x‖ ^ 2 +
      g.molecule.coulombEnergy x * ‖w x‖ ^ 2) :=
    hw.integrable_kinetic.add (hw.integrable_coulomb _)
  have h₁ : (∫ x, plateauCost g R x * ‖w x‖ ^ 2) =
      energyForm g.molecule w dw - E * (∫ x, ‖w x‖ ^ 2) - (∫ x, ⟪H x, z x⟫_ℝ) -
      1/2 * ((∑ i, ∫ x, ⟪du i x, dz i x⟫_ℝ) + ∫ x, ⟪l x, z x⟫_ℝ) := by
    have hsum := integrable_finsetSum Finset.univ (fun i _ => hk i)
    rw [energyForm, ← integral_finsetSum _ (fun i _ => hk i), ← integral_add hsum hl,
      ← integral_const_mul, ← integral_const_mul, ← integral_sub he (hw.integrable_sq.const_mul E)]
    rw [← integral_sub, ← integral_sub]
    · refine integral_congr_ae ?_
      filter_upwards [(plateauWeight_lip g R).ae_differentiableAt (μ := volume)] with x hx
      have hp : ⟪H x, z x⟫_ℝ = -(1/2:ℝ) * ⟪l x,z x⟫_ℝ +
          (g.molecule.coulombEnergy x - E) * ‖w x‖ ^ 2 := by
        simp only [H, Molecule.shifted, inner_add_left, real_inner_smul_left]
        congr 2
        simp only [z, w, weightedWave, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      have hgrad : ∑ i, ‖dw i x‖ ^ 2 = (∑ i, ⟪du i x, dz i x⟫_ℝ) +
          ‖∇ (plateauWeight g R) x‖ ^ 2 * ‖w x‖ ^ 2 := grad_weight_aux g R x hx
      rw [hp, hgrad, plateauCost]
      ring
    · exact (he.sub (hw.integrable_sq.const_mul E)).sub hi
    · exact (hsum.add hl).const_mul (1/2:ℝ)
    · exact he.sub (hw.integrable_sq.const_mul E)
    · exact hi
  rw [hu.integral_inner_gradient hz, neg_add_cancel, mul_zero, sub_zero] at h₁
  change (∫ x, ⟪H x, z x⟫_ℝ) = energyForm g.molecule w dw -
      (∫ x, plateauCost g R x * ‖w x‖ ^ 2) - E * ∫ x, ‖w x‖ ^ 2
  linarith


abbrev HeatSpace := Lp ℂ 2 (volume : Measure (Config 3))

lemma heatWeight_mem : MemLp (heatWeight g R) ∞ volume := by
  obtain ⟨_, h⟩ := exp_plateau_lip g R
  exact memLp_top_of_bound h.continuous.aestronglyMeasurable _
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, heatWeight] using exp_plateau_bound g R x)

def heatMultiplier : HeatSpace →L[ℝ] HeatSpace :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).holderL volume ∞ 2 2
    ((heatWeight_mem g R).toLp _)

lemma heatMultiplier_ae {U : HeatSpace} (h : U =ᵐ[volume] u) :
    heatMultiplier g R U =ᵐ[volume] weightedWave g R u := by
  have he := ContinuousLinearMap.coeFn_holder
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) ((heatWeight_mem g R).toLp _) U (r := 2)
  refine he.trans ?_
  filter_upwards [h, (heatWeight_mem g R).coeFn_toLp] with x hx hx'
  rw [hx, hx']
  rfl

private theorem weighted_mass {U : HeatSpace} (h : U =ᵐ[volume] u) :
    ‖heatMultiplier g R U‖ ^ 2 = ∫ x, ‖weightedWave g R u x‖ ^ 2 := by
  have he := heatMultiplier_ae g R h
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae he he]
  simp only [real_inner_self_eq_norm_sq]

private theorem weighted_pairing {U V : HeatSpace} (h : U =ᵐ[volume] u)
    (hu : HasH2Laplacian u du l) {E : ℝ} (hV : V =ᵐ[volume] g.molecule.shifted E u l) :
    ⟪heatMultiplier g R U, heatMultiplier g R (-V)⟫_ℝ =
      (∫ x, plateauCost g R x * ‖weightedWave g R u x‖ ^ 2) -
      energyForm g.molecule (weightedWave g R u) (heatGrad g R u du) +
      E * ∫ x, ‖weightedWave g R u x‖ ^ 2 := by
  rw [map_neg, inner_neg_right, real_inner_comm,
    inner_eq_integral_of_ae (heatMultiplier_ae g R hV) (heatMultiplier_ae g R h)]
  have h₁ := shifted_weighted_energy g R hu E
  have he (x : Config 3) : ⟪weightedWave g R (g.molecule.shifted E u l) x,
      weightedWave g R u x⟫_ℝ =
      ⟪g.molecule.shifted E u l x, weightedWave g R (weightedWave g R u) x⟫_ℝ := by
    rw [weightedWave, real_inner_smul_left]
    exact (real_inner_smul_right _ _ _).symm
  simp_rw [he]
  linarith

/-- A strong trajectory for the actual shifted three-electron Hamiltonian
gives the weighted path at every radius. The evolution data are unweighted. -/
def weightedHeatPathOfStrong {E T : ℝ} (U V : ℝ → HeatSpace) (w : ℝ → Config 3 → ℂ)
    (dw : ℝ → Fin 3 × Fin 3 → Config 3 → ℂ) (lw : ℝ → Config 3 → ℂ)
    (hU : ∀ t, U t =ᵐ[volume] w t)
    (h₂ : ∀ t ∈ Set.Ioo 0 T, HasH2Laplacian (w t) (dw t) (lw t))
    (hV : ∀ t ∈ Set.Ioo 0 T, V t =ᵐ[volume] g.molecule.shifted E (w t) (lw t))
    (hc : ContinuousOn U (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt U (-(V t)) t)
    (hn : (∫ x, ‖w 0 x‖ ^ 2) = 1)
    (hs : ∀ x, w 0 x ≠ 0 → ∀ i, dist (pos x i) (g.position i) ≤ R) :
    WeightedHeatPath g E R T where
  u := w
  du t := heatGrad g R (w t) (dw t)
  mem t ht := weightedWave_H1 g R (h₂ t ht).hasH1Gradient
  terminal := (Lp.memLp _).ae_eq (heatMultiplier_ae g R (hU T))
  initial := hn
  source := hs
  continuous := by
    simp_rw [← weighted_mass g R (hU _)]
    exact ((heatMultiplier g R).continuous.comp_continuousOn hc).norm.pow 2
  derivative t ht := by
    have he := ((heatMultiplier g R).hasFDerivAt.comp_hasDerivAt t (hd t ht)).norm_sq
    simp only [Function.comp_apply] at he
    rw [weighted_pairing g R (hU t) (h₂ t ht) (hV t ht)] at he
    simpa only [weighted_mass g R (hU _)] using he

/-- Provider elliptic regularity reduces the same construction to the
distributional equation on real compact tests and an H¹ bound. -/
def weightedHeatPathOfWeak {E T : ℝ} (U V : ℝ → HeatSpace) (w : ℝ → Config 3 → ℂ)
    (dw : ℝ → Fin 3 × Fin 3 → Config 3 → ℂ)
    (hU : ∀ t, U t =ᵐ[volume] w t)
    (h₁ : ∀ t ∈ Set.Ioo 0 T, HasH1Gradient (w t) (dw t))
    (hV : ∀ t ∈ Set.Ioo 0 T, ∀ η : Config 3 → ℝ, IsTest η →
      (∫ x, (g.molecule.hamiltonian η x - E * η x) • w t x) = ∫ x, η x • V t x)
    (hc : ContinuousOn U (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt U (-(V t)) t)
    (hn : (∫ x, ‖w 0 x‖ ^ 2) = 1)
    (hs : ∀ x, w 0 x ≠ 0 → ∀ i, dist (pos x i) (g.position i) ≤ R) :
    WeightedHeatPath g E R T :=
  weightedHeatPathOfStrong g R U V w dw
    (fun t x => (2:ℝ) • ((g.molecule.coulombEnergy x - E) • w t x - V t x)) hU
    (fun t ht => (h₁ t ht).hasH2Laplacian_of_shifted (Lp.memLp _) (hV t ht))
    (fun _ _ => ae_of_all _ fun x => (shifted_of_equation _ x).symm) hc hd hn hs

/-- The off-diagonal estimate with only the unweighted evolution in the inputs. -/
theorem eventually_weakHeatEntry (M : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (E T : ℝ),
      (E : EReal) ≤ groundEnergy g.molecule 3 → 0 ≤ T → T ≤ 2*M*D →
      ∀ (U V : ℝ → HeatSpace) (w : ℝ → Config 3 → ℂ)
        (dw : ℝ → Fin 3 × Fin 3 → Config 3 → ℂ),
      (∀ t, U t =ᵐ[volume] w t) →
      (∀ t ∈ Set.Ioo 0 T, HasH1Gradient (w t) (dw t)) →
      (∀ t ∈ Set.Ioo 0 T, ∀ η : Config 3 → ℝ, IsTest η →
        (∫ x, (g.molecule.hamiltonian η x - E * η x) • w t x) = ∫ x, η x • V t x) →
      ContinuousOn U (Set.Icc 0 T) → (∀ t ∈ Set.Ioo 0 T, HasDerivAt U (-(V t)) t) →
      (∫ x, ‖w 0 x‖ ^ 2) = 1 →
      (∀ x, w 0 x ≠ 0 → ∀ i, dist (pos x i) (g.position i) ≤ 2*√D) →
      ∀ (π : Equiv.Perm (Fin 3)), (∀ i, π i ≠ i) → ∀ v : Config 3 → ℂ,
      MemLp v 2 volume → (∫ x, ‖v x‖ ^ 2) = 1 →
      (∀ x, v x ≠ 0 → ∀ i, dist (pos x i) (g.position (π i)) ≤ 2*√D) →
      |∫ x, ⟪v x, w T x⟫_ℝ| ≤ Real.exp (-3*D + (12+21*M)*√D) := by
  filter_upwards [eventually_plateau_entry M] with D h g E T hE hT ht U V w dw
    hU h₁ hV hc hd hn hs
  exact h g E T hE hT ht (weightedHeatPathOfWeak g _ U V w dw hU h₁ hV hc hd hn hs)

end MolecularGround.Fractional.Trimer
