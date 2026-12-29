module

public import MolecularGround.Fractional.TrimerLowDeficit
public import MolecularGround.Fractional.TrimerIonEigenBasis
public import MolecularGround.Fractional.TrimerIonModeRemoval
import all MolecularGround.Fractional.TrimerIonClusterMoments

/-! Matching-region coercivity for the physical tagged Coulomb form. -/

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer IonProductGap

/-- Only the uniformly bounded defect, rather than the full Coulomb multiplier,
needs to be passed through the spectral decomposition. -/
theorem localIonicForm_of_lowHigh {D d E δ C : ℝ} (g : EquilateralTrimer D)
    (X : Config 1) (hd : 0 < d) (hx : ∀ i, d ≤ ‖pos X 0 - g.position i‖)
    (hC : 0 ≤ C) (hGap : 4 / d ≤ δ)
    {u lo hi : Config 2 → ℂ} {du : Fin 2 × Fin 3 → Config 2 → ℂ}
    (hu : HasH1Gradient u du) (hlo : MemLp lo 2 volume)
    (hSp : ∀ᵐ y, u y = lo y + hi y)
    (hloMass : (∫ y, ‖lo y‖ ^ 2) ≤ ∫ y, ‖u y‖ ^ 2)
    (hLoDefect : (∫ y, movingDeficit g d (pos X 0) y * ‖lo y‖ ^ 2) ≤
      (C / d ^ 2) * ∫ y, ‖lo y‖ ^ 2)
    (hSpectral : E * (∫ y, ‖u y‖ ^ 2) + δ * (∫ y, ‖hi y‖ ^ 2) ≤
      energyForm g.molecule u du) :
    (E - 1/d - 2*C/d^2) * (∫ y, ‖u y‖ ^ 2) ≤ energyForm g.molecule u du +
      ∫ y, g.molecule.tagEnergy X y * ‖u y‖ ^ 2 := by
  let x := pos X 0
  let a : Fin 2 ↪ Fin 3 := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  let A := movingDeficit g d x
  have hA : AEStronglyMeasurable A volume := (movingDeficit_measurable g d x).aestronglyMeasurable
  have hA0 : ∀ᵐ y, 0 ≤ A y := ae_of_all _ fun y => (movingDeficit_bounds g hd hx a y).1
  have hAM : ∀ᵐ y, A y ≤ 2/d := ae_of_all _ fun y => (movingDeficit_bounds g hd hx a y).2.1
  have hAU := integrable_weighted_sq hu.memLp hA hA0 hAM
  have htr := weighted_sq_transfer hu.memLp hlo hA hA0 hAM
  have hsplit : (∫ y, ‖u y - lo y‖ ^ 2) = ∫ y, ‖hi y‖ ^ 2 :=
    integral_congr_ae (hSp.mono fun y hy => by dsimp; rw [hy, add_comm (lo y), add_sub_cancel_right])
  rw [hsplit] at htr
  let R (j : Fin 2) : Config 2 → ℂ := fun y => ‖pos y j - x‖⁻¹ • u y
  let c : ℝ := -(∑ i : Fin 3, 1 / ‖x - g.position i‖)
  have hR (j : Fin 2) : MemLp (R j) 2 volume :=
    by simpa only [R, posL_apply] using (hu.hardy (isRelative_posL j) x).1
  have hV : MemLp (fun y => g.molecule.tagEnergy X y • u y) 2 volume := by
    refine (((hR 0).add (hR 1)).add (hu.memLp.const_smul c)).ae_eq (ae_of_all _ fun y => ?_)
    simp only [R, c, x, Molecule.tagEnergy, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, lt_self_iff_false, ite_false, add_zero, Fin.sum_univ_two, one_div,
      EquilateralTrimer.molecule, one_mul, Pi.add_apply, Pi.smul_apply]
    rw [norm_sub_rev (pos y 0) (pos X 0), norm_sub_rev (pos y 1) (pos X 0)]
    rw [← add_smul, ← add_smul]
    change ((‖pos X 0 - pos y 0‖⁻¹ + ‖pos X 0 - pos y 1‖⁻¹ -
      ∑ i : Fin 3, ‖pos X 0 - g.position i‖⁻¹) • u y) =
      ((‖pos X 0 - pos y 0‖⁻¹ + ‖pos X 0 - pos y 1‖⁻¹ +
      -(∑ i : Fin 3, ‖pos X 0 - g.position i‖⁻¹)) • u y)
    rw [sub_eq_add_neg]
  have hTag : Integrable (fun y => g.molecule.tagEnergy X y * ‖u y‖ ^ 2) :=
    (integrable_inner_of_memLp hV hu.memLp).congr
      (ae_of_all _ fun y => by simp only [real_inner_smul_left, real_inner_self_eq_norm_sq])
  have hMass := (hu.memLp.integrable_norm_pow two_ne_zero).const_mul (-(1/d))
  have hEt := integral_mono_ae (hMass.sub hAU) hTag (by
    filter_upwards [tagEnergy_lower_movingDeficit g X hd] with y hy
    exact (by simpa only [Pi.sub_apply, sub_mul] using
      mul_le_mul_of_nonneg_right hy (sq_nonneg ‖u y‖)))
  simp only [Pi.sub_apply] at hEt
  rw [integral_sub hMass hAU, integral_const_mul] at hEt
  have hL := hLoDefect.trans (mul_le_mul_of_nonneg_left hloMass (by positivity))
  have hQ : 0 ≤ ∫ y, ‖hi y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hH := mul_le_mul_of_nonneg_right hGap hQ
  let N := ∫ y, ‖u y‖ ^ 2
  let Q := ∫ y, ‖hi y‖ ^ 2
  let B := ∫ y, A y * ‖u y‖ ^ 2
  let L := ∫ y, A y * ‖lo y‖ ^ 2
  change B ≤ 2 * L + 2 * (2/d) * Q at htr
  change L ≤ (C/d^2) * N at hL
  change (4/d) * Q ≤ δ * Q at hH
  change -(1/d) * N - B ≤ _ at hEt
  change E * N + δ * Q ≤ _ at hSpectral
  change (E - 1/d - 2*C/d^2) * N ≤ _
  have ht : 2 * (2/d) = 4/d := by ring
  rw [ht] at htr
  rw [show (E - 1/d - 2*C/d^2) * N = E * N - (1/d)*N - 2*((C/d^2)*N) by ring]
  linarith only [htr, hL, hH, hEt, hSpectral]

/-- Uniform local floor for arbitrary H¹ spectators relative to the physical ion. -/
theorem eventually_localIonicForm :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (ion : State g.molecule 2),
      ion.IsGround → ∀ (X : Config 1) (d : ℝ), 0 < d → d ≤ D^4 →
        (∀ i, d ≤ ‖pos X 0 - g.position i‖) → 4/d ≤ δ →
        ∀ {v : Config 2 → ℂ} {dv : Fin 2 × Fin 3 → Config 2 → ℂ},
        HasH1Gradient v dv →
        (ion.energy - 1/d - 2*C/d^2)*(∫ y, ‖v y‖^2) ≤
          energyForm g.molecule v dv + ∫ y, g.molecule.tagEnergy X y * ‖v y‖^2 := by
  classical
  obtain ⟨G, hG⟩ := eventually_low_deficit_bound
  obtain ⟨K, A, _, _, hAtomic⟩ := AtomicProfile.eventually_accurate
  obtain ⟨C, hC, hLow⟩ := hG A
  refine ⟨C, G.margin, hC, G.margin_pos, ?_⟩
  filter_upwards [hLow, hAtomic, G.eventually_ionEigenBasis]
    with D hLow hT hBasis g ion hi X d hd hdD hx hdGap v dv hv
  obtain ⟨T, hT⟩ := hT
  obtain ⟨H,m,_,b,E,df,l,_,h₂,hEigen,hSol,hHigh⟩ := hBasis g ion hi
  let u (i : Fin m) : IonSpace := b i
  have hu : Orthonormal ℂ u := orthonormal_iff_ite.mpr fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  have hNorm (i : Fin m) : (∫ y, ‖u i y‖^2) = 1 := by
    have h : ‖u i‖^2 = ∫ y, ‖u i y‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    rw [← h, hu.1 i, one_pow]
  let V := hv.memLp.toLp v
  let c (i : Fin m) := ⟪u i,V⟫_ℂ
  let R := V - ∑ i, c i • u i
  obtain ⟨w,dw,hw,hR,hOrth,hsp,hMass,hForm⟩ :=
    ion_removeOrthonormalModes u df l E hu h₂ hEigen hv
  have hR' : R =ᵐ[volume] w := hR
  have hRorth (i : Fin m) : ⟪u i,R⟫_ℂ = 0 := hOrth i
  have hOrt : R ∈ (G.block g H)ᗮ := by
    intro x hx
    let z : G.block g H := ⟨x,hx⟩
    have h : (∑ i, (b.repr z i) • u i) = x := by
      have he := congrArg (fun y : G.block g H => (y : IonSpace)) (b.sum_repr z)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using he
    rw [← h, sum_inner]
    simp only [inner_smul_left, hRorth, mul_zero, Finset.sum_const_zero]
  have hp := hHigh R dw (hw.congr_ae hR') hOrt
  have hmassR : ‖R‖^2 = ∫ y, ‖w y‖^2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae hR' hR']
    simp only [real_inner_self_eq_norm_sq]
  have hformR : energyForm g.molecule (⇑R) dw = energyForm g.molecule w dw := by
    unfold energyForm
    exact integral_congr_ae (hR'.mono fun _ hy => by simp only [hy])
  rw [hmassR,hformR] at hp
  let z : G.block g H := ∑ i, c i • b i
  have hz : (z : IonSpace) = ∑ i, c i • u i := by
    simp only [z, Submodule.coe_sum, Submodule.coe_smul]
    rfl
  have hZ : (z : IonSpace) =ᵐ[volume] fun y => ∑ i, c i • u i y := by
    rw [hz]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • u i),
      ae_all_iff.mpr fun i => Lp.coeFn_smul (c i) (u i)] with y hy hs
    rw [hy, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hs i
  have hs : ∀ᵐ y, v y = (z : IonSpace) y + w y :=
    hZ.mono fun y hy => (hsp y).trans (by rw [hy])
  have hAdd : (z : IonSpace) + R = V := by dsimp [R]; rw [hz]; abel
  have hOrthZ : ⟪(z : IonSpace),R⟫_ℂ = 0 := hOrt z z.property
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (z : IonSpace) R hOrthZ
  rw [hAdd] at hh
  have hzn : ‖(z : IonSpace)‖^2 = ∫ y, ‖(z : IonSpace) y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hVI : ‖V‖^2 = ∫ y, ‖v y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      inner_eq_integral_of_ae hv.memLp.coeFn_toLp hv.memLp.coeFn_toLp]
    simp only [real_inner_self_eq_norm_sq]
  simp only [← pow_two] at hh
  rw [hzn, hVI] at hh
  have hLM : (∫ y, ‖(z : IonSpace) y‖ ^ 2) ≤ ∫ y, ‖v y‖ ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg ‖R‖)).trans hh.symm.le
  have hE (i : Fin m) : ion.energy ≤ E i := by
    have h := scalarIonicForm_groundFloor hi (hSol i).hasH1Gradient
    rwa [scalarEigen_energyForm (hSol i), hNorm i, mul_one, mul_one] at h
  have hSpec : ion.energy * (∫ y, ‖v y‖ ^ 2) + G.margin * (∫ y, ‖w y‖ ^ 2) ≤
      energyForm g.molecule v dv := by
    have hb : ion.energy * (∑ i, ‖c i‖ ^ 2) ≤ ∑ i, E i * ‖c i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hE i) (sq_nonneg _)
    rw [hMass, hForm]
    linarith only [hb, hp]
  have hdef := (hLow g H T hT hd hdD hx z).2
  rw [hzn] at hdef
  exact localIonicForm_of_lowHigh g X hd hx hC hdGap hv (Lp.memLp (z : IonSpace))
    hs hLM hdef hSpec

/-- The matching-region shifted form for the actual spin-resolved tagged slices. -/
theorem eventually_actualTaggedLocalIonicForm :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D)
        (e : Division 3 1 2) (neutral : State g.molecule 3) (ion : State g.molecule 2),
      ion.IsGround → ∀ᵐ X : Config 1, ∀ d : ℝ, 0 < d → d ≤ D^4 →
        (∀ i, d ≤ ‖pos X 0 - g.position i‖) → 4/d ≤ δ → ∀ τ : Spins 1,
        let U := fun σ y => neutral.ψ (e.joinSpin (τ,σ)) (e.join X y)
        let G := fun σ p y => neutral.grad (e.joinSpin (τ,σ))
          (e (.inr p.1),p.2) (e.join X y)
        let N := ∑ σ, ∫ y, ‖U σ y‖^2
        (ion.energy-neutral.energy-1/d-2*C/d^2)*N ≤
          ((∑ σ, energyForm g.molecule (U σ) (G σ)) +
            ∑ σ, ∫ y, g.molecule.tagEnergy X y * ‖U σ y‖^2) - neutral.energy*N := by
  obtain ⟨C,δ,hC,hδ,hLocal⟩ := eventually_localIonicForm
  refine ⟨C,δ,hC,hδ,?_⟩
  filter_upwards [hLocal] with D hLocal g e neutral ion hi
  filter_upwards [neutral.exists_slice e] with X hX
  intro d hd hdD hx hGap τ
  obtain ⟨s, hWave, hGrad⟩ := hX τ
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun (σ : Spins 2) _ =>
    hLocal g ion hi X d hd hdD hx hGap (s.hasH1Gradient σ)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hSum
  have hFinal := sub_le_sub_right hSum (neutral.energy * s.normSq)
  unfold State.normSq at hFinal
  rw [← sub_mul] at hFinal
  have hWave' : s.ψ = fun σ y => neutral.ψ (e.joinSpin (τ, σ)) (e.join X y) :=
    funext fun σ => funext (hWave σ)
  have hGrad' : s.grad = fun σ p y => neutral.grad (e.joinSpin (τ, σ)) (e (.inr p.1), p.2) (e.join X y) :=
    funext fun σ => funext fun p => funext (hGrad σ p)
  rw [hWave', hGrad'] at hFinal
  convert hFinal using 1 <;> ring

end MolecularGround.Fractional.ReciprocalCrossing
