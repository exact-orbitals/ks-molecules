module

public import MolecularGround.Fractional.TrimerIonEigenBasis
public import MolecularGround.Fractional.TrimerIonModeRemoval

/-! Physical exterior coercivity after exact spectral removal in the spectator variables. -/

open Filter MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

set_option maxHeartbeats 650000 in
/-- All low-cluster inputs to the exterior form are automatic for a
sufficiently separated equilateral trimer. -/
theorem eventually_actualTaggedExteriorIonicForm :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), (∀ k, ‖g.position k‖ ≤ D) →
      ∀ (e : Division 3 1 2) (neutral : State g.molecule 3) (ion : State g.molecule 2),
      ion.IsGround → ∀ᵐ X : Config 1, 2*D ≤ ‖pos X 0‖ → 4/‖pos X 0‖ ≤ δ →
        ∀ τ : Spins 1,
        let r := ‖pos X 0‖
        let U := fun σ y => neutral.ψ (e.joinSpin (τ,σ)) (e.join X y)
        let G := fun σ p y => neutral.grad (e.joinSpin (τ,σ))
          (e (.inr p.1),p.2) (e.join X y)
        let N := ∑ σ, ∫ y, ‖U σ y‖^2
        (ion.energy-neutral.energy-1/r-((6+2*C)*D)/r^2)*N ≤
          ((∑ σ, energyForm g.molecule (U σ) (G σ)) +
            ∑ σ, ∫ y, g.molecule.tagEnergy X y * ‖U σ y‖^2) - neutral.energy*N := by
  classical
  obtain ⟨G⟩ := exists_ionProductGap
  obtain ⟨D₀,C,hD₀,hC,hCluster⟩ := equilateralIon_clusterLowHigh
  refine ⟨C,G.margin,hC,G.margin_pos,?_⟩
  filter_upwards [eventually_ge_atTop D₀,G.eventually_ionEigenBasis]
    with D hD hBasis g hN e neutral ion hi
  have hDpos : 0 < D := zero_lt_one.trans_le (hD₀.trans hD)
  obtain ⟨H,m,hm,b,E,df,l,hBelow,h₂,hEigen,hSol,hHigh⟩ := hBasis g ion hi
  let u (i : Fin m) : IonSpace := b i
  have hu : Orthonormal ℂ u := orthonormal_iff_ite.mpr fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  have hNorm (i : Fin m) : (∫ y, ‖u i y‖^2) = 1 := by
    have h : ‖u i‖^2 = ∫ y, ‖u i y‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    rw [← h, hu.1 i, one_pow]
  have hsplit (v : Config 2 → ℂ) (dv : Fin 2 × Fin 3 → Config 2 → ℂ)
      (hv : HasH1Gradient v dv) :
      ∃ (c : Fin m → ℂ) (w : Config 2 → ℂ), MemLp w 2 volume ∧
        (∀ᵐ y, v y = (∑ i, c i • u i y) + w y) ∧
        (∫ y, ‖v y‖^2) = (∑ i, ‖c i‖^2) + (∫ y, ‖w y‖^2) ∧
        (∑ i, E i * ‖c i‖^2) + (ion.energy + G.margin) * (∫ y, ‖w y‖^2) ≤
          energyForm g.molecule v dv := by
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
    refine ⟨c,w,hw.memLp,ae_of_all _ hsp,hMass,?_⟩
    calc
      _ ≤ (∑ i, E i * ‖c i‖^2) + energyForm g.molecule w dw := add_le_add_right hp _
      _ = _ := hForm.symm
  have hCharge : totalCharge g.molecule = 3 := by
    change (∑ _i : Fin 3, (1:ℝ)) = 3
    norm_num
  exact actualTaggedExteriorIonicForm hCharge hDpos hN e neutral ion
    (hCluster D hD g hN ion hi (by simpa using hm) (fun i y => u i y) df E hBelow hNorm hSol G.margin hsplit)

end MolecularGround.Fractional.ReciprocalCrossing
