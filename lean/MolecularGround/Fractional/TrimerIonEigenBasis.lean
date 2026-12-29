module

public import MolecularGround.Fractional.TrimerIonSpectralForm
public import MolecularGround.Fractional.TrimerIonClusterMoments

/-! Exact scalar two-electron modes and the physical complementary form floor. -/

open Filter MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open ReciprocalCrossing

set_option maxHeartbeats 650000 in
/-- The exact low eigenspace comes with the form lower bound on its full
H¹ complement, relative to the supplied physical ion. -/
theorem IonProductGap.eventually_ionEigenBasis (G : IonProductGap) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (ion : State g.molecule 2),
    ion.IsGround → ∃ H : IonResolvent g.molecule, ∃ m ≤ 9,
      ∃ b : OrthonormalBasis (Fin m) ℂ (G.block g H),
      ∃ (E : Fin m → ℝ) (df : Fin m → Fin 2 × Fin 3 → Config 2 → ℂ)
        (l : Fin m → Config 2 → ℂ),
      (∀ i, E i ≤ -7/8) ∧
      (∀ i, HasH2Laplacian (b i : IonSpace) (df i) (l i)) ∧
      (∀ i, g.molecule.shifted (E i) (b i : IonSpace) (l i) =ᵐ[volume] 0) ∧
      (∀ i, IsH2Solution g.molecule (E i) (b i : IonSpace) (df i)) ∧
      ∀ (v : IonSpace) (dv : Fin 2 × Fin 3 → Config 2 → ℂ),
        HasH1Gradient v dv → v ∈ (G.block g H)ᗮ →
          (ion.energy + G.margin) * ‖v‖^2 ≤ energyForm g.molecule v dv := by
  obtain ⟨D₀,hD₀,hE⟩ := low_sector_upper (ε := 1) (by norm_num)
  filter_upwards [eventually_ge_atTop (384*G.R), eventually_ge_atTop D₀,
    IonProductGap.eventually_c_add_ionEnergy_nonneg]
    with D hD hD₁ hc g ion hi
  obtain ⟨H⟩ := exists_ionResolvent g.molecule
  obtain ⟨m,hm,b,r,hr⟩ := G.exists_block_basis g H hD
  let E (i : Fin m) := (r i)⁻¹-H.c
  have hmode i := G.eigenmode g H (b i) (b.orthonormal.1 i) (r i) (hr i)
  choose df l h using fun i => (hmode i).2
  refine ⟨H,m,hm,b,E,df,l,fun i => (hmode i).1.le.trans G.level_le_eigen_tail,
    fun i => (h i).1, fun i => (h i).2, fun i => ?_, ?_⟩
  · have hLap : l i =ᵐ[volume] fun y => (2*(g.molecule.coulombEnergy y - E i)) • (b i : IonSpace) y := by
      filter_upwards [(h i).2] with y hy
      rw [Molecule.shifted, Pi.zero_apply, ← eq_neg_iff_add_eq_zero] at hy
      calc
        l i y = (-2:ℝ) • ((-(1/2):ℝ) • l i y) := by module
        _ = (-2:ℝ) • (-((g.molecule.coulombEnergy y-E i) • (b i : IonSpace) y)) :=
          congrArg (fun z : ℂ => (-2:ℝ) • z) hy
        _ = _ := by module
    refine ⟨(h i).1.hasH1Gradient, (h i).1.memLp_laplacian.ae_eq hLap, fun η hη => ?_⟩
    rw [(h i).1.weak η hη]
    exact integral_congr_ae (hLap.mono fun y hx => congrArg (fun z : ℂ => η y • z) hx)
  · intro v dv hv hvorth
    have ht := G.high_form_bound g H (hc g H ion hi)
      (fun _ _ hu => scalarIonicForm_groundFloor hi hu) hv hvorth
    have hh := (hE D hD₁ g).1
    rw [← hi.2,EReal.coe_le_coe_iff] at hh
    have hDPos := hD₀.trans_le hD₁
    have hUpper : ion.energy ≤ -1 := by
      have hx : 0 ≤ 1/D := by positivity
      rw [show (3:ℝ)/D = 3*(1/D) by ring] at hh
      linarith
    exact (mul_le_mul_of_nonneg_right (by linarith : ion.energy+G.margin ≤ -1+G.margin)
      (sq_nonneg ‖v‖)).trans ht

end MolecularGround.Fractional.Trimer
