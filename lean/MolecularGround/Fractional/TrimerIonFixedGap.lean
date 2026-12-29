module

public import MolecularGround.Fractional.TrimerIonEigenBasis
public import MolecularGround.Fractional.TrimerIonGroundProjection
public import MolecularGround.Fractional.TrimerIonModeRemoval

/-! The fixed-geometry form gap after removing the ionic ground line. -/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.PhysicalPair

variable {D : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)

/-- Scalar ground-line simplicity at the energy of the same actual ion. -/
def ScalarIonGroundLine : Prop :=
  ∀ (u : IonSpace) (du : Fin 2 × Fin 3 → Config 2 → ℂ),
    IsH2Solution g.molecule P.ion.energy u du → ∃ c : ℂ, u = c • P.ionMode

private theorem scalarEigenForm_exact {mol : Molecule} {E : ℝ}
    {f : Config 2 → ℂ} {df : Fin 2 × Fin 3 → Config 2 → ℂ} (hf : IsH2Solution mol E f df) :
    energyForm mol f df = E * ∫ y, ‖f y‖ ^ 2 := by
  let l := fun y => (2 * (mol.coulombEnergy y - E)) • f y
  have h : HasH2Laplacian f df l := hf
  have hH := h.hasH1Gradient
  have hG := h.integral_inner_gradient hH
  simp only [real_inner_self_eq_norm_sq] at hG
  have h1 := hH.integrable_coulomb mol
  have h2 := hH.integrable_sq.const_mul E
  have he : (∫ y, ⟪l y, f y⟫_ℝ) =
      2 * ((∫ y, mol.coulombEnergy y * ‖f y‖ ^ 2) - E * ∫ y, ‖f y‖ ^ 2) := by
    rw [← integral_const_mul E, ← integral_sub h1 h2, ← integral_const_mul]
    apply integral_congr_ae (.of_forall fun y => ?_)
    simp only [l, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [he] at hG
  unfold energyForm
  rw [integral_add hH.integrable_kinetic h1, integral_const_mul,
    integral_finsetSum _ fun q _ => hH.integrable_gradient_sq q]
  linarith only [hG]

/-- Every ground-orthogonal scalar spectator has a positive fixed-geometry
gap as a form inequality on H¹. The size of the gap uses the actual low
eigenvalues of the supplied geometry. -/
theorem eventually_scalarIonGap (G : IonProductGap) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : PhysicalPair g),
      P.ScalarIonGroundLine → ∃ δ > 0,
      ∀ {u : Config 2 → ℂ} {du : Fin 2 × Fin 3 → Config 2 → ℂ}
        (hu : HasH1Gradient u du), ⟪P.ionMode, hu.memLp.toLp u⟫_ℂ = 0 →
        (P.ion.energy + δ) * (∫ y, ‖u y‖^2) ≤ energyForm g.molecule u du := by
  classical
  filter_upwards [G.eventually_ionEigenBasis] with D hB g P hSimple
  obtain ⟨H, m, -, b, E, df, l, -, h₂, hEig, hSol, hHigh⟩ := hB g P.ion P.hi.1
  let u (i : Fin m) : IonSpace := b i
  have hu : Orthonormal ℂ u :=
    orthonormal_iff_ite.mpr fun i j => orthonormal_iff_ite.mp b.orthonormal i j
  have hE (i : Fin m) : P.ion.energy ≤ E i := by
    have hNorm : (∫ y, ‖u i y‖^2) = 1 := by
      rw [← toReal_eLpNorm_sq (Lp.memLp (u i)), ← Lp.norm_def, hu.1 i, one_pow]
    have h := ReciprocalCrossing.scalarIonicForm_groundFloor P.hi.1 (hSol i).hasH1Gradient
    change P.ion.energy * (∫ y, ‖u i y‖^2) ≤ energyForm g.molecule (u i) (df i) at h
    rwa [scalarEigenForm_exact (hSol i), hNorm, mul_one, mul_one] at h
  let a (i : Fin m) := if E i = P.ion.energy then G.margin else E i - P.ion.energy
  let A : Finset ℝ := insert G.margin (Finset.univ.image a)
  have hAn : A.Nonempty := ⟨G.margin,Finset.mem_insert_self ..⟩
  let δ := A.min' hAn
  have hδ : 0 < δ := by
    have h := Finset.min'_mem A hAn
    rcases Finset.mem_insert.mp h with hm | hi
    · change 0 < A.min' hAn
      rw [hm]
      exact G.margin_pos
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hi
      change a i = δ at hi
      rw [← hi]
      unfold a
      split_ifs with h
      · exact G.margin_pos
      · exact sub_pos.mpr ((hE i).lt_of_ne (Ne.symm h))
  have hδM : δ ≤ G.margin := Finset.min'_le _ _ (Finset.mem_insert_self ..)
  have hδa (i : Fin m) : δ ≤ a i :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i)))
  refine ⟨δ,hδ,fun {v dv} hv ho => ?_⟩
  let V := hv.memLp.toLp v
  let c (i : Fin m) := ⟪u i,V⟫_ℂ
  let R := V - ∑ i, c i • u i
  obtain ⟨w,dw,hw,hR,hOrth,-,hMass,hForm⟩ := ion_removeOrthonormalModes u df l E hu h₂ hEig hv
  have hR' : R =ᵐ[volume] w := hR
  have hOrth' (i : Fin m) : ⟪u i,R⟫_ℂ = 0 := hOrth i
  have hOrt : R ∈ (G.block g H)ᗮ := by
    intro x hx
    let z : G.block g H := ⟨x,hx⟩
    have hz : (∑ i, b.repr z i • u i) = x := by
      have h := congrArg (fun y : G.block g H => (y : IonSpace)) (b.sum_repr z)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
    rw [← hz, sum_inner]
    simp only [inner_smul_left, hOrth', mul_zero, Finset.sum_const_zero]
  have hp := hHigh R dw (hw.congr_ae hR') hOrt
  have hmR : ‖R‖^2 = ∫ y, ‖w y‖^2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae hR' hR']
    simp only [real_inner_self_eq_norm_sq]
  have hformR : energyForm g.molecule (⇑R) dw = energyForm g.molecule w dw := by
    unfold energyForm
    exact integral_congr_ae (hR'.mono fun _ hy => by simp only [hy])
  rw [hmR, hformR] at hp
  have hLow (i : Fin m) : (P.ion.energy+δ) * ‖c i‖^2 ≤ E i * ‖c i‖^2 := by
    by_cases he : E i = P.ion.energy
    · have hS := hSol i
      rw [he] at hS
      obtain ⟨k,hk⟩ := hSimple (u i) _ hS
      have hc : c i = 0 := by
        change ⟪P.ionMode,V⟫_ℂ = 0 at ho
        change ⟪u i,V⟫_ℂ = 0
        rw [hk,inner_smul_left,ho,mul_zero]
      simp [hc]
    · have ha := hδa i
      simp only [a, ite_eq_right he] at ha
      exact mul_le_mul_of_nonneg_right (by linarith only [ha]) (sq_nonneg _)
  rw [hMass,hForm,mul_add,Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun i _ => hLow i) ?_
  exact (mul_le_mul_of_nonneg_right (add_le_add_right hδM _) (integral_nonneg fun _ => sq_nonneg _)).trans hp

end MolecularGround.Fractional.Trimer.PhysicalPair
