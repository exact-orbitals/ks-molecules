module

public import MolecularGround.Fractional.TrimerSpectralFloor

/-! Min-max transfer of a localized form bound to the true low-mode complement. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

private lemma mass_eq_norm {W : HeatSpace} {w : Config 3 → ℂ} (h : W =ᵐ[volume] w) :
    (∫ x, ‖w x‖ ^ 2) = ‖W‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae h h]
  simp only [real_inner_self_eq_norm_sq]

private lemma mass_sub {u w : Config 3 → ℂ} (hu : MemLp u 2 volume) (hw : MemLp w 2 volume)
    (ho : (∫ x, ⟪u x,w x⟫_ℂ) = 0) (hn : (∫ x, ⟪u x,u x⟫_ℂ) = 1) (a : ℂ) :
    (∫ x, ‖w x - a • u x‖ ^ 2) = (∫ x, ‖w x‖ ^ 2) + ‖a‖ ^ 2 := by
  let W : HeatSpace := hw.toLp w
  let U : HeatSpace := hu.toLp u
  have he : W - a • U =ᵐ[volume] (fun x => w x - a • u x) := by
    filter_upwards [Lp.coeFn_sub W (a • U), Lp.coeFn_smul a U,hw.coeFn_toLp,hu.coeFn_toLp]
      with x hx hy hz ht
    rw [hx, Pi.sub_apply, hy, Pi.smul_apply, show W x = w x from hz, show U x = u x from ht]
  have hp : ⟪U,W⟫_ℂ = 0 := (inner_eq_integral_of_ae hu.coeFn_toLp hw.coeFn_toLp).trans ho
  have hq : ⟪U,U⟫_ℂ = 1 := (inner_eq_integral_of_ae hu.coeFn_toLp hu.coeFn_toLp).trans hn
  have hU : ‖U‖ ^ 2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K] at hq
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_one]
    exact hq
  rw [mass_eq_norm he,mass_eq_norm hw.coeFn_toLp,norm_sub_sq (𝕜 := ℂ),
    inner_smul_right,← inner_conj_symm W U,hp,norm_smul,mul_pow,hU]
  simp [W]

variable {ι : Type} [Fintype ι] {mol : Molecule} {L : ℝ}

structure LowModes (mol : Molecule) (L : ℝ) (ι : Type) where
  u : ι → Config 3 → ℂ
  du : ι → Fin 3 × Fin 3 → Config 3 → ℂ
  l : ι → Config 3 → ℂ
  A : ι → ℝ
  h₂ : ∀ i, HasH2Laplacian (u i) (du i) (l i)
  equation : ∀ i, mol.shifted (A i) (u i) (l i) =ᵐ[volume] 0
  norm : ∀ i, (∫ x, ⟪u i x,u i x⟫_ℂ) = 1
  orth : ∀ i j, i ≠ j → (∫ x, ⟪u i x,u j x⟫_ℂ) = 0
  below : ∀ i, A i < L

namespace LowModes

variable (P : LowModes mol L ι)

omit [Fintype ι] in
private theorem remove (w : Config 3 → ℂ) (dw : Fin 3 × Fin 3 → Config 3 → ℂ)
    (hw : HasH1Gradient w dw) (ho : ∀ i, (∫ x, ⟪P.u i x,w x⟫_ℂ) = 0)
    (a : ι → ℂ) (s : Finset ι) :
    ∃ z dz, HasH1Gradient z dz ∧
      (∀ v : Config 3 → ℂ, MemLp v 2 volume →
        (∫ x, ⟪v x,z x⟫_ℂ) = (∫ x, ⟪v x,w x⟫_ℂ) - ∑ i ∈ s, a i * ∫ x, ⟪v x,P.u i x⟫_ℂ) ∧
      energyForm mol z dz - L * (∫ x, ‖z x‖ ^ 2) = energyForm mol w dw - L * (∫ x, ‖w x‖ ^ 2) -
        ∑ i ∈ s, (L - P.A i) * ‖a i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨w,dw,hw,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z,dz,hz,hp,hq⟩ := ih
    have hm := (P.h₂ i).hasH1Gradient.memLp
    have hoz : (∫ x, ⟪P.u i x,z x⟫_ℂ) = 0 := by
      rw [hp _ hm,ho,Finset.sum_eq_zero (fun j hj => ?_),sub_zero]
      rw [P.orth i j (by rintro rfl; contradiction),mul_zero]
    have h := (P.h₂ i).clm (complexMult (a i))
    refine ⟨_,_,hz.sub h.hasH1Gradient,fun v hv => ?_,?_⟩
    · refine (pair_sub_proj hv hm hz.memLp (a i)).trans ?_
      rw [hp v hv,Finset.sum_insert hi]
      ring
    · have hb := shifted_energy_sub h (shifted_complexMult (P.equation i) (a i)) hz
      have hn : (∫ x, ‖z x - complexMult (a i) (P.u i x)‖ ^ 2) =
          (∫ x, ‖z x‖ ^ 2) + ‖a i‖ ^ 2 := mass_sub hm hz.memLp hoz (P.norm i) _
      rw [Finset.sum_insert hi,hn]
      rw [hn] at hb
      linarith

/-- Localized trial probes need no mutual orthogonality. The low-mode
equations and the strict level inequalities force the overlap matrix
to be invertible, yielding the same lower bound off the true modes. -/
theorem minmax (v : ι → Config 3 → ℂ) (hv : ∀ i, MemLp (v i) 2 volume)
    (hgap : ∀ (w : Config 3 → ℂ) (dw : Fin 3 × Fin 3 → Config 3 → ℂ), HasH1Gradient w dw →
      (∀ i, (∫ x, ⟪v i x, w x⟫_ℂ) = 0) → L * (∫ x, ‖w x‖ ^ 2) ≤ energyForm mol w dw)
    (w : Config 3 → ℂ) (dw : Fin 3 × Fin 3 → Config 3 → ℂ) (hw : HasH1Gradient w dw)
    (ho : ∀ i, (∫ x, ⟪P.u i x,w x⟫_ℂ) = 0) :
    L * (∫ x, ‖w x‖ ^ 2) ≤ energyForm mol w dw := by
  classical
  let S : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun a j => ∑ i, a i * ∫ x, ⟪v j x,P.u i x⟫_ℂ
      map_add' := by intros; ext j : 1; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; ext j : 1; simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul,
        mul_assoc,Finset.mul_sum] }
  have hnonneg (i : ι) (a : ι → ℂ) : 0 ≤ (L-P.A i) * ‖a i‖ ^ 2 :=
    mul_nonneg (sub_pos.mpr (P.below i)).le (sq_nonneg _)
  have hinj : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).mpr ?_
    intro a ha
    obtain ⟨z,dz,hz,hp,hq⟩ := P.remove _ _ (hw.const_smul 0) (by simp) a Finset.univ
    have hb := hgap _ _ hz (fun j => by
      rw [hp _ (hv j),show (∑ i, a i * ∫ x, ⟪v j x,P.u i x⟫_ℂ) = 0 from congrFun ha j]
      simp)
    simp [energyForm] at hq
    by_contra hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hpos := Finset.sum_pos' (s := Finset.univ) (fun j _ => hnonneg j a)
      ⟨i,Finset.mem_univ _,mul_pos (sub_pos.mpr (P.below i)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi))⟩
    unfold energyForm at hb
    linarith
  obtain ⟨a,ha⟩ := LinearMap.injective_iff_surjective.mp hinj (fun j => ∫ x, ⟪v j x,w x⟫_ℂ)
  obtain ⟨z,dz,hz,hp,hq⟩ := P.remove _ _ hw ho a Finset.univ
  have hb := hgap _ _ hz (fun j => by
    rw [hp _ (hv j)]
    exact sub_eq_zero.mpr (congrFun ha j).symm)
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hnonneg i a)]

end LowModes

end MolecularGround.Fractional.Trimer

namespace MolecularGround.Fractional.EquilateralTrimer

open Trimer

/-- The indices are alternating, trivial, then four site-standard modes. -/
abbrev Six := Option (Option (Fin 4))

variable {D L : ℝ} (g : EquilateralTrimer D)

def spatialFloorOfLocalized (P : LowModes g.molecule L Six)
    (hsym : ∀ π, ∀ᵐ x, P.u (some none) (permute π x) = P.u (some none) x)
    (havg : ∀ i, ∀ᵐ x, P.u (some (some i)) x + P.u (some (some i)) (g.cycleConfig x) +
      P.u (some (some i)) (g.cycleConfig (g.cycleConfig x)) = 0)
    (v : Six → Config 3 → ℂ) (hv : ∀ i, MemLp (v i) 2 volume)
    (hgap : ∀ (w : Config 3 → ℂ) (dw : Fin 3 × Fin 3 → Config 3 → ℂ), HasH1Gradient w dw →
      (∀ i, (∫ x, ⟪v i x, w x⟫_ℂ) = 0) → L * (∫ x, ‖w x‖ ^ 2) ≤ energyForm g.molecule w dw) :
    g.SpatialFloor (P.A none) := by
  refine g.spatialFloorOfSix (P.u (some none)) (P.u none) (fun i => P.u (some (some i)))
    (P.h₂ _).hasH1Gradient.memLp (fun _ => (P.h₂ _).hasH1Gradient.memLp) hsym havg
    (P.h₂ none) (P.equation none) (P.norm none) (P.orth _ _ (by simp))
    (fun _ => P.orth _ _ (by simp)) (P.below none).le ?_
  intro w dw hw h₀ hs ha
  refine P.minmax v hv hgap w dw hw ?_
  rintro (_|(_|i))
  · exact ha
  · exact h₀
  · exact hs i

end MolecularGround.Fractional.EquilateralTrimer
