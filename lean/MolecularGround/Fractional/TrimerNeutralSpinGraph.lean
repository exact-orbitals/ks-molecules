module

public import MolecularGround.Fractional.TrimerNeutralPhysicalLine
public import MolecularGround.Analysis.ExteriorEstimate

/-! Lift fixed-spin graph estimates to the full three-electron spinor. -/

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.LocalizedGap

private theorem spin_orbit (σ : Spins 3)
    (hσ : (Finset.univ.filter fun i => σ i = 0).card = 2) :
    ∃ π : Equiv.Perm (Fin 3), σ = evenSpinTag ∘ π := by
  revert σ
  decide +kernel

private theorem spin_count :
    (Finset.univ.filter fun σ : Spins 3 =>
      (Finset.univ.filter fun i => σ i = 0).card = 2).card = 3 := by
  decide +kernel

/-- The exact global norm of an exchange-antisymmetric wave supported in the
physical fixed-spin subspace is three times the squared canonical component norm. -/
theorem spinor_integral_sq_of_fixed_spin {f : Config 3 → EuclideanSpace ℂ (Spins 3)}
    (hf : MemLp f 2 volume)
    (hAnti : IsAntisymmetric (fun σ x => f x σ))
    (hSpin : ∀ σ, (Finset.univ.filter fun i => σ i = 0).card ≠ 2 →
      (fun x => f x σ) =ᵐ[volume] 0) :
    (∫ x, ‖f x‖ ^ 2) = 3 * ∫ x, ‖f x evenSpinTag‖ ^ 2 := by
  let m := ∫ x, ‖f x evenSpinTag‖ ^ 2
  have hmass (σ : Spins 3) : (∫ x, ‖f x σ‖ ^ 2) =
      if (Finset.univ.filter fun i => σ i = 0).card = 2 then m else 0 := by
    split_ifs with hσ
    · obtain ⟨π,rfl⟩ := spin_orbit σ hσ
      rw [← (measurePreserving_permute π).integral_comp (by
        rw [← funext (permuteL_apply π)]
        exact (permuteL π).toHomeomorph.measurableEmbedding)]
      apply integral_congr_ae
      filter_upwards [hAnti π evenSpinTag] with x hx
      change f (permute π x) (evenSpinTag ∘ π) = _ at hx
      rw [hx,norm_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hp|hp <;> simp [hp]
    · calc
        _ = ∫ _ : Config 3, (0 : ℝ) := integral_congr_ae
          ((hSpin σ hσ).mono fun x hx => by simp [hx])
        _ = _ := integral_zero _ _
  have hI (σ : Spins 3) : Integrable (fun x => ‖f x σ‖ ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) σ).comp_memLp' hf).integrable_norm_pow two_ne_zero
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [integral_finsetSum _ fun σ _ => hI σ]
  simp_rw [hmass]
  rw [← Finset.sum_filter, Finset.sum_const, spin_count, nsmul_eq_mul]
  rfl

/-- Norm conversion from the fixed-spin component to the full spinor. -/
theorem spinor_norm_of_fixed_spin {f : Config 3 → EuclideanSpace ℂ (Spins 3)}
    (hf : MemLp f 2 volume)
    (hAnti : IsAntisymmetric (fun σ x => f x σ))
    (hSpin : ∀ σ, (Finset.univ.filter fun i => σ i = 0).card ≠ 2 →
      (fun x => f x σ) =ᵐ[volume] 0) :
    (eLpNorm f 2 volume).toReal = Real.sqrt 3 * (eLpNorm (fun x => f x evenSpinTag) 2 volume).toReal := by
  have hσ : MemLp (fun x => f x evenSpinTag) 2 volume := (EuclideanSpace.proj (𝕜 := ℂ) evenSpinTag).comp_memLp' hf
  have he := spinor_integral_sq_of_fixed_spin hf hAnti hSpin
  rw [← toReal_eLpNorm_sq hf, ← toReal_eLpNorm_sq hσ] at he
  have h : (eLpNorm f 2 volume).toReal ^ 2 =
      (Real.sqrt 3 * (eLpNorm (fun x => f x evenSpinTag) 2 volume).toReal) ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    exact he
  exact (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp h


private theorem spin_laplacian_unique {u v l m : Config 3 → ℂ}
    {du dv : Fin 3 × Fin 3 → Config 3 → ℂ}
    (hu : HasH2Laplacian u du l) (hv : HasH2Laplacian v dv m)
    (he : u =ᵐ[volume] v) : l =ᵐ[volume] m := by
  have h := hu.sub hv
  have h0 : (fun x => l x - m x) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (h.memLp_laplacian.locallyIntegrable one_le_two)
    intro η hη hSupp
    rw [← h.weak _ ⟨hη,hSupp⟩, ← integral_zero (Config 3) ℂ]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    change _ • (u x - v x) = 0
    rw [hx,sub_self,smul_zero]
  exact h0.mono fun _ hx => sub_eq_zero.mp hx

/-- The distributional Laplacian retains the same antisymmetry and selected
spin projection, so the exact fixed-spin norm ratio holds for the graph norm. -/
theorem laplacian_fixed_spin {mol : Molecule}
    {f l : Config 3 → EuclideanSpace ℂ (Spins 3)}
    {df : Fin 3 × Fin 3 → Config 3 → EuclideanSpace ℂ (Spins 3)}
    (hf : HasH2Laplacian f df l)
    (hAnti : IsAntisymmetric (fun σ x => f x σ))
    (hSpin : ∀ σ, (Finset.univ.filter fun i => σ i = 0).card ≠ 2 →
      (fun x => f x σ) =ᵐ[volume] 0) :
    IsAntisymmetric (fun σ x => l x σ) ∧
    (∀ σ, (Finset.univ.filter fun i => σ i = 0).card ≠ 2 →
      (fun x => l x σ) =ᵐ[volume] 0) := by
  have hComp (σ : Spins 3) : HasH2Laplacian (fun x => f x σ) (fun i x => df i x σ)
      (fun x => l x σ) := hf.clm ((EuclideanSpace.proj (𝕜 := ℂ) σ).restrictScalars ℝ)
  constructor
  · intro π σ
    let S := Motion.electrons mol π
    let a := ((Equiv.Perm.sign π : ℤ) : ℂ)
    obtain ⟨d,hd⟩ := S.h2 (hComp (σ ∘ π))
    have he : (fun x => f (permute π x) (σ ∘ π)) =ᵐ[volume] fun x => a * f x σ := hAnti π σ
    exact spin_laplacian_unique hd ((hComp σ).clm (complexMult a)) he
  · intro σ hσ
    have h0 : HasH2Laplacian (fun _ : Config 3 => (0 : ℂ)) (fun _ _ => 0) (fun _ => 0) := by
      exact ⟨⟨MemLp.zero,fun _ => MemLp.zero,by simp [HasWeakGradient]⟩,MemLp.zero,by simp⟩
    exact spin_laplacian_unique (hComp σ) h0 (hSpin σ hσ)

end MolecularGround.Fractional.Trimer.LocalizedGap
