module

public import MolecularGround.Fractional.TrimerSphereAngularExtension
public import MolecularGround.Fractional.TrimerOddHalfBarrierDrift

/-! Smooth angular cutoffs and exact radial derivative scaling for the odd
half-power barrier. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private def rayExtension (f : R3 → ℝ) (x : R3) : ℝ := f (‖x‖⁻¹ • x)

private theorem rayExtension_contDiffOn {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (rayExtension f) ({0}ᶜ : Set R3) := by
  have hn : ContDiffOn ℝ ∞ (fun x : R3 => ‖x‖) ({0}ᶜ : Set R3) := contDiffOn_norm
  exact hf.comp_contDiffOn ((hn.inv fun _ hx => norm_ne_zero_iff.mpr hx).smul contDiffOn_id)

private theorem rayExtension_smul (f : R3 → ℝ) {c : ℝ} (hc : 0 < c) (x : R3) :
    rayExtension f (c • x) = rayExtension f x := by
  unfold rayExtension
  rw [norm_smul,Real.norm_of_nonneg hc.le,smul_smul]
  congr 1
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]

private theorem rayExtension_grad_scale (f : R3 → ℝ) {c : ℝ} (hc : 0 < c) (x : R3) :
    oddBarrierGrad (rayExtension f) x = c * oddBarrierGrad (rayExtension f) (c • x) := by
  have hEq : (fun y => rayExtension f (c • y)) = rayExtension f :=
    funext fun y => rayExtension_smul f hc y
  have hd (i : Fin 3) : partialDeriv i (rayExtension f) x =
      c * partialDeriv i (rayExtension f) (c • x) := by
    conv_lhs => rw [← hEq]
    exact partialDeriv_comp_smul c (rayExtension f) i x
  simp_rw [oddBarrierGrad,hd,mul_pow,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]

private theorem rayExtension_laplacian {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : R3} (hx : x ≠ 0) :
    Δ (rayExtension f) x = angularLaplacian f (‖x‖⁻¹ • x) / ‖x‖^2 := by
  have H := carrierGauge_rayExtension (κ := 0) (p := 0) hf hx
  have he : (fun y : R3 => carrierWeight 0 0 ‖y‖) = fun _ => 1 := by
    funext y
    simp [carrierWeight]
  change gaugeDrift (fun y : R3 => carrierWeight 0 0 ‖y‖) (rayExtension f) x = _ at H
  rw [he] at H
  simpa [gaugeDrift,partialDeriv,one_div,div_eq_mul_inv,mul_comm] using H

/-- An angular cutoff equal to zero on the inner directions and uniformly
large outside the containing patch. It comes with the derivative bounds
required by the full-vector barrier. -/
theorem exists_oddAngularCutoff {K V : Set R3} (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) {M : ℝ} (hM : 0 ≤ M) :
    ∃ (α : R3 → ℝ) (L : Set R3) (J J₀ : ℝ),
      IsCompact L ∧ L ⊆ V ∧ 0 ≤ J ∧ 0 ≤ J₀ ∧
      ContDiffOn ℝ ∞ α ({0}ᶜ : Set R3) ∧
      (∀ x, 0 ≤ α x) ∧
      (∀ x, ‖x‖⁻¹ • x ∈ K → α x = 0) ∧
      (∀ x, ‖x‖⁻¹ • x ∉ L → α x = M) ∧
      ∀ x ≠ (0 : R3),
        oddBarrierGrad α x ≤ J / ‖x‖ ∧ Δ α x ≤ J₀ / ‖x‖^2 ∧
        ∀ κ p : ℝ, oddBarrierGradDot (fun y : R3 => carrierWeight κ p ‖y‖) α x = 0 := by
  obtain ⟨χ,hχ,hχV,hχ01,W,hW,hKW,hχ1⟩ := exists_cutoff_eq_one hV hK hKV
  let f := fun x => M * (1 - χ x)
  let α := rayExtension f
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (contDiff_const.sub hχ.smooth)
  have hα := rayExtension_contDiffOn hf
  have hSphere : Metric.sphere (0 : R3) 1 ⊆ ({0}ᶜ : Set R3) := by
    intro x hx
    exact norm_ne_zero_iff.mp (by simpa [Metric.mem_sphere,dist_zero_right] using
      ((show ‖x‖ = 1 by simpa [Metric.mem_sphere,dist_zero_right] using hx).trans_ne one_ne_zero))
  have hgc : ContinuousOn (oddBarrierGrad α) (Metric.sphere 0 1) := by
    unfold oddBarrierGrad
    exact (continuousOn_finsetSum _ fun i _ =>
      (((contDiffOn_partialDeriv isOpen_compl_singleton hα i).continuousOn.mono hSphere).pow 2)).sqrt
  have hLc : Continuous (angularLaplacian f) := by
    have hRot (i j : Fin 3) {q : R3 → ℝ} (hq : ContDiff ℝ ∞ q) :
        ContDiff ℝ ∞ (angularRotation i j q) := by
      unfold angularRotation
      exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul (contDiff_partialDeriv hq j)).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.mul (contDiff_partialDeriv hq i)))
    unfold angularLaplacian
    exact (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (hRot i j (hRot i j hf)).continuous)
  obtain ⟨J,hJ⟩ := (isCompact_sphere (0 : R3) 1).exists_bound_of_continuousOn hgc
  obtain ⟨J₀,hJ₀⟩ := (isCompact_sphere (0 : R3) 1).exists_bound_of_continuousOn hLc.continuousOn
  refine ⟨α,tsupport χ,max J 0,max J₀ 0,hχ.compact.isCompact,hχV,
    le_max_right _ _,le_max_right _ _,hα,?_,?_,?_,?_⟩
  · intro x
    exact mul_nonneg hM (sub_nonneg.mpr (hχ01 _).2)
  · intro x hx
    change M * (1 - χ (‖x‖⁻¹ • x)) = 0
    rw [hχ1 _ (hKW hx),sub_self,mul_zero]
  · intro x hx
    change M * (1 - χ (‖x‖⁻¹ • x)) = M
    rw [image_eq_zero_of_notMem_tsupport hx,sub_zero,mul_one]
  · intro x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u := ‖x‖⁻¹ • x
    have hu : u ∈ Metric.sphere (0 : R3) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,show u = ‖x‖⁻¹ • x by rfl,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hr.ne']
    have hG := rayExtension_grad_scale f (inv_pos.mpr hr) x
    change oddBarrierGrad α x = ‖x‖⁻¹ * oddBarrierGrad α u at hG
    have hGrad : oddBarrierGrad α u ≤ max J 0 := (Real.le_norm_self _).trans ((hJ u hu).trans (le_max_left _ _))
    rw [hG,show max J 0 / ‖x‖ = ‖x‖⁻¹ * max J 0 by ring]
    refine ⟨mul_le_mul_of_nonneg_left hGrad (inv_nonneg.mpr hr.le),?_,?_⟩
    · rw [rayExtension_laplacian hf hx]
      exact div_le_div_of_nonneg_right
        ((Real.le_norm_self _).trans ((hJ₀ u hu).trans (le_max_left _ _))) (sq_nonneg _)
    · intro κ p
      let w := fun y : R3 => carrierWeight κ p ‖y‖
      have hw : w x ≠ 0 := (Real.exp_pos _).ne'
      have H := carrierGauge_rayExtension (κ := κ) (p := p) hf hx
      change gaugeDrift w α x = _ at H
      rw [gaugeDrift,smul_eq_mul,rayExtension_laplacian hf hx] at H
      simp only [smul_eq_mul] at H
      have hSum : (∑ i, (partialDeriv i w x / w x) * partialDeriv i α x) =
          oddBarrierGradDot w α x / w x := by
        rw [oddBarrierGradDot,Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hSum] at H
      have hZ : 2 * (oddBarrierGradDot w α x / w x) = 0 := by
        simp only [div_eq_mul_inv] at H
        rw [div_eq_mul_inv]
        linear_combination H
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hZ).resolve_left (by norm_num))).resolve_right hw

end MolecularGround.Fractional.ReciprocalCrossing
