module

public import MolecularGround.Analysis.ContinuumFredholmLocal
public import MolecularGround.Analysis.ContinuumFredholmAdjugate

/-! Meromorphic analytic Fredholm inverse. A finite-dimensional adjugate
supplies the analytic numerator for the compressed inverse; the sole scalar
denominator is the finite determinant. -/

open Filter Topology Metric

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuum_local_analytic_fredholm_meromorphic (K : ℂ → H →L[ℂ] H) (z₀ : ℂ)
    (hK : AnalyticAt ℂ K z₀) (hc : IsCompactOperator (K z₀))
    (hnear : ∀ᶠ z in 𝓝[≠] z₀, IsUnit (1-K z)) :
    MeromorphicAt (fun z : ℂ => Ring.inverse (1-K z)) z₀ := by
  obtain ⟨P,⟨W,hW,hP⟩,_,happrox⟩ := continuum_compact_projection_approx (K z₀) hc (1/2) (by norm_num)
  letI : FiniteDimensional ℂ W := hW
  letI : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let p := P.codRestrict W hP
  let J := W.subtypeL
  let Q : ℂ → H →L[ℂ] H := fun z => K z-P.comp (K z)
  let R : ℂ → H →L[ℂ] H := fun z => Ring.inverse (1-Q z)
  let D : ℂ → W →L[ℂ] W := fun z => 1-(p.comp (K z)).comp ((R z).comp J)
  let d := fun z => LinearMap.det (D z).toLinearMap
  let N : ℂ → H →L[ℂ] H := fun z =>
    ((R z).comp J).comp ((continuumAdjugate (D z)).comp ((p.comp (K z)).comp (R z)))
  have hQ₀ : DifferentiableAt ℂ Q z₀ := hK.differentiableAt.fun_sub ((differentiableAt_const P).clm_comp hK.differentiableAt)
  have hsmall₀ : ‖Q z₀‖ < 1 := happrox.trans_lt (by norm_num)
  have hsmall : ∀ᶠ z in 𝓝 z₀, ‖Q z‖ < 1 :=
    hQ₀.continuousAt.norm.eventually_lt continuousAt_const hsmall₀
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.1 (hsmall.and hK.eventually_analyticAt)
  have hall : ∀ z ∈ ball z₀ r, ‖Q z‖ < 1 ∧ AnalyticAt ℂ K z := fun z hz => hball hz
  have hR (z : ℂ) (hz : z ∈ ball z₀ r) : DifferentiableAt ℂ R z := by
    obtain ⟨hq,hk⟩ := hall z hz
    have hQ : DifferentiableAt ℂ Q z := hk.differentiableAt.fun_sub ((differentiableAt_const P).clm_comp hk.differentiableAt)
    have hT : DifferentiableAt ℂ (fun w => 1-Q w) z := (differentiableAt_const (1:H →L[ℂ] H)).fun_sub hQ
    let U := Units.oneSub (Q z) hq
    have hA : DifferentiableAt ℂ Ring.inverse (1-Q z) := by
      have h := (analyticAt_inverse (𝕜 := ℂ) U).differentiableAt
      rw [Units.val_oneSub] at h
      exact h
    exact hA.comp z hT
  have hD (z : ℂ) (hz : z ∈ ball z₀ r) : DifferentiableAt ℂ D z :=
    (differentiableAt_const (1:W →L[ℂ] W)).fun_sub
      (((differentiableAt_const p).clm_comp (hall z hz).2.differentiableAt).clm_comp
        ((hR z hz).clm_comp (differentiableAt_const J)))
  have hRa : AnalyticAt ℂ R z₀ :=
    (DifferentiableOn.analyticOnNhd (fun z hz => (hR z hz).differentiableWithinAt) isOpen_ball)
      z₀ (mem_ball_self hr)
  have hda : AnalyticAt ℂ d z₀ :=
    (DifferentiableOn.analyticOnNhd (fun z hz =>
      (continuum_finiteDet_differentiableAt D z (hD z hz)).differentiableWithinAt) isOpen_ball)
      z₀ (mem_ball_self hr)
  have hNa : AnalyticAt ℂ N z₀ := by
    apply (DifferentiableOn.analyticOnNhd (s := ball z₀ r) _ isOpen_ball) z₀ (mem_ball_self hr)
    intro z hz
    have h := ((hR z hz).clm_comp (differentiableAt_const J)).clm_comp
      ((continuumAdjugate_differentiableAt D z (hD z hz)).clm_comp
        (((differentiableAt_const p).clm_comp (hall z hz).2.differentiableAt).clm_comp (hR z hz)))
    exact h.differentiableWithinAt
  have hm : MeromorphicAt (fun z : ℂ => R z + (d z)⁻¹ • N z) z₀ :=
    hRa.meromorphicAt.fun_add (hda.meromorphicAt.fun_inv.fun_smul hNa.meromorphicAt)
  apply hm.congr
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,hnear] with z hz hi
  let U := Units.oneSub (Q z) hz
  have hU : (U : H →L[ℂ] H) = 1 - (K z-J.comp (p.comp (K z))) := by
    rw [Units.val_oneSub]
    congr 1
  have hschur := continuum_fredholm_schur (K z) J (p.comp (K z)) U hU
  have hRu : (↑U⁻¹ : H →L[ℂ] H) = R z := by
    rw [← Ring.inverse_unit U,Units.val_oneSub]
  have hDu : IsUnit (D z) := by
    rw [hRu] at hschur
    exact hschur.1 hi
  let V := hDu.unit
  have hV : (V : W →L[ℂ] W) = 1-(p.comp (K z)).comp ((↑U⁻¹ : H →L[ℂ] H).comp J) := by
    rw [hRu]
    rfl
  have hX := continuum_fredholm_inverse (K z) J (p.comp (K z)) U hU V hV
  have hVinv : (↑V⁻¹ : W →L[ℂ] W) = (d z)⁻¹ • continuumAdjugate (D z) := by
    rw [← Ring.inverse_unit V]
    exact continuum_inverse_eq_adjugate (D z) hDu
  rw [hRu,hVinv] at hX
  rw [hX]
  dsimp only [N]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp

end MolecularGround
