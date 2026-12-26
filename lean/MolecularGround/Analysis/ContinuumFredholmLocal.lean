module

public import MolecularGround.Analysis.ContinuumFredholmProjection
public import MolecularGround.Analysis.ContinuumFredholmReduction

/-! Local analytic finite-dimensional reduction of I−K. The scalar determinant
has exactly the noninvertibility set near a point where K is compact. -/

open Filter Topology Metric
open scoped BigOperators

@[expose] public noncomputable section

namespace MolecularGround

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem continuum_det_nonzero_isUnit [FiniteDimensional ℂ V] (T : V →L[ℂ] V) :
    IsUnit T ↔ LinearMap.det T.toLinearMap ≠ 0 := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · intro h hdet
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.1 hdet) (LinearMap.ker_eq_bot.2 h.1)
  · intro h
    have hu := (LinearMap.isUnit_iff_isUnit_det T.toLinearMap).2 (isUnit_iff_ne_zero.2 h)
    obtain ⟨G,hTG,hGT⟩ := isUnit_iff_exists.1 hu
    constructor
    · intro x y hxy
      have hx := congrArg (fun S : V →ₗ[ℂ] V => S x) hGT
      have hy := congrArg (fun S : V →ₗ[ℂ] V => S y) hGT
      change G (T x) = x at hx
      change G (T y) = y at hy
      rw [← hx, ← hy, hxy]
    · intro y
      refine ⟨G y, ?_⟩
      have hy := congrArg (fun S : V →ₗ[ℂ] V => S y) hTG
      exact hy

private theorem continuum_differentiableAt_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (z : ℂ) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).fun_mul (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem continuum_finiteDet_differentiableAt [FiniteDimensional ℂ V]
    (A : ℂ → V →L[ℂ] V) (z : ℂ) (hA : DifferentiableAt ℂ A z) :
    DifferentiableAt ℂ (fun w => LinearMap.det (A w).toLinearMap) z := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℂ V
  let b := Module.Free.chooseBasis ℂ V
  letI : Fintype ι := Fintype.ofFinite ι
  have hentry (i j : ι) : DifferentiableAt ℂ (fun w => LinearMap.toMatrix b b (A w).toLinearMap i j) z := by
    let C : V →L[ℂ] ℂ := (b.coord i).toContinuousLinearMap
    have h := hA.clm_apply (differentiableAt_const (b j))
    have h' := (differentiableAt_const C).clm_apply h
    convert h' using 1
    funext w
    simp [C,LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ hσ
  apply DifferentiableAt.fun_mul (differentiableAt_const _)
  exact continuum_differentiableAt_prod _ _ _ (fun i _ => hentry (σ i) i)

/-- Near z₀, any analytic family K with compact K(z₀) has a finite analytic
determinant whose nonzero locus is precisely the invertibility locus of I−K. -/
theorem continuum_local_analytic_fredholm_determinant (K : ℂ → H →L[ℂ] H) (z₀ : ℂ)
    (hK : AnalyticAt ℂ K z₀) (hc : IsCompactOperator (K z₀)) :
    ∃ d : ℂ → ℂ, AnalyticAt ℂ d z₀ ∧
      ∀ᶠ z in 𝓝 z₀, IsUnit (1-K z) ↔ d z ≠ 0 := by
  obtain ⟨P,⟨W,hW,hP⟩,_,happrox⟩ := continuum_compact_projection_approx (K z₀) hc (1/2) (by norm_num)
  letI : FiniteDimensional ℂ W := hW
  letI : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let p := P.codRestrict W hP
  let J := W.subtypeL
  let Q : ℂ → H →L[ℂ] H := fun z => K z-P.comp (K z)
  let R : ℂ → H →L[ℂ] H := fun z => Ring.inverse (1-Q z)
  let D : ℂ → W →L[ℂ] W := fun z => 1-(p.comp (K z)).comp ((R z).comp J)
  let d := fun z => LinearMap.det (D z).toLinearMap
  have hQ₀ : DifferentiableAt ℂ Q z₀ := hK.differentiableAt.fun_sub ((differentiableAt_const P).clm_comp hK.differentiableAt)
  have hsmall₀ : ‖Q z₀‖ < 1 := happrox.trans_lt (by norm_num)
  have hsmall : ∀ᶠ z in 𝓝 z₀, ‖Q z‖ < 1 :=
    hQ₀.continuousAt.norm.eventually_lt continuousAt_const hsmall₀
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.1 (hsmall.and hK.eventually_analyticAt)
  have hall : ∀ z ∈ ball z₀ r, ‖Q z‖ < 1 ∧ AnalyticAt ℂ K z := fun z hz => hball hz
  have hd : AnalyticAt ℂ d z₀ := by
    apply (DifferentiableOn.analyticOnNhd (s := ball z₀ r) _ isOpen_ball) z₀ (mem_ball_self hr)
    intro z hz
    obtain ⟨hq,hk⟩ := hall z hz
    have hQ : DifferentiableAt ℂ Q z := hk.differentiableAt.fun_sub ((differentiableAt_const P).clm_comp hk.differentiableAt)
    have hT : DifferentiableAt ℂ (fun w => 1-Q w) z := (differentiableAt_const (1:H →L[ℂ] H)).fun_sub hQ
    let U := Units.oneSub (Q z) hq
    have hR : DifferentiableAt ℂ R z := by
      have hA : DifferentiableAt ℂ Ring.inverse (1-Q z) := by
        have h := (analyticAt_inverse (𝕜 := ℂ) U).differentiableAt
        rw [Units.val_oneSub] at h
        exact h
      exact hA.comp z hT
    have hD : DifferentiableAt ℂ D z :=
      (differentiableAt_const (1:W →L[ℂ] W)).fun_sub
        (((differentiableAt_const p).clm_comp hk.differentiableAt).clm_comp
          (hR.clm_comp (differentiableAt_const J)))
    exact (continuum_finiteDet_differentiableAt D z hD).differentiableWithinAt
  refine ⟨d,hd,?_⟩
  filter_upwards [hsmall] with z hz
  let U := Units.oneSub (Q z) hz
  have hU : (U : H →L[ℂ] H) = 1 - (K z-J.comp (p.comp (K z))) := by
    rw [Units.val_oneSub]
    congr 1
  have hschur := continuum_fredholm_schur (K z) J (p.comp (K z)) U hU
  have hR : (↑U⁻¹ : H →L[ℂ] H) = R z := by
    rw [← Ring.inverse_unit U,Units.val_oneSub]
  change IsUnit (1-K z) ↔ LinearMap.det (D z).toLinearMap ≠ 0
  rw [← continuum_det_nonzero_isUnit]
  rw [hR] at hschur
  exact hschur


/-- The local analytic Fredholm alternative: singular everywhere locally, or
invertible on a deleted neighborhood. No unbounded operator spectral theory
is involved. -/
theorem continuum_local_analytic_fredholm_alternative (K : ℂ → H →L[ℂ] H) (z₀ : ℂ)
    (hK : AnalyticAt ℂ K z₀) (hc : IsCompactOperator (K z₀)) :
    (∀ᶠ z in 𝓝 z₀, ¬ IsUnit (1-K z)) ∨
      ∀ᶠ z in 𝓝[≠] z₀, IsUnit (1-K z) := by
  obtain ⟨d,hd,he⟩ := continuum_local_analytic_fredholm_determinant K z₀ hK hc
  rcases hd.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · left
    filter_upwards [he,hzero] with z hz hdz
    exact fun h => (hz.1 h) hdz
  · right
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,hne] with z hz hdz
    exact hz.2 hdz

end MolecularGround
