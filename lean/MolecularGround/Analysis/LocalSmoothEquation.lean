module

public import MolecularGround.Analysis.LocalSobolevBootstrap
public import MolecularGround.Analysis.SobolevSmoothRepresentative
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Classical regularity of local weak equations

The smooth representatives of interior cutoffs agree on overlaps and therefore give a smooth
representative on the original ball. The distributional equation then holds pointwise there.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : Set (EuclideanSpace ℝ ι)} {u l W : EuclideanSpace ℝ ι → ℂ}

/-- Genuine smooth local representative of the distributional L² solution.
No regularity of the solution has been assumed. -/
theorem exists_local_smooth_solution (hu : MemLp u 2 volume) (huc : HasCompactSupport u)
    (hl : MemLp l 2 volume) {z : EuclideanSpace ℝ ι} {s : ℝ}
    (hW : ContDiffOn ℝ ∞ W (ball z s))
    (heq : Set.EqOn l (fun x => W x * u x) (ball z s))
    (hw : HasWeakLaplacianIn (ball z s) u l) :
    ∃ U : EuclideanSpace ℝ ι → ℂ, ContDiffOn ℝ ∞ U (ball z s) ∧
      ∀ᵐ x, x ∈ ball z s → u x = U x := by
  refine exists_contDiffOn_of_local fun x hx => ?_
  obtain ⟨a,ha,has,-,V,hV,hsub,haV⟩ :=
    exists_cutoff_eq_one isOpen_ball isCompact_singleton (Set.singleton_subset_iff.2 hx)
  obtain ⟨G,hG,hGae⟩ := exists_smooth_of_all_sobolev_orders ha.compact.smul_right
    (fun k => local_sobolev_orders hu huc hl hW heq hw k a ha has)
  refine ⟨V,hV,hsub (Set.mem_singleton x),G,hG,?_⟩
  filter_upwards [hGae] with y hy hyV
  change G y = a y • u y at hy
  rw [haV y hyV,one_smul] at hy
  exact hy.symm

/-- The smooth representative satisfies the classical equation at every point of the ball. -/
theorem exists_classical_local_solution (hu : MemLp u 2 volume) (huc : HasCompactSupport u)
    (hl : MemLp l 2 volume) {z : EuclideanSpace ℝ ι} {s : ℝ}
    (hW : ContDiffOn ℝ ∞ W (ball z s))
    (heq : Set.EqOn l (fun x => W x * u x) (ball z s))
    (hw : HasWeakLaplacianIn (ball z s) u l) :
    ∃ U : EuclideanSpace ℝ ι → ℂ, ContDiffOn ℝ ∞ U (ball z s) ∧
      (∀ᵐ x, x ∈ ball z s → u x = U x) ∧ ∀ x ∈ ball z s, Δ U x = W x * U x := by
  obtain ⟨U,hU,hUae⟩ := exists_local_smooth_solution hu huc hl hW heq hw
  refine ⟨U,hU,hUae,fun x hx => ?_⟩
  obtain ⟨a,ha,has,-,V,hV,hsub,haV⟩ :=
    exists_cutoff_eq_one isOpen_ball isCompact_singleton (Set.singleton_subset_iff.2 hx)
  let G := fun y => a y • U y
  let C := fun y => a y • W y
  have hG : IsTest G := ha.smul_of_contDiffOn isOpen_ball has hU
  have hC : IsTest C := ha.smul_of_contDiffOn isOpen_ball has hW
  let O := V ∩ ball z s
  have hO : IsOpen O := hV.inter isOpen_ball
  have hxO : x ∈ O := ⟨hsub (Set.mem_singleton x),hx⟩
  let F := fun y => Δ G y - C y * G y
  have hCG : IsTest (fun y => C y * G y) := ⟨hC.smooth.mul hG.smooth,hC.compact.mul_right⟩
  have hF : IsTest F := ⟨hG.laplacian.smooth.sub hCG.smooth,hG.laplacian.compact.sub hCG.compact⟩
  have hFae : ∀ᵐ y, y ∈ O → F y = 0 := by
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hF.memLp.locallyIntegrable
        (by norm_num)).locallyIntegrableOn _) fun η hηs hηc hηO => ?_
    have hη : IsTest η := ⟨hηs,hηc⟩
    have h1 : (∫ y, Δ η y • G y) = ∫ y, Δ η y • u y := by
      apply integral_congr_ae
      filter_upwards [hUae] with y hy
      change Δ η y • G y = Δ η y • u y
      by_cases hys : y ∈ tsupport η
      · obtain ⟨hyV,hyB⟩ := hηO hys
        simp [G,haV y hyV,← hy hyB]
      · rw [laplacian_eq_zero_of_notMem_tsupport hys, zero_smul, zero_smul]
    have h2 : (∫ y, η y • (C y*G y)) = ∫ y, η y • l y := by
      apply integral_congr_ae
      filter_upwards [hUae] with y hy
      change η y • (C y*G y) = η y • l y
      by_cases hys : y ∈ tsupport η
      · obtain ⟨hyV,hyB⟩ := hηO hys
        rw [heq hyB]
        simp [C,G,haV y hyV,← hy hyB]
      · simp [image_eq_zero_of_notMem_tsupport hys]
    have h3 := hG.hasH2Laplacian_of_compact.weak η hη
    have h4 := hw η hη (hηO.trans Set.inter_subset_right)
    change (∫ y, η y • (Δ G y-C y*G y)) = 0
    simp only [smul_sub]
    rw [integral_sub (hη.integrable_smul hG.laplacian.memLp) (hη.integrable_smul hCG.memLp),
      ← h3, h1, h4, h2, sub_self]
  have hF0 : F x = 0 := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (U := O)
      ((ae_restrict_iff' hO.measurableSet).2 hFae) hO
      hF.smooth.continuous.continuousOn continuousOn_const hxO
  have heG : G =ᶠ[𝓝 x] U := by
    filter_upwards [hV.mem_nhds hxO.1] with y hy using by simp [G,haV y hy]
  have hΔ : Δ G x = Δ U x := (InnerProductSpace.laplacian_congr_nhds heG).eq_of_nhds
  change Δ G x-C x*G x = 0 at hF0
  rw [hΔ,sub_eq_zero] at hF0
  simpa [C,G,haV x hxO.1] using hF0

/-- The purely local L² version, using zero extensions only as an intermediate construction. -/
theorem exists_classical_local_solution_ball {z : EuclideanSpace ℝ ι} {s : ℝ}
    (hu : MemLp u 2 (volume.restrict (ball z s)))
    (hl : MemLp l 2 (volume.restrict (ball z s)))
    (hW : ContDiffOn ℝ ∞ W (ball z s))
    (heq : Set.EqOn l (fun x => W x * u x) (ball z s))
    (hw : HasWeakLaplacianIn (ball z s) u l) :
    ∃ U : EuclideanSpace ℝ ι → ℂ, ContDiffOn ℝ ∞ U (ball z s) ∧
      (∀ᵐ x, x ∈ ball z s → u x = U x) ∧ ∀ x ∈ ball z s, Δ U x = W x * U x := by
  let u0 := (ball z s).indicator u
  let l0 := (ball z s).indicator l
  have hu0 : MemLp u0 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hu
  have hl0 : MemLp l0 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hl
  have huc : HasCompactSupport u0 := by
    refine HasCompactSupport.intro (isCompact_closedBall z s) fun x hx => ?_
    exact Set.indicator_of_notMem (fun h => hx (ball_subset_closedBall h)) _
  have huEq : Set.EqOn u0 u (ball z s) := fun _ hx => Set.indicator_of_mem hx _
  have hlEq : Set.EqOn l0 l (ball z s) := fun _ hx => Set.indicator_of_mem hx _
  have heq0 : Set.EqOn l0 (fun x => W x * u0 x) (ball z s) := by
    intro y hy
    change l0 y = W y * u0 y
    rw [hlEq hy,huEq hy]
    exact heq hy
  obtain ⟨U,hU,hUae,hUpde⟩ := exists_classical_local_solution hu0 huc hl0 hW heq0
    (hw.congr_on huEq hlEq)
  exact ⟨U,hU,hUae.mono fun x hx hx' => (huEq hx').symm.trans (hx hx'),hUpde⟩

end MolecularGround
