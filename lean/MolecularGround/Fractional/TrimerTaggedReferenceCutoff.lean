module

public import MolecularGround.Fractional.TrimerMatchingVector
public import MolecularGround.Analysis.Cutoffs

/-! On any compact tag set avoiding the nuclei, the exterior vector
reference has an exact compact H² extension. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- A locally smooth reference can be cut off while preserving both its
values and its Laplacian on an entire compact comparison region. -/
theorem compactReference_extension {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K Ω : Set R3} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {f : R3 → H} (hf : ∀ x ∈ Ω, ContDiffAt ℝ ∞ f x) :
    ∃ F : R3 → H, IsTest F ∧ EqOn F f K ∧ EqOn (Δ F) (Δ f) K := by
  obtain ⟨ζ, hζ, hζΩ, -, V, hV, hKV, hOne⟩ := exists_cutoff_eq_one hΩ hK hKΩ
  let F := fun x => ζ x • f x
  have hsupport : tsupport F ⊆ tsupport ζ := by
    refine closure_mono ?_
    intro x hF
    by_contra hn
    exact hF (by simp [F, Function.notMem_support.mp hn])
  have hFs : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ Ω
    · exact hζ.smooth.contDiffAt.smul (hf x hx)
    · refine (contDiffAt_const (c := (0 : H))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds (fun hz => hx (hζΩ hz))]
        with y hy
      simp [F, show ζ y = 0 from image_eq_zero_of_notMem_tsupport hy]
  have hEq (x : R3) (hx : x ∈ K) : F =ᶠ[𝓝 x] f := by
    filter_upwards [hV.mem_nhds (hKV hx)] with y hy
    simp only [F,hOne y hy, one_smul]
  exact ⟨F, ⟨hFs, hζ.compact.isCompact.of_isClosed_subset (isClosed_tsupport F) hsupport⟩,
    fun x hx => (hEq x hx).eq_of_nhds,
    fun x hx => (InnerProductSpace.laplacian_congr_nhds (hEq x hx)).eq_of_nhds⟩

end MolecularGround.Fractional.ReciprocalCrossing

namespace MolecularGround.Fractional.Trimer.AtomicTrial

open ReciprocalCrossing

variable {D R B : ℝ} (T : AtomicTrial R B) (g : EquilateralTrimer D)
  (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)

private theorem radialSiteWeight_smooth {κ p : ℝ} {s x : R3} (hx : x ≠ s) :
    ContDiffAt ℝ ∞ (fun y : R3 => radialSiteWeight κ p ‖y-s‖) x := by
  let r := fun y : R3 => ‖y-s‖
  have hr₀ : 0 < r x := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hr : ContDiffAt ℝ ∞ r x :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)
  have hn := continuousAt_const.eventually_lt hr.continuousAt hr₀
  refine (((contDiffAt_const.mul hr).add (contDiffAt_const.mul (hr.log hr₀.ne'))).exp
    (f := fun y => -κ * r y + p * Real.log (r y))).congr_of_eventuallyEq ?_
  filter_upwards [hn] with y hy
  exact radialSiteWeight_eq_carrier hy

/-- The matching vector has one compact smooth extension agreeing with its
tagged Laplacian at every point of the comparison region. -/
theorem matchingVector_compactExtension {K : Set R3} (hK : IsCompact K)
    (hPos : ∀ x ∈ K, 0 < siteDistance g x) (κ : ℝ) :
    ∃ F : R3 → TaggedSpace 2, IsTest F ∧ EqOn F (T.matchingVector g v hv κ) K ∧
      EqOn (Δ F) (Δ (T.matchingVector g v hv κ)) K := by
  let Ω : Set R3 := {x | 0 < siteDistance g x}
  refine compactReference_extension hK (isOpen_lt continuous_const (siteDistance_continuous g))
    hPos fun x (hx : x ∈ Ω) => ?_
  unfold matchingVector
  apply ContDiffAt.sum
  intro i _
  have hi : 0 < ‖x-g.position i‖ := hx.trans_le (siteDistance_le g x i)
  have h := radialSiteWeight_smooth (κ := κ) (p := κ⁻¹ - 1)
    (sub_ne_zero.mp (norm_pos_iff.mp hi))
  simp only [shiftedSite, dist_eq_norm_sub]
  exact (h.div_const _).smul contDiffAt_const

end MolecularGround.Fractional.Trimer.AtomicTrial
