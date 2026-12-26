module
public import MolecularGround.Analysis.LocalSobolevBootstrap
open Set Filter MeasureTheory
open scoped ContDiff Laplacian Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- A smooth local classical equation implies the compact-test weak equation
without any assumptions on the solution outside the open region. -/
theorem continuum_classical_weak {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set (EuclideanSpace ℝ ι)) (hΩ : IsOpen Ω) (u l : EuclideanSpace ℝ ι→ℂ)
    (hu : ContDiffOn ℝ ∞ u Ω) (hP : EqOn (Δ u) l Ω) : HasWeakLaplacianIn Ω u l := by
  intro η hη hs
  obtain ⟨ζ,hζ,hζΩ,_,V,hV,hKV,hζone⟩ := exists_cutoff_eq_one hΩ hη.compact.isCompact hs
  let v := fun x=>ζ x • u x
  have hv : IsTest v := hζ.smul_of_contDiffOn hΩ hζΩ hu
  have h := hv.hasH2Laplacian_of_compact.weak η hη
  have hleft : (∫ x, Δ η x • u x) = ∫ x, Δ η x • v x := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x∈tsupport η
    · simp [v,hζone x (hKV hx)]
    · have h0 : Δ η x=0 := by
        rw [laplacian_eq_sum_partialDeriv hη.smooth]
        exact Finset.sum_eq_zero fun i _ =>
          partialDeriv_eq_zero_of_notMem (isClosed_tsupport η)
            (partialDeriv_eq_zero_of_notMem (isClosed_tsupport η)
              (fun y hy=>image_eq_zero_of_notMem_tsupport hy) i) i x hx
      rw [h0,zero_smul,zero_smul]
  have hright : (∫ x, η x • Δ v x) = ∫ x, η x • l x := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x∈tsupport η
    · have he : v=ᶠ[𝓝 x] u := by
        filter_upwards [hV.mem_nhds (hKV hx)] with y hy
        simp [v,hζone y hy]
      rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,hP (hs hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [hleft,h,hright]

end MolecularGround
