module
public import MolecularGround.Analysis.ContinuumEdgeTraceLinearity
open MeasureTheory Filter Set Metric
open scoped Laplacian
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumWeakLaplacian_sub_local (Ω : Set R3) (hΩ : MeasurableSet Ω)
    (u v W : R3→ℂ) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hWu : MemLp (fun x=>W x*u x) 2 (volume.restrict Ω))
    (hWv : MemLp (fun x=>W x*v x) 2 (volume.restrict Ω))
    (hw : HasWeakLaplacianIn Ω u (fun x=>W x*u x))
    (hw' : HasWeakLaplacianIn Ω v (fun x=>W x*v x)) :
    HasWeakLaplacianIn Ω (fun x=>u x-v x) (fun x=>W x*(u x-v x)) := by
  let l := Ω.indicator (fun x=>W x*u x)
  let l' := Ω.indicator (fun x=>W x*v x)
  have hl : MemLp l 2 volume := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hWu
  have hl' : MemLp l' 2 volume := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hWv
  have hw1 : HasWeakLaplacianIn Ω u l := hw.congr_on (fun _ _=>rfl) (fun x hx=>Set.indicator_of_mem hx _)
  have hw2 : HasWeakLaplacianIn Ω v l' := hw'.congr_on (fun _ _=>rfl) (fun x hx=>Set.indicator_of_mem hx _)
  have hsub : HasWeakLaplacianIn Ω (fun x=>u x-v x) (fun x=>l x-l' x) := by
    intro η hη hs
    simp only [smul_sub]
    rw [integral_sub (L2Limit.integrable_smul hη.laplacian.memLp hu) (L2Limit.integrable_smul hη.laplacian.memLp hv),
      integral_sub (L2Limit.integrable_smul hη.memLp hl) (L2Limit.integrable_smul hη.memLp hl'),
      hw1 η hη hs,hw2 η hη hs]
  apply hsub.congr_on (fun _ _=>rfl)
  intro x hx
  unfold l l'
  dsimp only
  rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,mul_sub]

end MolecularGround
