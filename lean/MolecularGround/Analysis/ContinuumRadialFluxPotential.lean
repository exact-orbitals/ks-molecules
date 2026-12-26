module
public import MolecularGround.Analysis.ContinuumRadialFluxABD
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Laplacian Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRadialFluxP_deriv (u : R3 → ℂ) (V : R3 → ℝ) (U : Set R3) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (hV : ContDiffOn ℝ ∞ V U)
    (r d : ℝ) (hd : 0<d) (hR : 0<r-d)
    (hShell : ∀ t∈Icc (r-d) (r+d),∀ dir : ContinuumSphere,t • (dir:R3)∈U) :
    let w := continuumPhysicalRadialFluxData u V
    HasDerivAt w.P (2*continuumSpherePair (continuumEigenRadialFirst u r)
      (fun dir=>V (r • (dir:R3)) • continuumEigenRadialValue u r dir)+w.Q r) r := by
  intro w
  let W := continuumEigenRadialValue u
  let Y := continuumEigenRadialFirst u
  let T := fun (t : ℝ) (dir : ContinuumSphere)=>V (t • (dir:R3))
  let T' := fun (t : ℝ) (dir : ContinuumSphere)=>deriv (fun s : ℝ=>V (s • (dir:R3))) t
  let P := fun t dir=>T t dir • W t dir
  let P' := fun t dir=>T' t dir • W t dir + T t dir • Y t dir
  have hri : r∈Icc (r-d) (r+d) := by constructor <;> linarith
  have hW := continuumRadialValue_continuousOn u U hu.continuousOn r d hShell
  have hY := continuumRadialFirst_continuousOn u U hU hu r d hShell
  have hT : ContinuousOn (fun p : ℝ × ContinuumSphere=>T p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ) :=
    continuumSphereField_continuousOn V U hV.continuousOn r d hShell
  have hT' : ContinuousOn (fun p : ℝ × ContinuumSphere=>T' p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ) := by
    have hinv : ContinuousOn (fun p : ℝ × ContinuumSphere=>p.1⁻¹) (Icc (r-d) (r+d) ×ˢ univ) :=
      continuous_fst.continuousOn.inv₀ (fun p hp => (hR.trans_le hp.1.1).ne')
    have hE := continuumSphereField_continuousOn (radialEuler V) U (continuumEuler_smooth_local hU hV).continuousOn r d hShell
    apply (hinv.mul hE).congr
    intro p hp
    have hp' := hR.trans_le hp.1.1
    change T' p.1 p.2 = p.1⁻¹ * radialEuler V (p.1 • (p.2:R3))
    rw [continuumEuler_radial_deriv_local hU hV p.1 (p.2:R3) (hShell _ hp.1 _)]
    simp only [smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hp'.ne',one_mul]
    rfl
  have hP : ContinuousOn (fun p : ℝ × ContinuumSphere=>P p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ) := hT.smul hW
  have hP' : ContinuousOn (fun p : ℝ × ContinuumSphere=>P' p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ) :=
    (hT'.smul hW).add (hT.smul hY)
  have hWD : ∀ t∈Icc (r-d) (r+d),∀ dir,HasDerivAt (fun s=>W s dir) (Y t dir) t :=
    fun t ht dir=>continuumEigenRadial_hasDerivAt u U hU hu t dir (hShell t ht dir)
  have hTD : ∀ t∈Icc (r-d) (r+d),∀ dir,HasDerivAt (fun s=>T s dir) (T' t dir) t := by
    intro t ht dir
    have hline : ContDiffAt ℝ ∞ (fun s : ℝ=>V (s • (dir:R3))) t :=
      (hV.contDiffAt (hU.mem_nhds (hShell t ht dir))).comp t (contDiff_id.smul contDiff_const).contDiffAt
    exact (hline.differentiableAt (by simp)).hasDerivAt
  have hPD : ∀ t∈Icc (r-d) (r+d),∀ dir,HasDerivAt (fun s=>P s dir) (P' t dir) t := by
    intro t ht dir
    have h := (hTD t ht dir).smul (hWD t ht dir)
    change HasDerivAt (fun s=>P s dir) _ t at h
    convert h using 1
    unfold P'
    abel
  have hslice {G : Type} [TopologicalSpace G] (K : ℝ → ContinuumSphere → G)
      (hK : ContinuousOn (fun p : ℝ × ContinuumSphere=>K p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ)) : Continuous (K r) := by
    rw [←continuousOn_univ]
    exact hK.comp (continuous_const.prodMk continuous_id).continuousOn (fun dir _=>⟨hri,mem_univ _⟩)
  have hA : Continuous (W r) := hslice (G:=ℂ) W hW
  have hB : Continuous (Y r) := hslice (G:=ℂ) Y hY
  have hD : Continuous (T r) := hslice (G:=ℝ) T hT
  have hD' : Continuous (T' r) := hslice (G:=ℝ) T' hT'
  have h1 : Continuous (fun dir=>T' r dir • W r dir) := hD'.smul hA
  have h2 : Continuous (fun dir=>T r dir • Y r dir) := hD.smul hB
  have hPair : continuumSpherePair (W r) (fun dir=>T r dir • Y r dir)=continuumSpherePair (Y r) (P r) := by
    unfold continuumSpherePair P
    apply integral_congr_ae
    filter_upwards [] with dir
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm (W r dir) (Y r dir)]
  have h := continuumSpherePair_hasDerivAt W P Y P' r d hd hW hP hY hP' hWD hPD
  have hPe : continuumSpherePair (W r) (P' r)=w.Q r+continuumSpherePair (W r) (fun dir=>T r dir • Y r dir) :=
    continuumSpherePair_add_right (W r) (fun dir=>T' r dir • W r dir) (fun dir=>T r dir • Y r dir) hA h1 h2
  rw [hPe,hPair] at h
  change HasDerivAt w.P _ r at h
  exact h.congr_deriv (by ring)

end MolecularGround
