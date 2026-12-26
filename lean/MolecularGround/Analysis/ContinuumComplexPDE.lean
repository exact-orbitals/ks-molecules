module
public import MolecularGround.Analysis.ContinuumComplexLaplacian
public import MolecularGround.Analysis.ContinuumPlateauGluing
public import MolecularGround.Analysis.LocalSmoothEquation
open Metric Set Filter MeasureTheory
open scoped ContDiff Laplacian Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumComplexLaplacian_analytic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℂ ι → ℂ) (S : Set (EuclideanSpace ℂ ι))
    (hF : AnalyticOnNhd ℂ F S) :
    AnalyticOnNhd ℂ (continuumComplexLaplacian F) S := by
  intro z hz
  unfold continuumComplexLaplacian
  have h (i : ι) : AnalyticAt ℂ (fun x=>iteratedFDeriv ℂ 2 F x (fun _=>EuclideanSpace.single i (1:ℂ))) z := by
    let L := ContinuousMultilinearMap.apply ℂ (fun _ : Fin 2 => EuclideanSpace ℂ ι) ℂ
      (fun _ => EuclideanSpace.single i (1:ℂ))
    exact (L.analyticAt _).comp ((hF.iteratedFDeriv 2) z hz)
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp; exact analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).fun_add ih

theorem continuumHolomorphicPDE_of_weak_ball
    (u l : R3→ℂ) (W F : ContinuumComplexR3→ℂ)
    (y : R3) (r : ℝ) (hr : 0<r)
    (hu : MemLp u 2 (volume.restrict (ball y r)))
    (hl : MemLp l 2 (volume.restrict (ball y r)))
    (hW : AnalyticOnNhd ℂ W (ball (realEmbed y) r))
    (hF : AnalyticOnNhd ℂ F (ball (realEmbed y) r))
    (heq : EqOn l (fun x=>W (realEmbed x)*u x) (ball y r))
    (hw : HasWeakLaplacianIn (ball y r) u l)
    (hFa : ∀ᵐ x, x∈ball y r → u x=F (realEmbed x)) :
    EqOn (continuumComplexLaplacian F) (fun z=>W z*F z) (ball (realEmbed y) r) := by
  let V := ball y r
  let S := ball (realEmbed y) r
  have hWr : ContDiffOn ℝ ∞ (fun x=>W (realEmbed x)) V := by
    have h := (hW.contDiffOn isOpen_ball.uniqueDiffOn : ContDiffOn ℂ ∞ W S).restrict_scalars ℝ
    exact h.comp ((realEmbed : R3 →ₗᵢ[ℝ] ContinuumComplexR3).toContinuousLinearMap.contDiff.contDiffOn) (fun _ hx=>realEmbed_ball hx)
  obtain ⟨U,hU,hUa,hUpde⟩ := exists_classical_local_solution_ball hu hl hWr heq hw
  have hFc : ContinuousOn (fun x=>F (realEmbed x)) V :=
    hF.continuousOn.comp realEmbed.continuous.continuousOn (fun _ hx=>realEmbed_ball hx)
  have hUF : EqOn U (fun x=>F (realEmbed x)) V := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) (U:=V) _ isOpen_ball hU.continuousOn hFc
    apply (ae_restrict_iff' measurableSet_ball).2
    filter_upwards [hUa,hFa] with x hx hy hz
    rw [←hx hz,hy hz]
  have hLap (x : R3) (hx : x∈V) : continuumComplexLaplacian F (realEmbed x)=W (realEmbed x)*F (realEmbed x) := by
    have hx' : realEmbed x ∈ S := realEmbed_ball hx
    have h := continuumComplexLaplacian_scaled_real F S isOpen_ball hF 1 x (by simpa only [one_smul] using hx')
    simp only [one_smul,one_pow,one_mul] at h
    rw [←h]
    have he : (fun x=>F (realEmbed x))=ᶠ[𝓝 x] U := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      exact (hUF hz).symm
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,hUpde x hx,hUF hx]
  have hA := continuumComplexLaplacian_analytic F S hF
  have hB : AnalyticOnNhd ℂ (fun z=>W z*F z) S := fun z hz=>(hW z hz).mul (hF z hz)
  have hEq := continuumPlateau_overlap y y r r (fun x=>W (realEmbed x)*F (realEmbed x)) hA hB
    (Eventually.of_forall fun x hx=>(hLap x hx).symm) (Eventually.of_forall fun _ _=>rfl)
  intro z hz
  exact hEq ⟨hz,hz⟩

end MolecularGround
