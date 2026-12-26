module
public import MolecularGround.Analysis.ContinuumSheetProfile
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumSheetExp_decompose (z : ℂ) :
    Complex.exp z=(Real.exp z.re:ℂ)*Complex.exp ((z.im:ℂ)*Complex.I) := by
  rw [Complex.ofReal_exp,←Complex.exp_add,Complex.re_add_im]

def ContinuumSheetProfile.valid {R : ℝ} (p : ContinuumSheetProfile R) (mol : Molecule)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (hR : 0 < R)
    (hQ : ∀ i,4*‖mol.position i‖+1 ≤ R) (z : ℂ) : Prop :=
  0 < 2*p.a+z.im ∧ 2*p.a+z.im < Real.pi ∧ IsUnit (p.operator mol W hR hQ (Complex.exp z))

theorem ContinuumSheetProfile.valid_open {R : ℝ} (p : ContinuumSheetProfile R) (mol : Molecule)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (hR : 0 < R)
    (hQ : ∀ i,4*‖mol.position i‖+1 ≤ R) :
    IsOpen {z | p.valid mol W hR hQ z} := by
  have hC : Continuous (fun z : ℂ=>2*p.a+z.im) := continuous_const.add Complex.continuous_im
  have hCont : Continuous (p.operator mol W hR hQ) :=
    continuous_iff_continuousAt.mpr (fun z=>(p.operator_analytic mol W hR hQ z).continuousAt)
  exact (isOpen_lt continuous_const hC).inter ((isOpen_lt hC continuous_const).inter
    (Units.isOpen.preimage (hCont.comp Complex.continuous_exp)))

theorem continuumBallMultiplier_congr_region (L : ℝ) (u v : ContinuumL2)
    (h : ∀ᵐ x : R3, ‖x‖ < L → u x=v x) :
    continuumBallMultiplier L u=continuumBallMultiplier L v := by
  apply Lp.ext
  filter_upwards [h,continuumBoundedMultiplier_ae (continuumBallIndicator L) 1 (by norm_num)
      (continuumBallIndicator_measurable L) (continuumBallIndicator_bound L) u,
    continuumBoundedMultiplier_ae (continuumBallIndicator L) 1 (by norm_num)
      (continuumBallIndicator_measurable L) (continuumBallIndicator_bound L) v] with x hx hu hv
  change (continuumBallMultiplier L u) x=continuumBallIndicator L x*u x at hu
  change (continuumBallMultiplier L v) x=continuumBallIndicator L x*v x at hv
  rw [hu,hv]
  by_cases hr : ‖x‖ < L
  · rw [hx hr]
  · have hn : x∉ball (0:R3) L := by simpa [mem_ball,dist_zero_right] using hr
    simp [continuumBallIndicator,hn]

theorem ContinuumSheetProfile.compare_log_ball {R : ℝ} (p q : ContinuumSheetProfile R)
    (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hR : 0 < R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R < ‖x‖ → g x=0) (z : ℂ) (L : ℝ)
    (hFlat : ∀ r < L,p.θ r=q.θ r) :
    let hQ : ∀ i,4*‖mol.position i‖+1 ≤ R := fun i=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
    p.valid mol W hR hQ z → (0 < 2*q.a+z.im) → (2*q.a+z.im < Real.pi) →
    q.valid mol W hR hQ z ∧
      continuumBallMultiplier L (p.solution mol W hR hQ g (Complex.exp z)) =
      continuumBallMultiplier L (q.solution mol W hR hQ g (Complex.exp z)) := by
  intro hQ hp hq hq'
  obtain ⟨hp₀,hp₁,hpu⟩ := hp
  rw [continuumSheetExp_decompose] at hpu
  obtain ⟨hqu,hEq⟩ := p.compare q mol hLC W Cpot hCpot hW hWkin hR hN (Real.exp z.re) z.im
    (Real.exp_pos _) hp₀ hp₁ hq hq' g hg hpu
  rw [←continuumSheetExp_decompose] at hqu hEq
  refine ⟨⟨hq,hq',hqu⟩,?_⟩
  apply continuumBallMultiplier_congr_region
  filter_upwards [hEq] with x hx hr
  exact hx (hFlat ‖x‖ hr)

def continuumSheetBallDomain {R : ℝ} {ι : Type*} (p : ι → ContinuumSheetProfile R)
    (mol : Molecule) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (hR : 0 < R)
    (hQ : ∀ i,4*‖mol.position i‖+1 ≤ R) : Set ℂ := {z | ∃ j,(p j).valid mol W hR hQ z}

theorem continuumSheetBallDomain_open {R : ℝ} {ι : Type*} (p : ι → ContinuumSheetProfile R)
    (mol : Molecule) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (hR : 0 < R)
    (hQ : ∀ i,4*‖mol.position i‖+1 ≤ R) :
    IsOpen (continuumSheetBallDomain p mol W hR hQ) := by
  have he : continuumSheetBallDomain p mol W hR hQ=⋃ j,{z | (p j).valid mol W hR hQ z} := by ext z; simp [continuumSheetBallDomain]
  rw [he]
  exact isOpen_iUnion (fun j=>(p j).valid_open mol W hR hQ)

def continuumSheetBallValue {R : ℝ} {ι : Type*} (p : ι → ContinuumSheetProfile R)
    (mol : Molecule) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (hR : 0 < R)
    (hQ : ∀ i,4*‖mol.position i‖+1 ≤ R) (g : ContinuumL2) (L : ℝ) (z : ℂ) : ContinuumL2 := by
  classical
  exact if h : ∃ j,(p j).valid mol W hR hQ z then
    continuumBallMultiplier L ((p (Classical.choose h)).solution mol W hR hQ g (Complex.exp z))
    else 0

theorem continuumSheetBallValue_eq {R : ℝ} {ι : Type*} (p : ι → ContinuumSheetProfile R)
    (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hR : 0 < R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R < ‖x‖ → g x=0) (L : ℝ)
    (hFlat : ∀ j r, r < L → (p j).θ r=0) (z : ℂ) (j : ι) :
    let hQ : ∀ i,4*‖mol.position i‖+1 ≤ R := fun i=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
    (p j).valid mol W hR hQ z →
    continuumSheetBallValue p mol W hR hQ g L z =
      continuumBallMultiplier L ((p j).solution mol W hR hQ g (Complex.exp z)) := by
  intro hQ hj
  classical
  have h : ∃ k,(p k).valid mol W hR hQ z := ⟨j,hj⟩
  unfold continuumSheetBallValue
  rw [dif_pos h]
  have hk := Classical.choose_spec h
  exact ((p (Classical.choose h)).compare_log_ball (p j) mol hLC W Cpot hCpot hW hWkin hR hN g hg z L
    (fun r hr=> (hFlat _ r hr).trans (hFlat _ r hr).symm) hk hj.1 hj.2.1).2

theorem continuumSheetBallValue_analytic {R : ℝ} {ι : Type*} (p : ι → ContinuumSheetProfile R)
    (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hR : 0 < R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R < ‖x‖ → g x=0) (L : ℝ)
    (hFlat : ∀ j r,r < L → (p j).θ r=0) :
    let hQ : ∀ i,4*‖mol.position i‖+1 ≤ R := fun i=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
    AnalyticOnNhd ℂ (continuumSheetBallValue p mol W hR hQ g L) (continuumSheetBallDomain p mol W hR hQ) := by
  intro hQ
  apply DifferentiableOn.analyticOnNhd _ (continuumSheetBallDomain_open p mol W hR hQ)
  intro z hz
  obtain ⟨j,hj⟩ := hz
  have hOpen := (p j).valid_open mol W hR hQ
  have hEq : (fun w=>continuumBallMultiplier L ((p j).solution mol W hR hQ g (Complex.exp w))) =ᶠ[𝓝 z]
      continuumSheetBallValue p mol W hR hQ g L := by
    filter_upwards [hOpen.mem_nhds hj] with w hw
    exact (continuumSheetBallValue_eq p mol hLC W Cpot hCpot hW hWkin hR hN g hg L hFlat w j hw).symm
  have hD : DifferentiableAt ℂ (fun w=>continuumBallMultiplier L ((p j).solution mol W hR hQ g (Complex.exp w))) z :=
    (continuumBallMultiplier L).differentiableAt.comp z (((p j).solution_analytic mol W hR hQ g (Complex.exp z) hj.2.2).differentiableAt.comp z Complex.differentiableAt_exp)
  exact (hD.congr_of_eventuallyEq hEq.symm).differentiableWithinAt

end MolecularGround
