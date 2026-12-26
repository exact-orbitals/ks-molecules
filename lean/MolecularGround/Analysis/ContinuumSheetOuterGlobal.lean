module
public import MolecularGround.Analysis.ContinuumSheetOuterLocal
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumSheetGrowth (K C D e G r : ℝ) : ℝ :=
  let Z := 1+Real.sqrt r+Real.sqrt e*r
  4*C*Z^2*Real.exp (2*C*Real.pi*Z)*Real.sqrt (2*K*r)*D*G

theorem continuumSheetGrowth_compare (K C D e G ρ r : ℝ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (he : 0 ≤ e) (hG : 0 ≤ G)
    (hρ : 0 ≤ ρ) (hr : ρ/2 ≤ r) :
    let Z := 1+Real.sqrt ρ+Real.sqrt e*ρ
    C*Z^2*Real.exp (C*Real.pi*Z)*Real.sqrt (K*ρ)*D*G ≤ continuumSheetGrowth K C D e G r := by
  intro Z
  have hrp : 0 ≤ r := by linarith
  let X := 1+Real.sqrt r+Real.sqrt e*r
  have hX : 0 ≤ X := by unfold X;positivity
  have hZ : 0 ≤ Z := by unfold Z;positivity
  have hs : Real.sqrt ρ ≤ 2*Real.sqrt r := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by rw [mul_pow,Real.sq_sqrt hrp];nlinarith⟩
  have hZX : Z ≤ 2*X := by
    unfold Z X
    nlinarith only [hs,mul_le_mul_of_nonneg_left (show ρ ≤ 2*r by linarith) (Real.sqrt_nonneg e)]
  have hp : C*Z^2≤4*C*X^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ hZX 2) hC]
  have hExp : Real.exp (C*Real.pi*Z) ≤ Real.exp (2*C*Real.pi*X) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hZX (mul_nonneg hC Real.pi_pos.le)]
  have hMass : Real.sqrt (K*ρ) ≤ Real.sqrt (2*K*r) := Real.sqrt_le_sqrt (by
    nlinarith only [mul_le_mul_of_nonneg_left (show ρ≤2*r by linarith) hK])
  unfold continuumSheetGrowth
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul hp hExp (Real.exp_nonneg _) (by positivity)) hMass (Real.sqrt_nonneg _) (by positivity)) hD) hG

set_option maxHeartbeats 800000 in
theorem Molecule.ContinuumThresholdSheetData.ball_outer_global
    {mol : Molecule} {W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2} {R : ℝ}
    {hR : 1 ≤ R} {hQ : ∀ i,4*‖mol.position i‖+1 ≤ R}
    (P : mol.ContinuumThresholdSheetData W R hR hQ) (hLC : LocalCompactness)
    (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R) :
    ∃ K C D : ℝ, 1 < K ∧ 0 < C ∧ 0 < D ∧
    ∀ (p : Fin 4 → ContinuumSheetProfile R) (L : ℝ) (hFlat : ∀ j r,r < L → (p j).θ r=0)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R ≤ ‖x‖ → g x=0) (z : ℂ),
      z∈continuumSheetBallDomain p mol W (zero_lt_one.trans_le hR) hQ →
      Real.exp z.re ≤ P.κ → Real.exp z.re*(P.S₀*K^2*(Real.exp P.w)^2) ≤ P.ε₁ →
      -Real.pi-P.δ ≤ z.im → z.im ≤ Real.pi-12*P.η →
      ∀ᵐ x : R3, 2*K*R ≤ ‖x‖ →
        ‖continuumSheetBallValue p mol W (zero_lt_one.trans_le hR) hQ g L z x‖ ≤
         continuumSheetGrowth K C D (Real.exp z.re) ‖g‖ ‖x‖ := by
  obtain ⟨K,C,D,hK,hC,hD,hLocal⟩ := P.ball_outer_local hLC Cpot hCpot hW hWkin hN
  refine ⟨K,C,D,hK,hC,hD,?_⟩
  intro p L hFlat g hg z hz he hsmall hlo hhi
  let E := Real.exp z.re
  let A := Icc (2*K*R) L
  have hKp : 0 < K := zero_lt_one.trans hK
  have hA : IsCompact A := isCompact_Icc
  have hLoc (ρ : A) := hLocal p L hFlat g hg z hz he hsmall hlo hhi ρ.1
    (by have h := ρ.property.1; nlinarith only [mul_le_mul_of_nonneg_left hR (show 0≤2*K by positivity),h,hKp.le]) ρ.property.1
  choose l u hl hli hui hu hbound using hLoc
  let U := fun ρ : A=>Ioo (l ρ) (u ρ)
  have hCover : A⊆⋃ ρ,U ρ := by
    intro r hr
    exact mem_iUnion.mpr ⟨⟨r,hr⟩,⟨hli ⟨r,hr⟩,hui ⟨r,hr⟩⟩⟩
  obtain ⟨I,hI⟩ := hA.elim_finite_subcover U (fun _=>isOpen_Ioo) hCover
  have hAll := (I.eventually_all).2 (fun i _=>hbound i)
  have hOut := continuumSheetBallValue_outside p mol W (zero_lt_one.trans_le hR) hQ g L z hz
  filter_upwards [hAll,hOut] with x hx hOut hr
  by_cases hL : ‖x‖<L
  · have hrA : ‖x‖∈A := ⟨hr,hL.le⟩
    obtain ⟨ρ,hρ⟩ := mem_iUnion.mp (hI hrA)
    obtain ⟨hρI,hrU⟩ := mem_iUnion.mp hρ
    have hr' : ‖x‖∈Ioc (l ρ) (u ρ) := ⟨hrU.1,hrU.2.le⟩
    have hρp : 0≤(ρ:ℝ) := (by positivity : 0≤2*K*R).trans ρ.property.1
    exact (hx ρ hρI hr' hL).trans (continuumSheetGrowth_compare K C D E ‖g‖ ρ ‖x‖ hKp.le hC.le hD.le
      (Real.exp_nonneg _) (norm_nonneg _) hρp ((hl ρ).trans hrU.1.le))
  · rw [hOut (le_of_not_gt hL),norm_zero]
    unfold continuumSheetGrowth
    positivity

end MolecularGround
