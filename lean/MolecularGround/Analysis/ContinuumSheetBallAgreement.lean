module
public import MolecularGround.Analysis.ContinuumSheetGridProfiles
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumBallMultiplier_value_ae (L : ℝ) (v : ContinuumL2) :
    (continuumBallMultiplier L v : R3→ℂ)=ᵐ[volume] fun x=>if ‖x‖<L then v x else 0 := by
  filter_upwards [continuumBoundedMultiplier_ae (continuumBallIndicator L) 1 (by norm_num)
        (continuumBallIndicator_measurable L) (continuumBallIndicator_bound L) v] with x hx
  change (continuumBallMultiplier L v) x=continuumBallIndicator L x*v x at hx
  rw [hx]
  by_cases hr : ‖x‖<L
  · have h : x∈ball (0:R3) L := by simpa [mem_ball,dist_zero_right] using hr
    simp [continuumBallIndicator,h,hr]
  · have h : x∉ball (0:R3) L := by simpa [mem_ball,dist_zero_right] using hr
    simp [continuumBallIndicator,h,hr]

theorem continuumSheetBallValue_outside {R : ℝ} {ι : Type*} (p : ι → ContinuumSheetProfile R)
    (mol : Molecule) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (hR : 0 < R)
    (hQ : ∀ i,4*‖mol.position i‖+1≤R) (g : ContinuumL2) (L : ℝ) (z : ℂ)
    (hz : z∈continuumSheetBallDomain p mol W hR hQ) :
    ∀ᵐ x : R3,L≤‖x‖ → continuumSheetBallValue p mol W hR hQ g L z x=0 := by
  classical
  have h : ∃ j,(p j).valid mol W hR hQ z := hz
  unfold continuumSheetBallValue
  rw [dif_pos h]
  filter_upwards [continuumBallMultiplier_value_ae L ((p (Classical.choose h)).solution mol W hR hQ g (Complex.exp z))] with x hx hr
  rw [hx,if_neg (not_lt_of_ge hr)]

theorem continuumSheetBallValue_agrees {R : ℝ} {ι : Type*} (p : ι → ContinuumSheetProfile R)
    (q : ContinuumSheetProfile R) (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hR : 0 < R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R < ‖x‖ → g x=0) (L : ℝ)
    (hFlat : ∀ j r,r<L → (p j).θ r=0) (z : ℂ)
    (hq₀ : 0 < 2*q.a+z.im) (hq₁ : 2*q.a+z.im < Real.pi) :
    let hQ : ∀ i,4*‖mol.position i‖+1≤R := fun i=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
    z∈continuumSheetBallDomain p mol W hR hQ →
    q.valid mol W hR hQ z ∧
    ∀ᵐ x : R3, ‖x‖<L → q.θ ‖x‖=0 →
      continuumSheetBallValue p mol W hR hQ g L z x=q.solution mol W hR hQ g (Complex.exp z) x := by
  intro hQ hz
  classical
  have h : ∃ j,(p j).valid mol W hR hQ z := hz
  let j := Classical.choose h
  have hj : (p j).valid mol W hR hQ z := Classical.choose_spec h
  have hpu := hj.2.2
  rw [continuumSheetExp_decompose] at hpu
  obtain ⟨hU,hEq⟩ := (p j).compare q mol hLC W Cpot hCpot hW hWkin hR hN (Real.exp z.re) z.im
    (Real.exp_pos _) hj.1 hj.2.1 hq₀ hq₁ g hg hpu
  rw [←continuumSheetExp_decompose] at hU hEq
  refine ⟨⟨hq₀,hq₁,hU⟩,?_⟩
  unfold continuumSheetBallValue
  rw [dif_pos h]
  filter_upwards [hEq,continuumBallMultiplier_value_ae L ((p j).solution mol W hR hQ g (Complex.exp z))] with x hx hv hr hθ
  change (continuumBallMultiplier L ((p j).solution mol W hR hQ g (Complex.exp z))) x=_
  rw [hv,if_pos hr,hx ((hFlat j ‖x‖ hr).trans hθ.symm)]

theorem continuumSheetBallValue_nested {R : ℝ} {ι κ : Type*} (p : ι → ContinuumSheetProfile R)
    (q : κ → ContinuumSheetProfile R) (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hR : 0 < R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R < ‖x‖ → g x=0) (L M : ℝ) (hLM : L≤M)
    (hFlat₀ : ∀ j r,r<L → (p j).θ r=0) (hFlat₁ : ∀ j r,r<M → (q j).θ r=0) (z : ℂ) :
    let hQ : ∀ i,4*‖mol.position i‖+1≤R := fun i=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
    z∈continuumSheetBallDomain p mol W hR hQ →
    z∈continuumSheetBallDomain q mol W hR hQ →
    continuumBallMultiplier L (continuumSheetBallValue q mol W hR hQ g M z)=
      continuumSheetBallValue p mol W hR hQ g L z := by
  intro hQ hp hq
  obtain ⟨j,hj⟩ := hq
  have hEq := continuumSheetBallValue_eq q mol hLC W Cpot hCpot hW hWkin hR hN g hg M hFlat₁ z j hj
  have hAgree := (continuumSheetBallValue_agrees p (q j) mol hLC W Cpot hCpot hW hWkin hR hN g hg L hFlat₀ z hj.1 hj.2.1 hp).2
  rw [hEq]
  apply Lp.ext
  filter_upwards [hAgree,continuumBallMultiplier_value_ae M ((q j).solution mol W hR hQ g (Complex.exp z)),
    continuumBallMultiplier_value_ae L (continuumBallMultiplier M ((q j).solution mol W hR hQ g (Complex.exp z))),
    continuumSheetBallValue_outside p mol W hR hQ g L z hp] with x hA hM hL hOut
  rw [hL]
  by_cases hr : ‖x‖<L
  · have hrM := hr.trans_le hLM
    rw [if_pos hr,hM,if_pos hrM]
    exact (hA hr (hFlat₁ j _ hrM)).symm
  · rw [if_neg hr,hOut (le_of_not_gt hr)]

end MolecularGround
