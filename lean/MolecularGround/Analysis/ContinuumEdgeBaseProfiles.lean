module
public import MolecularGround.Analysis.ContinuumEdgeBallLocal
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1200000 in
theorem Molecule.continuumEdge_base_profiles (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (R : ℝ) (hR : 1≤R) (hQ : ∀ i,4*‖mol.position i‖+1≤ R)
    (P : mol.ContinuumThresholdSheetData W R hR hQ)
    (e S a C : ℝ) (_he : 0<e) (hS : P.S₀≤ S)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R≤‖x‖ → g x=0) :
    let η := P.η
    let δ := P.δ
    let θ := continuumFixedThresholdAngle R η
    let θ' := continuumTurningAngle R η S P.w (Real.pi/2+δ)
    let E := (e:ℂ)*Complex.exp (((Real.pi-δ:ℝ):ℂ)*Complex.I)
    mol.EdgeLocalBound W R hR hQ θ θ' E S a C →
    ∃ p q : ContinuumSheetProfile R,
      p.θ=θ ∧ q.θ=θ' ∧ p.a=4*η ∧ q.a=Real.pi/2+δ ∧
      IsUnit (p.operator mol W (zero_lt_one.trans_le hR) hQ E) ∧
      IsUnit (q.operator mol W (zero_lt_one.trans_le hR) hQ E) ∧
      let U := fun p : ContinuumSheetProfile R=>p.solution mol W (zero_lt_one.trans_le hR) hQ g E
      ∀ r : ℝ,0≤r → 8*r≤ S →
        l2NormOn (ball 0 r) (fun x=>U p x-U q x)≤C*(1+S)^2*Real.exp (-a*Real.sqrt (S/2)/2)*‖g‖ := by
  intro η δ θ θ' E hEdge
  obtain ⟨hθ,hτ,hθ',hτ',hA,hB,hBound⟩ := hEdge
  have hη : 0<η := P.hη
  have hδ := P.hδ
  have hδ' := P.hδ'
  have hη4 : 4*η≤Real.pi/2+δ := by linarith [Real.pi_pos]
  have hα : 0≤4*η := by positivity
  have hα' : 4*η<Real.pi := by linarith
  have hRange : ∀ r,0≤θ r ∧ θ r≤4*η := continuumFixedRamp_range_pos hα
  have hleft : ∀ r≤R,θ r=0 := fun r hr=>continuumFixedRamp_left (by linarith) hr
  have hright : ∀ r≥2*R,θ r=4*η := fun r hr=>continuumFixedRamp_right (by linarith) hr
  obtain ⟨hθ₁,hτ₁,hRange',hleft',hCommon,hTail,hEst⟩ := P.turn (Real.pi/2+δ) S hη4 le_rfl hS
  let p : ContinuumSheetProfile R :=
    ⟨θ,2*R,4*η,4*η,1,by linarith,hα,hα',hα,by norm_num,hθ,hRange,
      fun r=>by rw [abs_of_nonneg (hRange r).1];exact (hRange r).2,hτ,hleft,hright⟩
  let q : ContinuumSheetProfile R :=
    ⟨θ',S*Real.exp P.w,Real.pi/2+δ,Real.pi/2+δ,1,
      by have hSpos : 0≤S := by linarith [P.hL,P.hS₀]
         exact (by linarith [P.hL,P.hS₀] : R≤ S).trans (le_mul_of_one_le_right hSpos (Real.one_le_exp_iff.mpr P.hw.le)),
      by linarith [Real.pi_pos],by linarith,by linarith [Real.pi_pos],by norm_num,hθ',hRange',
      fun r=>by rw [abs_of_nonneg (hRange' r).1];exact (hRange' r).2,hτ',hleft',hTail⟩
  refine ⟨p,q,rfl,rfl,rfl,rfl,hA,hB,?_⟩
  intro U r hr hrS
  let A := p.operator mol W (zero_lt_one.trans_le hR) hQ E
  let B := q.operator mol W (zero_lt_one.trans_le hR) hQ E
  let v := Ring.inverse A ((continuumPhysicalH1Jet none).adjoint g)
  let v' := Ring.inverse B ((continuumPhysicalH1Jet none).adjoint g)
  let g' : R3→ℂ := (ball (0:R3) R).indicator g
  have hg' : MemLp g' 2 volume := (Lp.memLp g).indicator measurableSet_ball.nullMeasurableSet
  have hge : g'=ᵐ[volume] g := by
    filter_upwards [hg] with x hx
    unfold g'
    by_cases h : x∈ball (0:R3) R
    · simp [h]
    · simp [h,hx (by simpa [mem_ball,dist_zero_right,not_lt] using h)]
  have hgLp : hg'.toLp g'=g := by apply Lp.ext;exact hg'.coeFn_toLp.trans hge
  have hg0 (x : R3) (hx : x∉ball (0:R3) R) : g' x=0 := indicator_of_notMem hx _
  have hSource (p : ContinuumSheetProfile R) : (g : R3→ℂ)=ᵐ[volume] fun x=>continuumPhysicalSlope p.θ ‖x‖*g' x := by
    filter_upwards [hge,hg] with x hx hx0
    rw [hx]
    by_cases h : ‖x‖≤R
    · rw [continuumPhysicalSlope_inner p.θ p.smooth R p.left _ h,one_mul]
    · rw [hx0 (le_of_not_ge h),mul_zero]
  have hv := continuumGenerator_weak A hA p.θ g' g (hSource p)
  have hv' := continuumGenerator_weak B hB q.θ g' g (hSource q)
  have hDiff := hBound g' hg' hg0 v v' hv hv' r hr hrS
  rw [hgLp] at hDiff
  have hEq : (fun x=>U p x-U q x)=ᵐ[volume] (continuumPhysicalH1Jet none (v-v')) := by
    rw [map_sub]
    exact (Lp.coeFn_sub (U p) (U q)).symm
  unfold l2NormOn at *
  rw [eLpNorm_congr_ae (ae_restrict_of_ae hEq)] 
  exact hDiff

end MolecularGround
