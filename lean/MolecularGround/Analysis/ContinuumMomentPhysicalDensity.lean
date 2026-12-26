module
public import MolecularGround.Analysis.ContinuumMomentPhysicalAE
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMomentPhysical_density (θ : ℝ→ℝ) (hθ : Continuous θ)
    (u : Lp ℂ 2 (volume:Measure R3)) (R : ℝ) (hR : 0<R)
    (d : ℝ→ℂ) (hd : Measurable d) (C : ℝ) (hC : 0≤C)
    (hB : ∀ r,‖d r‖≤C) (hdne : ∀ r>R,d r≠0) (hdin : ∀ r≤R,d r=1)
    (hMom : ∀ m : ℕ,0 < m → ∀ S : Set ContinuumSphere, MeasurableSet S →
      (∫ x,d ‖x‖*u x*continuumMomentPhysicalTail θ m R S x)=0)
    (hInner : ∀ g : R3→ℂ, MemLp g 2 volume → (∀ x, R<‖x‖ → g x=0) →
      (∫ x,d ‖x‖*u x*g x)=0) : u=0 := by
  have hOut := continuumMomentPhysical_ae_eq_shared_of_pairings θ θ hθ hθ u 0 R hR
      (by intro r hr; simp [Real.pi_pos]) d d hd hd C C hC hC hB hB
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr _=>⟨rfl,hdne r hr⟩) (by
        intro m hm S hS
        rw [hMom m hm S hS]
        symm
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure R3))] with x hx
        simp)
  let g : R3→ℂ := (closedBall 0 R).indicator (fun x=>star (u x))
  have hg : MemLp g 2 volume := by
    have h : MemLp (fun x=>star (u x)) 2 volume := by
      apply (Lp.memLp u).norm.mono' ((Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable)
      exact Filter.Eventually.of_forall fun x=>by simp
    exact h.indicator measurableSet_closedBall.nullMeasurableSet
  have hIg := hInner g hg (fun x hx=>indicator_of_notMem (by simpa [mem_closedBall,dist_zero_right] using hx.not_ge) _)
  have he : (fun x=>d ‖x‖*u x*g x)=fun x : R3=>((closedBall 0 R).indicator (fun x=>((‖u x‖^2:ℝ):ℂ))) x := by
    funext x
    unfold g
    by_cases hx : x∈closedBall (0:R3) R
    · have hn : ‖x‖≤R := by simpa [mem_closedBall,dist_zero_right] using hx
      rw [indicator_of_mem hx,indicator_of_mem hx,hdin ‖x‖ hn,one_mul]
      rw [←Complex.normSq_eq_norm_sq];exact Complex.mul_conj _
    · simp [hx]
  rw [he,integral_indicator measurableSet_closedBall] at hIg
  have hIntR : Integrable (fun x : R3=>‖u x‖^2) (volume.restrict (closedBall 0 R)) := ((Lp.memLp u).integrable_norm_pow two_ne_zero).integrableOn
  change (∫ x in closedBall (0:R3) R,Complex.ofRealCLM (‖u x‖^2))=0 at hIg
  rw [Complex.ofRealCLM.integral_comp_comm hIntR] at hIg
  have hZ : ∫ x, (closedBall (0:R3) R).indicator (fun x=>‖u x‖^2) x=0 := by rw [integral_indicator measurableSet_closedBall];simpa using hIg
  have hNonneg : 0≤ᵐ[(volume:Measure R3)] (closedBall (0:R3) R).indicator (fun x=>‖u x‖^2) :=
    Filter.Eventually.of_forall fun x=>indicator_nonneg (fun _ _=>sq_nonneg _) _
  have hInt : Integrable ((closedBall (0:R3) R).indicator (fun x=>‖u x‖^2)) volume := ((Lp.memLp u).integrable_norm_pow two_ne_zero).indicator measurableSet_closedBall
  have hIn : (closedBall (0:R3) R).indicator (fun x=>‖u x‖^2)=ᵐ[(volume:Measure R3)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hNonneg hInt).mp hZ
  apply Lp.ext
  filter_upwards [hOut,hIn,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure R3))] with x ho hi hz
  by_cases hx : R<‖x‖
  · exact ho hx rfl
  · have hm : x∈closedBall (0:R3) R := by simpa [mem_closedBall,dist_zero_right] using (le_of_not_gt hx)
    rw [indicator_of_mem hm] at hi
    have hzero : u x=0 := norm_eq_zero.mp (by change ‖u x‖^2=0 at hi; nlinarith)
    -- Coercion of the zero L² class is used below only almost everywhere.
    exact hzero.trans hz.symm

end MolecularGround
