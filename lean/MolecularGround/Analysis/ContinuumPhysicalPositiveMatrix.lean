module
public import MolecularGround.Analysis.ContinuumPhysicalPositiveScale
public import MolecularGround.Analysis.ContinuumMatrixVerticalPole
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumCLM_tendsto_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {α : Type*} {l : Filter α} {v : α → F} (hv : Tendsto v l (𝓝 0)) (L : F →L[ℂ] ℂ) :
    Tendsto (fun t=>L (v t)) l (𝓝 0) := by
  have h := (L.continuous.tendsto 0).comp hv
  rw [map_zero] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem continuumPhysicalMatrix_positive_scaled (mol : Molecule) (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (b : ℝ) (hb : 0≤b) (f g : ContinuumL2) (n : ℕ) (hn' : 0<n) :
    Tendsto (fun t : ℝ=>((t:ℂ)*Complex.I)^n*
      continuumMatrixResolvent (continuumRealCoulombForm continuumPhysicalH1Jet W (continuumVerticalEnergy (b:ℂ) t)) f g)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨c₀,hc₀,hB⟩ := exists_isShiftedInverse mol
  let c := max c₀ (1+2*‖W‖^2)
  obtain ⟨B,hB⟩ := hB c (le_max_left _ _)
  have hlim := continuumMolecular_nonnegative_scaledLimit mol hn b hb c B hB f
  have hlim' : Tendsto (fun t=>continuumMatrixBilinear g (continuumScaledResolvent B hB.isPositive.isSelfAdjoint (c+b) t f))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    exact continuumCLM_tendsto_zero hlim (continuumMatrixBilinear g)
  have hEq : (fun t : ℝ=>continuumMatrixBilinear g (continuumScaledResolvent B hB.isPositive.isSelfAdjoint (c+b) t f))=ᶠ[𝓝[>] (0:ℝ)]
      (fun t : ℝ=>(t:ℂ)*continuumMatrixResolvent (continuumRealCoulombForm continuumPhysicalH1Jet W (continuumVerticalEnergy (b:ℂ) t)) f g) := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t ht
    have ht0 : 0<t := ht
    have hE : (continuumVerticalEnergy (b:ℂ) t).im≠0 := by simpa [continuumVerticalEnergy,Complex.mul_im] using ht0.ne'
    rw [continuumMatrixResolvent_solution,continuumPhysicalForm_resolvent_eq mol W hW c (le_max_right _ _) B hB _ hE]
    rw [continuumScaledResolvent,dite_eq_left ht0,smul_apply,map_smul,smul_eq_mul]
    have he : ((c+b:ℝ):ℂ)+(t:ℂ)*Complex.I=(c:ℂ)+continuumVerticalEnergy (b:ℂ) t := by
      unfold continuumVerticalEnergy
      push_cast
      ring
    simp only [he]
  have hlim'' := hlim'.congr' hEq
  let k := n-1
  have hk : n=k+1 := by unfold k;omega
  have hcoef : Tendsto (fun t : ℝ=>Complex.I*((t:ℂ)*Complex.I)^k) (𝓝[>] (0:ℝ))
      (𝓝 (Complex.I*((0:ℂ)*Complex.I)^k)) := by
    have hc : Continuous (fun t : ℝ=>Complex.I*((t:ℂ)*Complex.I)^k) := by fun_prop
    exact (hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have htotal := hcoef.mul hlim''
  rw [mul_zero] at htotal
  apply htotal.congr'
  exact Eventually.of_forall fun t=>by dsimp only; rw [hk,pow_succ];ring

end MolecularGround
