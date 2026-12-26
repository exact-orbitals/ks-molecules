module
public import MolecularGround.Analysis.ContinuumPhysicalEigenAnalytic
public import MolecularGround.Analysis.ContinuumMolecularVirial
public import MolecularGround.Analysis.LocalH1
open Set Filter Metric MeasureTheory
open scoped ContDiff Laplacian Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumPhysicalEigen_classical (mol : Molecule) (b : ℝ) (u : R3 → ℂ)
    (hu : Continuous u) (g : Fin 3 → R3 → ℂ)
    (hH : HasH2Laplacian u g (fun x=>continuumPhysicalPotential mol b x • u x)) :
    ContDiffOn ℝ ∞ u (range mol.position)ᶜ ∧
      ∀ x ∈ (range mol.position)ᶜ, Δ u x=continuumPhysicalPotential mol b x • u x := by
  let U := (range mol.position)ᶜ
  let V := continuumPhysicalPotential mol b
  let l : R3 → ℂ := fun x=>V x • u x
  have hU : IsOpen U := (Set.finite_range _).isClosed.isOpen_compl
  have hV : ContDiffOn ℝ ∞ V U := continuumPhysicalPotential_smooth mol b
  have hA := continuumPhysicalEigen_analytic mol b u hu g hH
  have hS : ContDiffOn ℝ ∞ u U := hA.contDiffOn hU.uniqueDiffOn
  refine ⟨hS,fun x hx=>?_⟩
  obtain ⟨s,hs,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let W : R3 → ℂ := fun y=>(V y:ℂ)
  have hW : ContDiffOn ℝ ∞ W (ball x s) :=
    Complex.ofRealCLM.contDiff.contDiffOn.comp (hV.mono hball) (fun _ _=>mem_univ _)
  have hEq : Set.EqOn l (fun y=>W y*u y) (ball x s) := fun y _=>Complex.real_smul
  have hWeak : HasWeakLaplacianIn (ball x s) u l := fun η hη _=>hH.weak η hη
  obtain ⟨F,hF,hFae,hFPDE⟩ := exists_classical_local_solution_ball
    (hH.hasH1Gradient.memLp.restrict _) (hH.memLp_laplacian.restrict _) hW hEq hWeak
  have hFE : EqOn u F (ball x s) := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) (U:=ball x s) _ isOpen_ball hu.continuousOn hF.continuousOn
    exact (ae_restrict_iff' measurableSet_ball).2 hFae
  have hx' : x∈ball x s := mem_ball_self hs
  have he : u=ᶠ[𝓝 x] F := by
    filter_upwards [ball_mem_nhds x hs] with y hy
    exact hFE hy
  rw [scalar_laplacian_congr he,hFPDE x hx',←hFE hx']
  exact Complex.real_smul.symm

/-- Weak and classical gradients coincide on a compact subset of an
open smooth region, by a global compact cutoff and uniqueness. -/
theorem continuumPhysicalGradient_ae_compact (u : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (hH : HasH1Gradient u g) (U : Set R3) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (K : Set R3) (hK : IsCompact K) (hKU : K⊆U) (i : Fin 3) :
    ∀ᵐ x, x∈K → g i x=partialDeriv i u x := by
  obtain ⟨ζ,hζ,hζU,hζB,V,hV,hKV,hζV⟩ := exists_cutoff_eq_one hU hK hKU
  have hWeak : HasWeakGradientOn U u g := fun η hη _ j=>hH.weak η hη j
  have hmem : LocallyMemLp U u 2 := fun K _ _=>hH.memLp.restrict _
  have hgmem (j : Fin 3) : LocallyMemLp U (g j) 2 := fun K _ _=> (hH.memLp_gradient j).restrict _
  have hζH := hWeak.hasH1Gradient_smul hmem hgmem hζ hζU
  have hTest := hζ.smul_of_contDiffOn hU hζU hu
  have he := hζH.gradient_ae_eq hTest.hasH1Gradient (Eventually.of_forall fun _=>rfl) i
  filter_upwards [he] with x hx h
  have h1 : ζ x=1 := hζV x (hKV h)
  have h2 := partialDeriv_eq_zero_of_eq_one hV hζV (hKV h) i
  rw [h1,h2,one_smul,zero_smul,add_zero] at hx
  have hnear : (fun y=>ζ y • u y)=ᶠ[𝓝 x] u := by
    filter_upwards [hV.mem_nhds (hKV h)] with y hy
    rw [hζV y hy,one_smul]
  rw [(scalar_partial_congr hnear i).eq_of_nhds] at hx
  exact hx

end MolecularGround
