module
public import MolecularGround.Analysis.ContinuumPlateauLocalPDE
public import MolecularGround.Analysis.ContinuumPlateauTurnGeometry
public import MolecularGround.Analysis.ContinuumPlateauRotatedPDE
public import MolecularGround.Analysis.ContinuumClassicalWeak
public import MolecularGround.Analysis.ContinuumPlateauGlueFamily
public import MolecularGround.Analysis.ContinuumPlateauRotationBall
open MeasureTheory Set Filter Metric
open scoped ContDiff Laplacian Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- One simultaneous turn of the source-free plateau. The new real trace
is classical and weakly solves the new phase equation, with its local
quantitative holomorphic bound. -/
theorem continuumPlateau_turn_step :
    ∃ c C : ℝ, 0<c ∧ c ≤ 1/16 ∧ 0<C ∧
      ∀ (mol : Molecule) (Ω : Set R3) (hΩ : IsOpen Ω) (s : R3→ℝ)
      (α δ : ℝ) (E : ℂ) (u l : R3→ℂ),
      (∀ y∈Ω, 0<s y ∧ 0<‖y‖ ∧ s y ≤ ‖y‖/16 ∧
        (∀ a,2*(4*‖mol.position a‖+1) ≤ ‖y‖) ∧
        2*(3*(∑ a, mol.charge a)/‖y‖+‖E‖) ≤ 1/(s y)^2) →
      (∀ y∈Ω, |δ| ≤ 1 ∧ 8*|δ| *‖y‖<c*s y) →
      (∀ y∈Ω, MemLp u 2 (volume.restrict (ball y (s y))) ∧
        MemLp l 2 (volume.restrict (ball y (s y))) ∧
        EqOn l (fun x=>mol.continuumPlateauRealCoefficient α E x*u x) (ball y (s y)) ∧
        HasWeakLaplacianIn (ball y (s y)) u l) →
      ∃ G : ContinuumComplexR3→ℂ,
        AnalyticOnNhd ℂ G (⋃ y : Ω, ball (realEmbed y.1) (c*s y.1)) ∧
        (∀ y∈Ω, ∀ᵐ x, x∈ball y (c*s y) → u x=G (realEmbed x)) ∧
        (∀ y∈Ω, ∀ z∈ball (realEmbed y) (c*s y), ‖G z‖ ≤ C*(s y)^(-(3:ℝ)/2)*l2NormOn (ball y (s y)) u) ∧
        let v := fun x : R3=>G (Complex.exp ((δ:ℂ)*Complex.I) • realEmbed x)
        ContDiffOn ℝ ∞ v Ω ∧
        EqOn (Δ v) (fun x=>mol.continuumPlateauRealCoefficient (α+δ) E x*v x) Ω ∧
        HasWeakLaplacianIn Ω v (fun x=>mol.continuumPlateauRealCoefficient (α+δ) E x*v x) ∧
        ∀ y∈Ω, ‖v y‖ ≤ C*(s y)^(-(3:ℝ)/2)*l2NormOn (ball y (s y)) u := by
  obtain ⟨c,C,hc,hc16,hC,hlocal⟩ := continuumPlateau_local_pde
  refine ⟨c,C,hc,hc16,hC,fun mol Ω hΩ s α δ E u l hGeom hδ hEq=>?_⟩
  have hex (y : Ω) := hlocal mol y.1 (s y.1) α E (hGeom _ y.2).1 (hGeom _ y.2).2.1
    (hGeom _ y.2).2.2.1 (fun a=>by
      have h := (hGeom _ y.2).2.2.2.1 a
      linarith [(hGeom _ y.2).2.2.1,norm_nonneg (mol.position a)])
    (hGeom _ y.2).2.2.2.2 u l (hEq _ y.2).1 (hEq _ y.2).2.1 (hEq _ y.2).2.2.1 (hEq _ y.2).2.2.2
  choose F hFa hFp hFe hFb using hex
  obtain ⟨G,hGa,hGe⟩ := continuumPlateau_glue_family (fun y : Ω=>y.1) (fun y=>c*s y.1) u F hFa hFe
  let a := Complex.exp ((δ:ℂ)*Complex.I)
  let v := fun x : R3=>G (a • realEmbed x)
  have ht (y : R3) (hy : y∈Ω) :
      a • realEmbed y ∈ ball (realEmbed y) (c*s y) := by
    apply continuumRotation_mem_plateauBall y (hδ y hy).1
    linarith [(hδ y hy).2, mul_nonneg (abs_nonneg δ) (norm_nonneg y)]
  have hA : ∀ y∈Ω, AnalyticAt ℂ G (a • realEmbed y) := fun y hy=>
    hGa _ (mem_iUnion.2 ⟨⟨y,hy⟩,ht y hy⟩)
  have hV : ContDiffOn ℝ ∞ v Ω := by
    intro y hy
    have hL : ContDiff ℝ ∞ (fun x : R3=>a • realEmbed x) := by
      change ContDiff ℝ ∞ ⇑(a • (realEmbed : R3 →ₗᵢ[ℝ] ContinuumComplexR3).toContinuousLinearMap)
      exact ContinuousLinearMap.contDiff _
    exact (((hA y hy).contDiffAt : ContDiffAt ℂ ∞ G (a • realEmbed y)).restrict_scalars ℝ).comp y hL.contDiffAt |>.contDiffWithinAt
  have hP : EqOn (Δ v) (fun x=>mol.continuumPlateauRealCoefficient (α+δ) E x*v x) Ω := by
    intro y hy
    let iy : Ω := ⟨y,hy⟩
    have haeq : (fun x : R3=>G (a • realEmbed x))=ᶠ[𝓝 y] (fun x : R3=>F iy (a • realEmbed x)) := by
      have hL : Continuous (fun x : R3=>a • realEmbed x) := by
        change Continuous ⇑(a • (realEmbed : R3 →ₗᵢ[ℝ] ContinuumComplexR3).toContinuousLinearMap)
        exact ContinuousLinearMap.continuous _
      have hn : ∀ᶠ x : R3 in 𝓝 y,a • realEmbed x ∈ ball (realEmbed y) (c*s y) :=
        hL.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (ht y hy))
      filter_upwards [hn] with x hx
      exact hGe iy hx
    have hVeq : v y=F iy (a • realEmbed y) := hGe iy (ht y hy)
    have hsy : 0<s y := (hGeom y hy).1
    have hyn : 0<‖y‖ := (hGeom y hy).2.1
    have hsY := (hGeom y hy).2.2.1
    have hcs : c*s y ≤ s y := mul_le_of_le_one_left hsy.le (by linarith)
    let ε := c*s y/(4*‖y‖)
    have hε : 0<ε := by dsimp [ε];positivity
    have hε4 : ε ≤ 1/4 := by
      unfold ε
      apply (div_le_iff₀ (by positivity)).2
      linarith
    have hScale : ε*‖y‖ ≤ (c*s y)/4 := by
      unfold ε
      field_simp [hyn.ne']
      <;> ring_nf <;> linarith
    have hG := mol.continuumPlateau_turn_geometry y y (c*s y) α ε (hGeom y hy).2.1 (mul_pos hc (hGeom y hy).1)
      (hcs.trans hsY) (by simp; positivity) hε hε4 hScale (hGeom y hy).2.2.2.1
    have hε1 : ε ≤ 1 := hε4.trans (by norm_num)
    have hδ' : a∈ball (1:ℂ) ε := by
      have hp : ‖(δ:ℂ)*Complex.I‖=|δ| := by simp [norm_mul]
      have hsmall := Complex.norm_exp_sub_one_le (x:=(δ:ℂ)*Complex.I) (by rw [hp];exact (hδ y hy).1)
      rw [hp] at hsmall
      change dist a 1<ε
      rw [dist_eq_norm]
      apply lt_of_le_of_lt hsmall
      unfold ε
      apply (lt_div_iff₀ (by positivity)).2
      nlinarith [(hδ y hy).2]
    change Δ v y=mol.continuumPlateauRealCoefficient (α+δ) E y*v y
    rw [(InnerProductSpace.laplacian_congr_nhds haeq).eq_of_nhds,hVeq]
    exact mol.continuumPlateau_rotated_pde (F iy) y y (c*s y) α δ ε E (hGeom y hy).2.1 hG.1 hε hε1
      hG.2.1 hG.2.2.1 hG.2.2.2.1 (hFa iy) (hFp iy) hδ' (ht y hy)
  refine ⟨G,hGa,?_,?_,hV,hP,continuum_classical_weak Ω hΩ _ _ hV hP,?_⟩
  · intro y hy
    filter_upwards [hFe ⟨y,hy⟩] with x hx hx'
    rw [hx hx']
    symm
    exact hGe ⟨y,hy⟩ (realEmbed_ball hx')
  · intro y hy z hz
    rw [hGe ⟨y,hy⟩ hz]
    exact hFb ⟨y,hy⟩ z hz
  · intro y hy
    change ‖G (a • realEmbed y)‖ ≤ _
    rw [hGe ⟨y,hy⟩ (ht y hy)]
    exact hFb ⟨y,hy⟩ _ (ht y hy)

end MolecularGround
