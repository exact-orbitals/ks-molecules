module

public import MolecularGround.Analysis.ContinuumContourMatrixUniform
public import MolecularGround.Analysis.ContinuumAnalyticFormAssembly

open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

/-- Common open complex neighborhood of the real contour interpolation
segment. All local disks use the same physical coefficient expression. -/
def continuumTDomain (d : ℝ) : Set ℂ := ⋃ t : ↥(Icc (0:ℝ) 1), ball ((t:ℝ):ℂ) d

def continuumTClosedBand (d : ℝ) : Set ℂ := {z | ∃ t∈Icc (0:ℝ) 1,‖z-(t:ℂ)‖≤d}

theorem continuumTDomain_open (d : ℝ) : IsOpen (continuumTDomain d) := isOpen_iUnion fun _=>isOpen_ball

theorem continuumTDomain_contains (d : ℝ) (hd : 0<d) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : (t:ℂ)∈continuumTDomain d := by
  exact mem_iUnion.2 ⟨⟨t,ht⟩,mem_ball_self hd⟩

theorem continuumTDomain_subset_closed (d : ℝ) : continuumTDomain d⊆continuumTClosedBand d := by
  intro z hz
  obtain ⟨t,ht⟩ := mem_iUnion.1 hz
  exact ⟨t,t.property,(by simpa [mem_ball,dist_eq_norm] using ht : ‖z-((t:ℝ):ℂ)‖<d).le⟩

/-- A globally bounded coefficient family agreeing with the same raw
expression on the whole neighborhood; outside the band no operator is used. -/
def Molecule.continuumTEntry (mol : Molecule) (θ₀ θ₁ τ₀ τ₁ : ℝ → ℝ) (E : ℂ)
    (R d : ℝ) (z : ℂ) (i j : ContinuumJetIndex) (x : R3) : ℂ :=
  by
    classical
    exact if z ∈ continuumTClosedBand d ∧ R≤‖x‖ then
    mol.continuumComplexContourRaw (continuumAffineProfileComplex θ₀ θ₁ z)
      (continuumAffineProfileComplex τ₀ τ₁ z) E i j x else 0

theorem Molecule.continuumTEntry_measurable (mol : Molecule) (θ₀ θ₁ τ₀ τ₁ : ℝ → ℝ)
    (hθ₀ : Measurable θ₀) (hθ₁ : Measurable θ₁) (hτ₀ : Measurable τ₀) (hτ₁ : Measurable τ₁)
    (E : ℂ) (R d : ℝ) (z : ℂ) (i j : ContinuumJetIndex) :
    Measurable (mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ E R d z i j) := by
  unfold Molecule.continuumTEntry
  by_cases hz : z∈continuumTClosedBand d
  · simp only [hz,true_and]
    have hθ : Measurable (continuumAffineProfileComplex θ₀ θ₁ z) := by unfold continuumAffineProfileComplex;fun_prop
    have hτ : Measurable (continuumAffineProfileComplex τ₀ τ₁ z) := by unfold continuumAffineProfileComplex;fun_prop
    exact (mol.continuumComplexContourRaw_measurable _ _ hθ hτ E i j).ite
      (measurableSet_le measurable_const continuous_norm.measurable) measurable_const
  · simp [hz,measurable_const]

/-- The one uniform radius, slope and Coulomb margin suffice for every
complex parameter in the common closed band. -/
theorem Molecule.continuumTEntry_uniform (mol : Molecule) (θ₀ θ₁ τ₀ τ₁ : ℝ → ℝ)
    (E : ℂ) (R d B T : ℝ) (hR : 0<R) (hd : 0<d) (hB : 0≤B) (hT : 0≤T)
    (hdB : d*B≤1/4) (hθ : ∀ r,|θ₁ r-θ₀ r|≤B) (hτ : ∀ r,|τ₁ r-τ₀ r|≤B)
    (hτt : ∀ t∈Icc (0:ℝ) 1,∀ r,|τ₀ r+t*(τ₁ r-τ₀ r)|≤T)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R) :
    ∃ M≥0,∀ z i j x,‖mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ E R d z i j x‖≤M := by
  let m := Real.exp (-1/4)
  let U := m*(3/4)
  let P := Real.exp (1/4)*(1+T+1/4)
  let Z := ∑ a,mol.charge a
  let N := ∑ a,6*mol.charge a*‖mol.position a‖
  let M := (1/(2*U)+1/2)*(1+1/R+1/R^2)+2*(P/(2*m^2)+1/2)+P*(Z/(m*R)+N/(m*R)^2+‖E‖)+(Z/R+N/R^2+‖E‖)
  have hm : 0 < m := Real.exp_pos _
  have hU : 0 < U := by unfold U;positivity
  have hP : 0≤P := by unfold P;positivity
  have hZ : 0≤Z := Finset.sum_nonneg fun a _=>(mol.charge_pos a).le
  have hN' : 0≤N := Finset.sum_nonneg fun a _=>by have h := (mol.charge_pos a).le;positivity
  have hM : 0≤M := by unfold M;positivity
  refine ⟨M,hM,fun z i j x=>?_⟩
  unfold Molecule.continuumTEntry
  split
  · rename_i hz
    obtain ⟨ht,hx⟩ := hz
    obtain ⟨t,ht,htz⟩ := ht
    obtain ⟨hIm,hτdiff,hq,hp⟩ := continuumComplexContourParameter_geometry mol θ₀ θ₁ τ₀ τ₁ t ‖x‖ R B d hR hx hB hd
      (hθ _) (hτ _) hdB hN z htz
    let θ := continuumAffineProfileComplex θ₀ θ₁ z
    let τ := continuumAffineProfileComplex τ₀ τ₁ z
    have hQreal (a : Fin mol.numNuclei) : 4*‖mol.position a‖+1≤‖x‖ := by
      have he : 1≤Real.exp (1/4) := by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by norm_num)
      exact (le_mul_of_one_le_left (by positivity) he).trans ((hN a).trans hx)
    have hqn : m*‖x‖≤‖continuumComplexContourQ ‖x‖ (θ ‖x‖)‖ := by
      rw [continuumComplexContourQ_norm _ (norm_nonneg _)]
      have he : m≤Real.exp (-(θ ‖x‖).im) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hIm).2])
      simpa [mul_comm] using mul_le_mul_of_nonneg_left he (norm_nonneg x)
    have hτt' : ‖continuumAffineProfileComplex τ₀ τ₁ (t:ℂ) ‖x‖‖≤T := by
      rw [continuumAffineProfileComplex_real,Complex.norm_real,Real.norm_eq_abs]
      exact hτt t ht _
    have hτB : ‖τ ‖x‖‖≤T+1/4 := by
      have hh := norm_add_le (τ ‖x‖-continuumAffineProfileComplex τ₀ τ₁ (t:ℂ) ‖x‖) (continuumAffineProfileComplex τ₀ τ₁ (t:ℂ) ‖x‖)
      rw [sub_add_cancel] at hh
      linarith
    have hpB : ‖continuumComplexContourQP (θ ‖x‖) (τ ‖x‖)‖≤P := by
      rw [continuumComplexContourQP_norm]
      have he : Real.exp (-(θ ‖x‖).im)≤Real.exp (1/4) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hIm).1])
      have hn := norm_add_le (1:ℂ) (Complex.I*τ ‖x‖)
      rw [norm_one,norm_mul,Complex.norm_I,one_mul] at hn
      exact mul_le_mul he (hn.trans (by linarith)) (norm_nonneg _) (Real.exp_nonneg _)
    exact mol.continuumComplexContourRaw_uniform θ τ E R U m P hR hm hP hU x hx hq hQreal hqn hp hpB i j
  · simpa using hM

theorem Molecule.continuumTEntry_differentiableAt (mol : Molecule) (θ₀ θ₁ τ₀ τ₁ : ℝ → ℝ)
    (E : ℂ) (R d B : ℝ) (hR : 0<R) (hd : 0<d) (hB : 0≤B)
    (hdB : d*B≤1/4) (hθ : ∀ r,|θ₁ r-θ₀ r|≤B) (hτ : ∀ r,|τ₁ r-τ₀ r|≤B)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (z : ℂ) (hz : z∈continuumTDomain d) (i j : ContinuumJetIndex) (x : R3) :
    DifferentiableAt ℂ (fun w=>mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ E R d w i j x) z := by
  have hnear : ∀ᶠ w in 𝓝 z,w∈continuumTClosedBand d :=
    (show ∀ᶠ w in 𝓝 z,w∈continuumTDomain d from (continuumTDomain_open d).mem_nhds hz).mono (fun w hw=>continuumTDomain_subset_closed d hw)
  by_cases hx : R≤‖x‖
  · have he : (fun w=>mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ E R d w i j x)=ᶠ[𝓝 z]
      (fun w=>mol.continuumComplexContourRaw (continuumAffineProfileComplex θ₀ θ₁ w) (continuumAffineProfileComplex τ₀ τ₁ w) E i j x) := by
      filter_upwards [hnear] with w hw
      simp [Molecule.continuumTEntry,hw,hx]
    obtain ⟨t,ht⟩ := mem_iUnion.1 hz
    have ht' : ‖z-((t:ℝ):ℂ)‖≤d := (by simpa [mem_ball,dist_eq_norm] using ht : ‖z-((t:ℝ):ℂ)‖<d).le
    obtain ⟨_,_,hq,hp⟩ := continuumComplexContourParameter_geometry mol θ₀ θ₁ τ₀ τ₁ t ‖x‖ R B d hR hx hB hd
      (hθ _) (hτ _) hdB hN z ht'
    have hqp : continuumComplexContourQP (continuumAffineProfileComplex θ₀ θ₁ z ‖x‖)
      (continuumAffineProfileComplex τ₀ τ₁ z ‖x‖)≠0 :=
      norm_ne_zero_iff.1 ((by positivity : 0<Real.exp (-1/4)*(3/4)).trans_le hp).ne'
    exact (mol.continuumComplexContourRaw_differentiableAt θ₀ θ₁ τ₀ τ₁ E i j x (norm_pos_iff.1 (hR.trans_le hx)) z hq hqp).congr_of_eventuallyEq he
  · have he : (fun w=>mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ E R d w i j x)=(fun _ : ℂ=>0) := by
      funext w
      simp [Molecule.continuumTEntry,hx]
    rw [he]
    exact differentiableAt_const _

/-- An analytic family of bounded exterior matrix coefficients on
one connected open neighborhood of the interpolation segment. -/
theorem Molecule.continuumTEntry_analyticFamily (mol : Molecule) (θ₀ θ₁ τ₀ τ₁ : ℝ → ℝ)
    (hθ₀ : Measurable θ₀) (hθ₁ : Measurable θ₁) (hτ₀ : Measurable τ₀) (hτ₁ : Measurable τ₁)
    (E : ℂ) (R d B T : ℝ) (hR : 0<R) (hd : 0<d) (hB : 0≤B) (hT : 0≤T)
    (hdB : d*B≤1/4) (hθ : ∀ r,|θ₁ r-θ₀ r|≤B) (hτ : ∀ r,|τ₁ r-τ₀ r|≤B)
    (hτt : ∀ t∈Icc (0:ℝ) 1,∀ r,|τ₀ r+t*(τ₁ r-τ₀ r)|≤T)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R) :
    ∃ A : ℂ → ContinuumBoundedCoefficients,
      (∀ z i j x,(A z).value i j x=mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ E R d z i j x) ∧
      ∀ i j,AnalyticOnNhd ℂ (fun z=>(A z).multiplier i j) (continuumTDomain d) := by
  obtain ⟨M,hM,hBound⟩ := mol.continuumTEntry_uniform θ₀ θ₁ τ₀ τ₁ E R d B T hR hd hB hT hdB hθ hτ hτt hN
  let A : ℂ → ContinuumBoundedCoefficients := fun z=>{
    value := mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ E R d z
    bound := fun _ _=>M
    nonneg := fun _ _=>hM
    measurable := mol.continuumTEntry_measurable θ₀ θ₁ τ₀ τ₁ hθ₀ hθ₁ hτ₀ hτ₁ E R d z
    norm_le := hBound z }
  refine ⟨A,fun _ _ _ _=>rfl,fun i j=>?_⟩
  apply continuumAnalyticMultiplier_analyticOnNhd _ _ (continuumTDomain_open d) (fun _=>M) (fun _=>hM)
    (fun z=>mol.continuumTEntry_measurable θ₀ θ₁ τ₀ τ₁ hθ₀ hθ₁ hτ₀ hτ₁ E R d z i j) (fun z=>hBound z i j)
  intro c hc
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (continuumTDomain_open d) c hc
  refine ⟨ε/2,by positivity,M,hM,fun x z hz=>?_,fun x z hz=>hBound z i j x⟩
  have hz' : z∈continuumTDomain d := hball ((closedBall_subset_ball (by linarith : ε/2<ε)) hz)
  exact (mol.continuumTEntry_differentiableAt θ₀ θ₁ τ₀ τ₁ E R d B hR hd hB hdB hθ hτ hN z hz' i j x).differentiableWithinAt

/-- Real interpolation has exactly the already verified physical
coefficient values, independently of the boundedness certificate. -/
theorem Molecule.continuumTEntry_real (mol : Molecule) (θ₀ θ₁ τ₀ τ₁ : ℝ → ℝ)
    (E : ℂ) (R d t : ℝ) (hd : 0<d) (ht : t∈Icc (0:ℝ) 1)
    (i j : ContinuumJetIndex) (x : R3) :
    mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ E R d (t:ℂ) i j x=
      if R≤‖x‖ then mol.continuumPhysicalContourRaw (fun r=>θ₀ r+t*(θ₁ r-θ₀ r)) (fun r=>τ₀ r+t*(τ₁ r-τ₀ r)) E i j x else 0 := by
  have ht' : (t:ℂ)∈continuumTClosedBand d := continuumTDomain_subset_closed d (continuumTDomain_contains d hd t ht)
  unfold Molecule.continuumTEntry
  simp only [ht',true_and]
  split
  · have hθ := funext (continuumAffineProfileComplex_real θ₀ θ₁ t)
    have hτ := funext (continuumAffineProfileComplex_real τ₀ τ₁ t)
    rw [hθ,hτ]
    apply mol.continuumComplexContourRaw_real
  · rfl

end MolecularGround
