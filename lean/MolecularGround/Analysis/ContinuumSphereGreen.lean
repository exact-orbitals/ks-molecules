module

public import MolecularGround.Analysis.ContinuumSphereAnnulusWeight
public import MolecularGround.Analysis.ScalarAngularIntegration
public import MolecularGround.Analysis.LocalSobolevBootstrap

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section
namespace MolecularGround

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℝ ι

/-- The larger cutoff is locally one wherever the fixed test has nonzero
value, so angular derivatives of smooth exterior functions are unchanged. -/
theorem continuumOuterAnnulus_eventually_one {x : E}
    (hx : continuumAnnulusProfile ‖x‖≠0) :
    (fun y : E=>continuumAnnulusOuterProfile ‖y‖)=ᶠ[𝓝 x] fun _=>1 := by
  have h1 : 1/2<‖x‖ := lt_of_not_ge fun h=>hx (continuumAnnulusProfile_zero _ (.inl h))
  have h2 : ‖x‖<4 := lt_of_not_ge fun h=>hx (continuumAnnulusProfile_zero _ (.inr h))
  have hN : ∀ᶠ y:E in 𝓝 x,1/4<‖y‖ ∧ ‖y‖<5 :=
    (continuous_norm.continuousAt.preimage_mem_nhds ((Ioo_mem_nhds (by linarith : 1/4<‖x‖) (by linarith : ‖x‖<5))))
  exact hN.mono fun y hy=>continuumAnnulusOuterProfile_one _ hy.1.le hy.2.le

/-- Multiplication by the fixed radial profile commutes with first
angular rotations at nonzero points, for a field smooth only off origin. -/
theorem continuumAnnulus_rotation_smul {f : E → H} (hf : ContDiffOn ℝ ∞ f ({0}ᶜ:Set E))
    {x : E} (hx : x≠0) (i j : ι) :
    angularRotation i j (fun y=>continuumAnnulusProfile ‖y‖ • f y) x=
      continuumAnnulusProfile ‖x‖ • angularRotation i j f x := by
  obtain ⟨F,hF,hEq⟩ := scalar_local_extension isOpen_compl_singleton hf hx
  have he : (fun y : E=>continuumAnnulusProfile ‖y‖ • F y)=ᶠ[𝓝 x] fun y=>continuumAnnulusProfile ‖y‖ • f y := by
    filter_upwards [hEq] with y hy
    rw [hy]
  rw [←(scalar_rotation_congr he i j).eq_of_nhds,
    angularRotation_smul hF continuumAnnulusTest.smooth,
    continuumAnnulus_rotation_zero x hx,zero_smul,add_zero,
    (scalar_rotation_congr hEq i j).eq_of_nhds]

/-- Genuine sphere Green identity on fixed-radius slices of a smooth
exterior field. Its proof is ambient angular IBP with a positive fixed
annulus normalization, rather than an assumed sphere Green operator. -/
theorem continuumSphereGreen (f g : E → H) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (r : ℝ)
    (hr : ∀ x:E,x≠0 → scalarSpherePoint r x∈U) :
    (∫ dir : ScalarSphere ι, inner ℝ (f (r • (dir:E))) (angularLaplacian g (r • (dir:E))) ∂scalarSphereMeasure ι)=
      -(1/2:ℝ)*∑ i,∑ j,∫ dir : ScalarSphere ι, inner ℝ (angularRotation i j f (r • (dir:E))) (angularRotation i j g (r • (dir:E))) ∂scalarSphereMeasure ι := by
  let F : E → H := fun x=>f (scalarSpherePoint r x)
  let G : E → H := fun x=>g (scalarSpherePoint r x)
  let m : E → ℝ := fun x=>continuumAnnulusProfile ‖x‖
  let n : E → ℝ := fun x=>continuumAnnulusOuterProfile ‖x‖
  let Fm : E → H := fun x=>m x • F x
  let Gn : E → H := fun x=>n x • G x
  have hF : ContDiffOn ℝ ∞ F ({0}ᶜ:Set E) := hf.comp (scalarSpherePoint_smooth r) (fun x hx=>hr x hx)
  have hG : ContDiffOn ℝ ∞ G ({0}ᶜ:Set E) := hg.comp (scalarSpherePoint_smooth r) (fun x hx=>hr x hx)
  have hm : IsTest m := continuumAnnulusTest
  have hn : IsTest n := continuumAnnulusOuterTest
  have hms : tsupport m⊆({0}ᶜ:Set E) := by
    intro x hx
    have hh := (continuumAnnulus_support ι hx).1
    exact fun h=>by subst x;norm_num at hh
  have hns : tsupport n⊆({0}ᶜ:Set E) := by
    have h0 : tsupport n⊆{x | (1/8:ℝ)≤‖x‖} := by
      apply closure_minimal
      · intro x hx
        change (1/8:ℝ) ≤ ‖x‖
        by_contra! h
        exact (show n x ≠ 0 from hx) (continuumAnnulusOuterProfile_zero _ (.inl h.le))
      · exact isClosed_le continuous_const continuous_norm
    intro x hx h
    have hh := h0 hx
    subst x
    norm_num at hh
  have hTest (a : E → ℝ) (ha : IsTest a) (has : tsupport a ⊆ ({0}ᶜ:Set E)) (W : E → H) (hW : ContDiffOn ℝ ∞ W ({0}ᶜ:Set E)) : IsTest (fun x => a x • W x) := by
    refine ⟨contDiff_iff_contDiffAt.2 (fun x => ?_),ha.compact.smul_right⟩
    by_cases hx : x∈({0}ᶜ:Set E)
    · exact ha.smooth.contDiffAt.smul (hW.contDiffAt (isOpen_compl_singleton.mem_nhds hx))
    · have hzero : (fun y=>a y • W y)=ᶠ[𝓝 x] fun _=>0 := by
        filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds (fun h=>hx (has h))] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hFm : IsTest Fm := hTest m hm hms F hF
  have hGn : IsTest Gn := hTest n hn hns G hG
  have hIBP := scalarAngularLaplacian_integration_by_parts hFm hGn.smooth
  have hleft : (∫ x,inner ℝ (Fm x) (angularLaplacian Gn x))=
      ∫ x,m x*inner ℝ (F x) (angularLaplacian G x) := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : m x=0
    · simp [Fm,hx]
    · have he : Gn=ᶠ[𝓝 x] G := by
        filter_upwards [continuumOuterAnnulus_eventually_one hx] with y hy
        simp [Gn,n,hy]
      rw [scalar_angularLaplacian_congr he]
      simp [Fm,real_inner_smul_left]
  have hright (i j : ι) : (∫ x,inner ℝ (angularRotation i j Fm x) (angularRotation i j Gn x))=
      ∫ x,m x*inner ℝ (angularRotation i j F x) (angularRotation i j G x) := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx' : x=0
    · subst x
      have he : Fm=ᶠ[𝓝 (0:E)] fun _=>0 := by
        filter_upwards [Metric.ball_mem_nhds (0:E) (show 0<(1/2:ℝ) by norm_num)] with y hy
        have hy' : ‖y‖ < 1/2 := by simpa [Metric.mem_ball,dist_zero_right] using hy
        simp [Fm,m,continuumAnnulusProfile_zero _ (.inl hy'.le)]
      rw [(scalar_rotation_congr he i j).eq_of_nhds]
      have hzero : continuumAnnulusProfile ‖(0:E)‖=0 := continuumAnnulusProfile_zero _ (.inl (by norm_num))
      simp [angularRotation,partialDeriv,m,hzero]
    rw [continuumAnnulus_rotation_smul hF hx' i j]
    by_cases hh : m x=0
    · simp [m,hh]
    · have he : Gn=ᶠ[𝓝 x] G := by
        filter_upwards [continuumOuterAnnulus_eventually_one hh] with y hy
        simp [Gn,n,hy]
      rw [(scalar_rotation_congr he i j).eq_of_nhds]
      simp [m,real_inner_smul_left]
  rw [hleft] at hIBP
  simp_rw [hright] at hIBP
  let A := fun x=>inner ℝ (F x) (angularLaplacian G x)
  let C := fun i j x=>inner ℝ (angularRotation i j F x) (angularRotation i j G x)
  have hPoint (t : ℝ) (ht : 0<t) (x : E) : scalarSpherePoint r (t • x)=scalarSpherePoint r x := by
    unfold scalarSpherePoint
    rw [norm_smul,Real.norm_of_nonneg ht.le,smul_smul]
    by_cases hx : x=0
    · simp [hx]
    · have hnx := norm_ne_zero_iff.2 hx
      congr 1
      field_simp [ht.ne',hnx]
  have hA : ∀ t > (0:ℝ),∀ x:E,A (t • x)=A x := by
    intro t ht x
    by_cases hx : x=0
    · simp [hx]
    · have htx : t • x≠0 := smul_ne_zero ht.ne' hx
      unfold A F G
      rw [scalarSphereSlice_laplacian hU hg htx (hr _ htx),scalarSphereSlice_laplacian hU hg hx (hr _ hx),hPoint t ht x]
  have hC (i j : ι) : ∀ t > (0:ℝ),∀ x:E,C i j (t • x)=C i j x := by
    intro t ht x
    by_cases hx : x=0
    · simp [hx]
    · have htx : t • x≠0 := smul_ne_zero ht.ne' hx
      unfold C F G
      rw [scalarSphereSlice_rotation_local hU hf htx (hr _ htx),scalarSphereSlice_rotation_local hU hg htx (hr _ htx),
        scalarSphereSlice_rotation_local hU hf hx (hr _ hx),scalarSphereSlice_rotation_local hU hg hx (hr _ hx),hPoint t ht x]
  have hIntA := scalar_homogeneous_annulus_integral A continuumAnnulusProfile hA
  have hIntC (i j : ι) := scalar_homogeneous_annulus_integral (C i j) continuumAnnulusProfile (hC i j)
  change (∫ x,continuumAnnulusProfile ‖x‖*A x)=-(1/2:ℝ)*∑ i,∑ j,∫ x,continuumAnnulusProfile ‖x‖*C i j x at hIBP
  rw [hIntA] at hIBP
  simp_rw [hIntC,←Finset.sum_mul] at hIBP
  have hPos := continuumAnnulusProfile_factor_pos (Fintype.card ι-1)
  have hSphere : (∫ dir : ScalarSphere ι,A (dir:E) ∂scalarSphereMeasure ι)=
      -(1/2:ℝ)*∑ i,∑ j,∫ dir : ScalarSphere ι,C i j (dir:E) ∂scalarSphereMeasure ι := by
    apply mul_right_cancel₀ hPos.ne'
    simpa [mul_assoc] using hIBP
  have hAeq : (fun dir : ScalarSphere ι=>A (dir:E))=fun dir : ScalarSphere ι=>inner ℝ (f (r • (dir:E))) (angularLaplacian g (r • (dir:E))) := by
    funext dir
    have hdir : ‖(dir:E)‖=1 := by simpa [mem_sphere,dist_zero_right] using dir.property
    have hnz : (dir:E)≠0 := norm_ne_zero_iff.1 (by rw [hdir];norm_num)
    unfold A F G
    rw [scalarSphereSlice_laplacian hU hg hnz (hr _ hnz)]
    simp [scalarSpherePoint,hdir]
  have hCeq (i j : ι) : (fun dir : ScalarSphere ι=>C i j (dir:E))=fun dir : ScalarSphere ι=>inner ℝ (angularRotation i j f (r • (dir:E))) (angularRotation i j g (r • (dir:E))) := by
    funext dir
    have hdir : ‖(dir:E)‖=1 := by simpa [mem_sphere,dist_zero_right] using dir.property
    have hnz : (dir:E)≠0 := norm_ne_zero_iff.1 (by rw [hdir];norm_num)
    unfold C F G
    rw [scalarSphereSlice_rotation_local hU hf hnz (hr _ hnz),scalarSphereSlice_rotation_local hU hg hnz (hr _ hnz)]
    simp [scalarSpherePoint,hdir]
  rw [hAeq] at hSphere
  simp_rw [hCeq] at hSphere
  exact hSphere

end MolecularGround
