module

public import MolecularGround.Eigenvectors

/-!
# Partial derivatives

Rules for the partial derivatives of functions of finitely many real variables: products, second
derivatives, the Laplacian as a sum, and integration by parts.
-/

open MeasureTheory
open scoped ContDiff Laplacian InnerProductSpace

public section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]

section Algebra

variable [NormedSpace ℝ F] {f g : EuclideanSpace ℝ ι → F} {a : EuclideanSpace ℝ ι → ℝ}
  {x : EuclideanSpace ℝ ι}

lemma partialDeriv_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : ι) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp [partialDeriv, fderiv_fun_add hf hg]

lemma partialDeriv_sum {κ : Type*} {s : Finset κ} {f : κ → EuclideanSpace ℝ ι → F}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : ι) :
    partialDeriv i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  simp [partialDeriv, fderiv_fun_sum hf]

lemma partialDeriv_smul (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) (i : ι) :
    partialDeriv i (fun y => a y • f y) x =
      a x • partialDeriv i f x + partialDeriv i a x • f x := by
  simp [partialDeriv, fderiv_fun_smul ha hf]

lemma partialDeriv_mul {b : EuclideanSpace ℝ ι → ℝ} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (i : ι) :
    partialDeriv i (fun y => a y * b y) x = a x * partialDeriv i b x + partialDeriv i a x * b x :=
  partialDeriv_smul ha hb i

lemma partialDeriv_norm {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) (i : ι) :
    partialDeriv i (fun x : EuclideanSpace ℝ ι => ‖x‖) x = x i / ‖x‖ := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ ι => ‖x‖) x :=
    (contDiffAt_norm ℝ hx).differentiableAt (n := 1) one_ne_zero
  have h2 : partialDeriv i (fun x : EuclideanSpace ℝ ι => ‖x‖ * ‖x‖) x = 2 * x i := by
    have h3 : (fun x : EuclideanSpace ℝ ι => ‖x‖ * ‖x‖) = fun x => ‖x‖ ^ 2 := by
      ext x
      ring
    rw [h3, partialDeriv, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
    simp [EuclideanSpace.inner_single_right]
  rw [partialDeriv_mul h1 h1] at h2
  rw [eq_div_iff hr]
  linarith

lemma partialDeriv_comp_smul (c : ℝ) (f : EuclideanSpace ℝ ι → F) (i : ι)
    (x : EuclideanSpace ℝ ι) :
    partialDeriv i (fun y => f (c • y)) x = c • partialDeriv i f (c • x) := by
  rw [partialDeriv, fderiv_comp_smul, smul_apply, partialDeriv]

lemma partialDeriv_exp (ha : DifferentiableAt ℝ a x) (i : ι) :
    partialDeriv i (fun y => Real.exp (a y)) x = Real.exp (a x) * partialDeriv i a x := by
  simp [partialDeriv, fderiv_exp ha]

/-- The derivative along a vector is the sum over its coordinates. -/
lemma fderiv_apply_eq_sum (f : EuclideanSpace ℝ ι → F) (x v : EuclideanSpace ℝ ι) :
    fderiv ℝ f x v = ∑ i, v i • partialDeriv i f x := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [partialDeriv]

lemma gradient_apply (a : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    gradient a x i = partialDeriv i a x := by
  have h : ⟪gradient a x, EuclideanSpace.single i 1⟫_ℝ = partialDeriv i a x := inner_gradient_left
  rw [← h, EuclideanSpace.inner_single_right]
  simp

end Algebra

section Smooth

variable [NormedSpace ℝ F] {f : EuclideanSpace ℝ ι → F}

lemma contDiff_partialDeriv (hf : ContDiff ℝ ∞ f) (i : ι) : ContDiff ℝ ∞ (partialDeriv i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma contDiffOn_partialDeriv {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (i : ι) : ContDiffOn ℝ ∞ (partialDeriv i f) Ω :=
  (hf.fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply contDiffOn_const

omit [Fintype ι] in
lemma partialDeriv_eq_zero_of_notMem {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K)
    (hf : ∀ x ∉ K, f x = 0) (i : ι) : ∀ x ∉ K, partialDeriv i f x = 0 := by
  intro x hx
  have h : f =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using hf y hy
  simp [partialDeriv, h.fderiv_eq]

omit [DecidableEq ι] in
lemma laplacian_eq_zero_of_notMem_tsupport {x : EuclideanSpace ℝ ι} (hx : x ∉ tsupport f) :
    Δ f x = 0 := by
  rw [(InnerProductSpace.laplacian_congr_nhds
    (notMem_tsupport_iff_eventuallyEq.1 hx)).eq_of_nhds]
  exact congrFun (InnerProductSpace.laplacian_const (c := 0)) x

omit [Fintype ι] in
lemma partialDeriv_eq_zero_of_notMem_tsupport {x : EuclideanSpace ℝ ι} (hx : x ∉ tsupport f)
    (i : ι) : partialDeriv i f x = 0 := by
  simp [partialDeriv, fderiv_of_notMem_tsupport ℝ hx]

omit [Fintype ι] in
lemma tsupport_partialDeriv (f : EuclideanSpace ℝ ι → F) (i : ι) :
    tsupport (partialDeriv i f) ⊆ tsupport f :=
  closure_minimal (fun _ hx => by_contra fun h => hx (partialDeriv_eq_zero_of_notMem_tsupport h i))
    (isClosed_tsupport f)

protected lemma IsTest.partialDeriv (hf : IsTest f) (i : ι) : IsTest (partialDeriv i f) where
  smooth := contDiff_partialDeriv hf.smooth i
  compact := hf.compact.fderiv_apply ℝ _

omit [DecidableEq ι] in
lemma IsTest.smul {a : EuclideanSpace ℝ ι → ℝ} (ha : ContDiff ℝ ∞ a) (hf : IsTest f) :
    IsTest fun x => a x • f x where
  smooth := ha.smul hf.smooth
  compact := hf.compact.smul_left

omit [DecidableEq ι] in
lemma IsTest.memLp (hf : IsTest f) : MemLp f 2 volume :=
  hf.smooth.continuous.memLp_of_hasCompactSupport hf.compact

omit [DecidableEq ι] in
lemma IsTest.integrable_smul {η : EuclideanSpace ℝ ι → ℝ} (hη : IsTest η) (hf : MemLp f 2 volume) :
    Integrable fun x => η x • f x :=
  (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    hη.smooth.continuous hη.compact

/-- Partial derivatives commute. -/
lemma partialDeriv_comm (hf : ContDiff ℝ ∞ f) (i j : ι) (x : EuclideanSpace ℝ ι) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h : ∀ i j, MolecularGround.partialDeriv i (MolecularGround.partialDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j
    unfold MolecularGround.partialDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- The Laplacian is the sum of the second partial derivatives. -/
lemma laplacian_eq_sum_partialDeriv (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ ι) :
    Δ f x = ∑ i, partialDeriv i (partialDeriv i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun ι ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold MolecularGround.partialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const _), iteratedFDeriv_two_apply]
  simp

lemma contDiff_laplacian (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Δ f) := by
  have h : Δ f = fun x => ∑ i, partialDeriv i (partialDeriv i f) x :=
    funext (laplacian_eq_sum_partialDeriv hf)
  rw [h]
  exact ContDiff.sum fun i _ => contDiff_partialDeriv (contDiff_partialDeriv hf i) i

lemma IsTest.laplacian (hf : IsTest f) : IsTest (Δ f) :=
  ⟨contDiff_laplacian hf.smooth, HasCompactSupport.intro hf.compact.isCompact fun _ hx =>
    laplacian_eq_zero_of_notMem_tsupport hx⟩

/-- A partial derivative commutes with the Laplacian. -/
lemma partialDeriv_laplacian (hf : ContDiff ℝ ∞ f) (a : ι) :
    partialDeriv a (Δ f) = Δ (partialDeriv a f) := by
  ext x
  rw [laplacian_eq_sum_partialDeriv (contDiff_partialDeriv hf a),
    show Δ f = fun x => ∑ i, partialDeriv i (partialDeriv i f) x
      from funext (laplacian_eq_sum_partialDeriv hf),
    partialDeriv_sum fun i _ =>
      (contDiff_partialDeriv (contDiff_partialDeriv hf i) i).differentiable (by simp) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialDeriv_comm (contDiff_partialDeriv hf i)]
  congr 1
  ext y
  exact partialDeriv_comm hf a i y

lemma laplacian_exp {F : EuclideanSpace ℝ ι → ℝ} (hF : ContDiff ℝ ∞ F) (x : EuclideanSpace ℝ ι) :
    Δ (fun y => Real.exp (F y)) x =
      Real.exp (F x) * (Δ F x + ∑ i, partialDeriv i F x ^ 2) := by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have he : ContDiff ℝ ∞ fun y => Real.exp (F y) := Real.contDiff_exp.comp hF
  rw [laplacian_eq_sum_partialDeriv he, laplacian_eq_sum_partialDeriv hF,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : partialDeriv i (fun y => Real.exp (F y)) =
      fun y => Real.exp (F y) * partialDeriv i F y := funext fun y => partialDeriv_exp (hd y) i
  rw [h1, partialDeriv_mul (he.differentiable (by simp) x)
    ((contDiff_partialDeriv hF i).differentiable (by simp) x), partialDeriv_exp (hd x)]
  ring

end Smooth

section Inner

variable [InnerProductSpace ℝ F]

/-- Integration by parts for vector-valued functions. -/
lemma integral_inner_partialDeriv {f g : EuclideanSpace ℝ ι → F} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : ι)
    (h1 : Integrable fun x => ⟪partialDeriv i f x, g x⟫_ℝ)
    (h2 : Integrable fun x => ⟪f x, partialDeriv i g x⟫_ℝ)
    (h3 : Integrable fun x => ⟪f x, g x⟫_ℝ) :
    ∫ x, ⟪f x, partialDeriv i g x⟫_ℝ = -∫ x, ⟪partialDeriv i f x, g x⟫_ℝ :=
  integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (B := innerSL ℝ)
    (v := EuclideanSpace.single i 1) h1 h2 h3
    (fun x _ => (hf x).hasFDerivAt.hasLineDerivAt _)
    (fun x _ => (hg x).hasFDerivAt.hasLineDerivAt _)

end Inner

end MolecularGround
