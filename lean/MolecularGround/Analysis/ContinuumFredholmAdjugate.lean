module

public import MolecularGround.Analysis.ContinuumFredholmLocal

/-! The finite-dimensional adjugate is an analytic polynomial numerator for the compressed inverse.
So the inverse of `I - K` is meromorphic, with a scalar determinant as the denominator. -/

@[expose] public noncomputable section

namespace MolecularGround

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

/-- Basis-independent adjugate operator, defined through a fixed basis. -/
def continuumAdjugate (D : V →L[ℂ] V) : V →L[ℂ] V := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  letI : Fintype (Module.Free.ChooseBasisIndex ℂ V) := Fintype.ofFinite _
  exact ((Matrix.toLin b b) (((LinearMap.toMatrix b b) D.toLinearMap).adjugate)).toContinuousLinearMap

theorem continuum_mul_adjugate (D : V →L[ℂ] V) :
    D * continuumAdjugate D = LinearMap.det D.toLinearMap • 1 := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  letI : Fintype (Module.Free.ChooseBasisIndex ℂ V) := Fintype.ofFinite _
  let M := (LinearMap.toMatrix b b) D.toLinearMap
  have h := congrArg (Matrix.toLin b b) (Matrix.mul_adjugate M)
  change (Matrix.toLin b b) (M * M.adjugate) = (Matrix.toLin b b) (M.det • 1) at h
  rw [Matrix.toLin_mul b b b, (Matrix.toLin b b).map_smul, Matrix.toLin_one] at h
  have hM : (Matrix.toLin b b) M = D.toLinearMap := Matrix.toLin_toMatrix b b _
  rw [hM] at h
  have hdet : M.det = LinearMap.det D.toLinearMap := LinearMap.det_toMatrix b _
  rw [hdet] at h
  apply ContinuousLinearMap.coe_injective
  exact h

/-- Inverse where determinant is nonzero, expressed through a single scalar. -/
theorem continuum_inverse_eq_adjugate (D : V →L[ℂ] V) (hD : IsUnit D) :
    Ring.inverse D = (LinearMap.det D.toLinearMap)⁻¹ • continuumAdjugate D := by
  let d := LinearMap.det D.toLinearMap
  have hd : d ≠ 0 := (continuum_det_nonzero_isUnit D).1 hD
  have h : D * (d⁻¹ • continuumAdjugate D) = 1 := by
    rw [mul_smul_comm, continuum_mul_adjugate]
    change d⁻¹ • (d • (1:V →L[ℂ] V)) = 1
    rw [smul_smul,inv_mul_cancel₀ hd,one_smul]
  calc
    Ring.inverse D = Ring.inverse D * (D * (d⁻¹ • continuumAdjugate D)) := by rw [h,mul_one]
    _ = _ := by rw [← mul_assoc,Ring.inverse_mul_cancel _ hD,one_mul]

private theorem continuum_adj_detEntry_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℂ → Matrix ι ι ℂ) (z : ℂ)
    (hM : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) z) :
    DifferentiableAt ℂ (fun w => (M w).det) z := by
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ hσ
  apply DifferentiableAt.fun_mul (differentiableAt_const _)
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hM (σ a) a).fun_mul ih

theorem continuumAdjugate_differentiableAt (D : ℂ → V →L[ℂ] V) (z : ℂ)
    (hD : DifferentiableAt ℂ D z) :
    DifferentiableAt ℂ (fun w => continuumAdjugate (D w)) z := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℂ V
  let b := Module.Free.chooseBasis ℂ V
  letI : Fintype ι := Fintype.ofFinite ι
  let M : ℂ → Matrix ι ι ℂ := fun w => (LinearMap.toMatrix b b) (D w).toLinearMap
  have hM (i j : ι) : DifferentiableAt ℂ (fun w => M w i j) z := by
    let C : V →L[ℂ] ℂ := (b.coord i).toContinuousLinearMap
    have h := hD.clm_apply (differentiableAt_const (b j))
    have h' := (differentiableAt_const C).clm_apply h
    convert h' using 1
    funext w
    simp [M,C,LinearMap.toMatrix_apply,Module.Basis.coord_apply]
  have hadj (i j : ι) : DifferentiableAt ℂ (fun w => (M w).adjugate i j) z := by
    simp_rw [Matrix.adjugate_apply]
    apply continuum_adj_detEntry_diff
    intro k l
    simp_rw [Matrix.updateRow_apply]
    by_cases he : k=j
    · simp [he]
    · simpa [he] using hM k l
  have hA : DifferentiableAt ℂ (fun w => fun i j : ι => (M w).adjugate i j) z := by
    apply differentiableAt_pi.2
    intro i
    apply differentiableAt_pi.2
    exact hadj i
  let L : (ι → ι → ℂ) →ₗ[ℂ] (V →L[ℂ] V) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toLin b b).toLinearMap
  let Lc : (ι → ι → ℂ) →L[ℂ] (V →L[ℂ] V) := L.toContinuousLinearMap
  have h := (Lc.differentiableAt (x := (fun i j : ι => (M z).adjugate i j))).comp z hA
  convert h using 1
  funext w
  rfl

end MolecularGround
