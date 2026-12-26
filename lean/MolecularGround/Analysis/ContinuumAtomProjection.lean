module

public import MolecularGround.Analysis.ContinuumEnergyMeasure

/-! # A scalar spectral atom is an orthogonal eigenprojection

Rational CFC filters select a single eigenvalue strongly. Their limiting scalar
quadratic pairings are therefore exactly the scalar measures' atoms. The proof
does not require finite-dimensionality or an isolated eigenvalue.
-/

open Filter Topology MeasureTheory Set
open scoped CStarAlgebra InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The orthogonal projection onto the eigenspace of the bounded operator at r. -/
def continuumAtomProjection (B : H →L[ℂ] H) (r : ℝ) : H →L[ℂ] H := by
  let S := B - r • ContinuousLinearMap.id ℂ H
  let K := S.toLinearMap.ker
  letI : IsClosed (K : Set H) := S.isClosed_ker
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  exact K.starProjection

/-- The rational atom filter is exactly the identity on the eigenspace. -/
theorem continuumAtomFilter_on_eigenvector (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (r : ℝ) (n : ℕ) (v : H) (hv : (B - r • ContinuousLinearMap.id ℂ H) v = 0) :
    (cfc (continuumAtomFilter r n) B) v = v := by
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  let g : ℝ → ℝ := fun x => -N^2*(x-r)*continuumAtomFilter r n x
  have hg : Continuous g :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).mul (continuumAtomFilter_continuous r n))
  have hpoint : ∀ x, continuumAtomFilter r n x - 1 = g x * (x-r) := by
    intro x
    unfold g continuumAtomFilter
    change (1+N^2*(x-r)^2)⁻¹-1 = -N^2*(x-r)*(1+N^2*(x-r)^2)⁻¹*(x-r)
    field_simp [show 0 < 1+N^2*(x-r)^2 by positivity]
    ring
  have hOp : cfc (continuumAtomFilter r n) B - (ContinuousLinearMap.id ℂ H) =
      cfc g B * (B - r • ContinuousLinearMap.id ℂ H) := by
    rw [← continuum_shift_cfc B hB r, ← cfc_mul g (fun x => x-r) B
      hg.continuousOn (continuous_id.sub continuous_const).continuousOn]
    have h := cfc_congr (a:=B) (f:=fun x=>continuumAtomFilter r n x - 1)
      (g:=fun x=>g x*(x-r)) (fun x _ => hpoint x)
    rw [cfc_sub (continuumAtomFilter r n) (fun _ => 1) B
      (continuumAtomFilter_continuous r n).continuousOn continuous_const.continuousOn,
      cfc_const 1 B hB, map_one] at h
    exact h
  have h := congrArg (fun A : H →L[ℂ] H => A v) hOp
  change (cfc (continuumAtomFilter r n) B) v - v =
    (cfc g B) ((B - r • ContinuousLinearMap.id ℂ H) v) at h
  rw [hv, map_zero] at h
  exact sub_eq_zero.mp h

/-- The range's orthogonal complement is exactly the kernel for a self-adjoint operator. -/
theorem continuum_selfAdjoint_range_orthogonal (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) :
    S.toLinearMap.rangeᗮ = S.toLinearMap.ker := by
  ext v
  constructor
  · intro hv
    have h := (Submodule.mem_orthogonal S.toLinearMap.range v).1 hv (S (S v)) ⟨S v,rfl⟩
    rw [← S.adjoint_inner_right, hS.adjoint_eq, inner_self_eq_zero] at h
    exact h
  · intro hv
    apply (Submodule.mem_orthogonal _ v).2
    rintro _ ⟨x,rfl⟩
    change inner ℂ (S x) v = 0
    rw [← S.adjoint_inner_right, hS.adjoint_eq]
    change S v = 0 at hv
    rw [hv, inner_zero_right]

/-- Rational CFC atom filters converge strongly to the orthogonal projection onto the
eigenspace, even if the eigenvalue is not isolated. -/
theorem continuumAtomFilter_strong_projection (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (r : ℝ) (u : H) :
    Tendsto (fun n : ℕ => (cfc (continuumAtomFilter r n) B) u) atTop
      (𝓝 (continuumAtomProjection B r u)) := by
  let S := B - r • ContinuousLinearMap.id ℂ H
  have hS : IsSelfAdjoint S := by
    change IsSelfAdjoint (B - r • ContinuousLinearMap.id ℂ H)
    rw [← continuum_shift_cfc B hB r]
    have hc : Continuous (fun x : ℝ => x-r) := continuous_id.sub continuous_const
    rw [cfc_apply (fun x : ℝ => x-r) B hB hc.continuousOn]
    exact continuum_cfcHom_selfAdjoint _ _ _
  let K := S.toLinearMap.ker
  letI : IsClosed (K : Set H) := S.isClosed_ker
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  let v := K.starProjection u
  have hv : S v = 0 := (K.orthogonalProjectionOnto u).property
  let y := u-v
  have hyOrth : y ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hy : y ∈ closure (Set.range S) := by
    change y ∈ closure (S.toLinearMap.range : Set H)
    rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure,
      continuum_selfAdjoint_range_orthogonal S hS]
    exact hyOrth
  have ht := strong_zero_on_closure_range S (fun n : ℕ => cfc (continuumAtomFilter r n) B)
    1 zero_le_one (Eventually.of_forall (continuumAtomFilter_cfc_norm_le B r)) 
    (continuumAtomFilter_tendsto_shift B hB r) y hy
  have hsum := ht.add (tendsto_const_nhds (x:=v) (f:=atTop))
  change Tendsto (fun n : ℕ => (cfc (continuumAtomFilter r n) B) u) atTop (𝓝 v)
  rw [zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  rw [← continuumAtomFilter_on_eigenvector B hB r n v hv, ← map_add]
  congr 1
  exact sub_add_cancel u v

/-- Scalar atom-filter limit (pointwise). -/
theorem continuumAtomFilter_tendsto (r x : ℝ) :
    Tendsto (fun n : ℕ => continuumAtomFilter r n x) atTop (𝓝 (if x=r then 1 else 0)) := by
  by_cases hx : x=r
  · subst x
    simp [continuumAtomFilter]
  · rw [if_neg hx]
    have hxx : 0 < (x-r)^2 := by positivity
    have hbound : ∀ n : ℕ, ‖continuumAtomFilter r n x‖ ≤
        (((n+1 : ℕ) : ℝ)⁻¹)^2 * ((x-r)^2)⁻¹ := by
      intro n
      rw [Real.norm_of_nonneg (continuumAtomFilter_nonneg r n x)]
      unfold continuumAtomFilter
      calc
        _ ≤ (((n+1 : ℕ) : ℝ)^2 * (x-r)^2)⁻¹ := by
          apply (inv_le_inv₀ (by positivity) (by positivity)).2
          linarith
        _ = _ := by rw [mul_inv_rev, mul_comm, inv_pow]
    apply squeeze_zero_norm hbound
    have hNat : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa using ((tendsto_inv_atTop_zero.comp hNat).pow 2).mul tendsto_const_nhds

/-- The scalar spectral atom equals the quadratic matrix element of the orthogonal
projection onto the bounded operator's eigenspace. -/
theorem continuumSpectralMeasure_atom_eq_projection (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (r : ℝ) (u : H) :
    (continuumSpectralMeasure B hB u).real {x | (x : ℝ) = r} =
      (inner ℂ u (continuumAtomProjection B r u)).re := by
  letI : CompactSpace (↑(spectrum ℝ B)) := isCompact_iff_compactSpace.mp (spectrum.isCompact B)
  let μ := continuumSpectralMeasure B hB u
  letI : IsFiniteMeasure μ := continuumSpectralMeasure_finite B hB u
  let A : Set (↑(spectrum ℝ B)) := {x | (x : ℝ)=r}
  have hA : MeasurableSet A := (isClosed_eq continuous_subtype_val continuous_const).measurableSet
  have ht₁ : Tendsto (fun n : ℕ => ∫ x : ↑(spectrum ℝ B), continuumAtomFilter r n x ∂μ)
      atTop (𝓝 (μ.real A)) := by
    have h := tendsto_integral_of_dominated_convergence (μ:=μ)
      (F:=fun n x => continuumAtomFilter r n (x : ℝ))
      (f:=A.indicator fun _ => (1:ℝ)) (fun _ => (1 : ℝ))
      (fun n => ((continuumAtomFilter_continuous r n).comp continuous_subtype_val).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (continuumAtomFilter_nonneg r n x)]
        exact continuumAtomFilter_le_one r n x)
      (Eventually.of_forall fun x => by
        have ht := continuumAtomFilter_tendsto r (x : ℝ)
        by_cases hx : (x : ℝ)=r
        · simpa [A, hx] using ht
        · simpa [A, hx] using ht)
    rw [integral_indicator hA, integral_const, Measure.real, Measure.restrict_apply_univ,
      smul_eq_mul, mul_one] at h
    exact h
  have ht₂ := continuumAtomFilter_strong_projection B hB r u
  have ht₃ : Tendsto (fun n : ℕ => (inner ℂ u ((cfc (continuumAtomFilter r n) B) u)).re) atTop
      (𝓝 (inner ℂ u (continuumAtomProjection B r u)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner ht₂)
  have h : ∀ n, (inner ℂ u ((cfc (continuumAtomFilter r n) B) u)).re =
      ∫ x : ↑(spectrum ℝ B), continuumAtomFilter r n x ∂μ :=
    fun n => (continuumSpectralMeasure_continuous_integral B hB u _ (continuumAtomFilter_continuous r n)).symm
  have ht₄ := ht₃.congr' (Eventually.of_forall h)
  exact tendsto_nhds_unique ht₁ ht₄

/-- The bounded atom projection is self-adjoint. -/
theorem continuumAtomProjection_selfAdjoint (B : H →L[ℂ] H) (r : ℝ) :
    IsSelfAdjoint (continuumAtomProjection B r) := by
  unfold continuumAtomProjection
  exact isSelfAdjoint_starProjection _

/-- A physical energy atom is the corresponding real bounded-inverse spectral atom. -/
theorem continuumEnergyMeasure_atom (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (c : ℝ) (b : ℝ) (u : H) :
    (continuumEnergyMeasure B hB c u).real {b} =
      (continuumSpectralMeasure B hB u).real {x | (x : ℝ) = (b+c)⁻¹} := by
  unfold continuumEnergyMeasure Measure.real
  have hm : Measurable (fun x : ↑(spectrum ℝ B) => continuumEnergyMap c (x : ℝ)) :=
    (continuumEnergyMap_measurable c).comp continuous_subtype_val.measurable
  rw [Measure.map_apply hm (measurableSet_singleton b)]
  congr 2
  ext x
  change ((x : ℝ)⁻¹-c = b) ↔ (x : ℝ) = (b+c)⁻¹
  rw [sub_eq_iff_eq_add]
  constructor
  · intro h
    simpa only [inv_inv] using congrArg Inv.inv h
  · intro h
    simpa only [inv_inv] using congrArg Inv.inv h

/-- The physical energy atom is the quadratic pairing with the exact bounded-inverse
eigenspace projection. -/
theorem continuumEnergyMeasure_atom_eq_projection (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (c b : ℝ) (u : H) :
    (continuumEnergyMeasure B hB c u).real {b} =
      (inner ℂ u (continuumAtomProjection B (b+c)⁻¹ u)).re := by
  rw [continuumEnergyMeasure_atom, continuumSpectralMeasure_atom_eq_projection]

/-- The scalar mixed energy-atom coefficient equals the matrix element of the projection onto the
eigenspace of the bounded inverse. So it is linear in the second vector. -/
theorem continuumEnergyMeasure_cross_atom_eq_projection (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (c b : ℝ) (g u : H) :
    inner ℂ g (continuumAtomProjection B (b+c)⁻¹ u) =
      ⟨((continuumEnergyMeasure B hB c (g+u)).real {b} -
        (continuumEnergyMeasure B hB c (g-u)).real {b}) / 4,
        -((continuumEnergyMeasure B hB c (g+Complex.I • u)).real {b} -
        (continuumEnergyMeasure B hB c (g-Complex.I • u)).real {b}) / 4⟩ := by
  simp only [continuumEnergyMeasure_atom_eq_projection]
  exact continuum_quadratic_polarization _ (continuumAtomProjection_selfAdjoint _ _) g u

/-- The projection value belongs to the bounded eigenspace. -/
theorem continuumAtomProjection_mem (B : H →L[ℂ] H) (r : ℝ) (u : H) :
    (B-r • ContinuousLinearMap.id ℂ H) (continuumAtomProjection B r u) = 0 := by
  let S := B-r • ContinuousLinearMap.id ℂ H
  let K := S.toLinearMap.ker
  letI : IsClosed (K : Set H) := S.isClosed_ker
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  change S (K.starProjection u) = 0
  exact (K.orthogonalProjectionOnto u).property

/-- Orthogonal remainder for the exact bounded eigenspace projection. -/
theorem continuumAtomProjection_sub_mem_orthogonal (B : H →L[ℂ] H) (r : ℝ) (u : H) :
    u-continuumAtomProjection B r u ∈ (B-r • ContinuousLinearMap.id ℂ H).toLinearMap.kerᗮ := by
  let S := B-r • ContinuousLinearMap.id ℂ H
  let K := S.toLinearMap.ker
  letI : IsClosed (K : Set H) := S.isClosed_ker
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  change u-K.starProjection u ∈ Kᗮ
  exact Submodule.sub_starProjection_mem_orthogonal u

theorem continuumAtomProjection_zero_of_injective (B : H →L[ℂ] H) (r : ℝ)
    (hinj : Function.Injective (B-r • ContinuousLinearMap.id ℂ H)) (u : H) :
    continuumAtomProjection B r u = 0 := by
  apply hinj
  rw [continuumAtomProjection_mem, map_zero]

end MolecularGround
