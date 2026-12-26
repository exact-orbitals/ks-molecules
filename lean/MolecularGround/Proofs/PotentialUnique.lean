module

public import MolecularGround.Analysis.CommonGround
public import MolecularGround.Analysis.GroundBlock
public import MolecularGround.Statements.Potential

/-!
# Uniqueness of the potential

Let `v` and `v'` represent the same continuous density, and let `γ` be a ground state in `v` with
the orbital equations. Then `γ` is also a ground state in `v'`
(`DensityMatrix.isGround_of_common_density`). So a finite set of its orbitals `φᵢ` spans a space
that is invariant under the operator of `v'`, and by the orbital equations it is invariant under the
operator of `v`. The difference gives `(v' - v) φᵢ = ∑ⱼ Mᵢⱼ φⱼ` with a constant matrix `M`. Hence
almost every value of `v' - v` is one of finitely many eigenvalues of `M`. One of the `φᵢ` has no
zero, so `v' - v` is continuous, and it is a constant.
-/

open MeasureTheory Filter Topology UniformSpace
open scoped ContDiff ENNReal InnerProductSpace

public section

namespace MolecularGround

/-- If the multiplication by `w` maps the span of finitely many continuous functions to itself, and
one of them has no zero, then `w` is a constant. -/
lemma ae_const_of_mul {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ)
    {φ : I → R3 → ℝ} {w : R3 → ℝ} (hφ : ∀ i, Continuous (φ i)) (j : I) (hj : ∀ x, φ j x ≠ 0)
    (h : ∀ i, ∀ᵐ x, w x * φ i x = ∑ k, M i k * φ k x) : ∃ c : ℝ, w =ᵐ[volume] fun _ => c := by
  let z : R3 → ℝ := fun x => (∑ k, M j k * φ k x) / φ j x
  have hz : Continuous z :=
    (continuous_finsetSum _ fun k _ => continuous_const.mul (hφ k)).div (hφ j) hj
  have h1 : w =ᵐ[volume] z := (h j).mono fun x hx => (eq_div_iff (hj x)).2 hx
  have hs := Module.End.finite_hasEigenvalue (Matrix.toLin' M)
  have h2 : z ⁻¹' {t | Module.End.HasEigenvalue (Matrix.toLin' M) t} = Set.univ := by
    refine ((hs.isClosed.preimage hz).ae_eq_univ_iff_eq (μ := volume)).1
      (eventuallyEqSet_univ.2 ?_)
    filter_upwards [h1, eventually_all.2 h] with x hx hM
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun i => φ i x)
      ⟨Module.End.mem_eigenspace_iff.2 (funext fun i => ?_), fun h0 => hj x (congr_fun h0 j)⟩
    simpa [Matrix.mulVec, dotProduct, ← hx] using (hM i).symm
  have h3 := hs.countable.isTotallyDisconnected _ (Set.image_subset_iff.2 h2.ge)
    (isPreconnected_univ.image z hz.continuousOn)
  exact ⟨z 0, h1.trans (.of_forall fun x => h3 ⟨x, trivial, rfl⟩ ⟨0, trivial, rfl⟩)⟩

/-- **Uniqueness of the potential.** -/
theorem potentialUnique : PotentialUnique := by
  intro mol N ρ v v' γ g F ε μ hc hv hG h _ hφ ⟨i₀, h0, p₀, hp₀, hpφ₀, hz⟩ hv'
    ⟨η, hη, hρη, T', hT'⟩
  have hT : γ.HasKineticEnergy _ := ⟨g, h.gradient, by
    simpa only [Real.norm_eq_abs, sq_abs] using h.kinetic.hasSum⟩
  let d := formDataOfInC2 v' hv'
  obtain ⟨y, G, h0G, hG, hy⟩ := DensityMatrix.IsGround.exists_block d
    (DensityMatrix.isGround_of_common_density h.density hρη hc hv hv' hG hη hT hT') h0
  choose! p hp hpφ using hφ
  let M : Matrix G G ℝ := fun i j => ⟪y i, y j⟫_ℝ - if i = j then ε i + d.shift else 0
  have hw : LocallyIntegrable (fun x => v' x - v x) volume :=
    hv'.locallyIntegrable.sub hv.locallyIntegrable
  suffices hM : ∀ i : G, ∀ᵐ x, (v' x - v x) * p i x = ∑ j, M i j * p j x by
    obtain ⟨c, hc'⟩ := ae_const_of_mul M (fun i => hp i (hG i i.2).1) ⟨i₀, h0G⟩ (fun x => by
      rw [((hp i₀ h0).ae_eq_iff_eq volume hp₀).1 ((hpφ i₀ h0).trans hpφ₀.symm)]
      exact hz x) hM
    exact ⟨c, hc'.mono fun x hx => by linarith⟩
  intro i
  have hi := (hG i i.2).1
  have hpi : ∀ (a : R3 → ℝ) (j : G), ∫ x, a x * γ.orbital j x = ∫ x, a x * p j x := fun a j =>
    integral_congr_ae ((hpφ j (hG j j.2).1).mono fun x hx => by simp only [hx])
  refine ae_eq_of_integral_contDiff_smul_eq (hw.mul_continuous (hp i hi))
    (continuous_finsetSum _ fun (j : G) _ => continuous_const.mul
      (hp j (hG j j.2).1)).locallyIntegrable fun a ha hca => ?_
  have hL := IsLocalH1.of_hasH1Gradient (h.gradient i hi) (h.density.locallyMemLp_orbital hc hi)
  have ha' : IsLocalH1 Set.univ a fun k => partialDeriv k a := .of_contDiff ha
  have hm := (ha'.mul isOpen_univ hL).memLp_top hca.mul_right
  -- the equation in the potential `v'` and the equation in the potential `v`
  let t : d.Test := ⟨a, ha, hca⟩
  have e1 := hy i i.2 (t : Completion d.Test)
  have e2 := h.equation i hi a _ (ha'.memLp_top hca) hca (ha'.hasH1Gradient hca)
  rw [d.inner_test hL (hG i i.2).2] at e1
  have e3 := (integral_formDensity hv'.locallyIntegrable (-d.shift) ha' hca hL).2.symm.trans e1
  have e4 : ∀ j ∈ G, ⟪d.formEmbed (t : Completion d.Test), d.formEmbed (y j)⟫_ℝ =
      ∫ x, a x * γ.orbital j x := fun j hj => by
    rw [d.formEmbed_coe, inner_eq_integral_of_ae (d.testEmbedding_ae t) (hG j hj).2]
    simp only [Real.inner_apply]
    rfl
  rw [Finset.sum_congr rfl fun j hj => by rw [e4 j hj], ← Finset.sum_coe_sort] at e3
  have e5 := integral_sub (integrable_mul_of_bounded hv'.locallyIntegrable hm hca.mul_right)
    (integrable_mul_of_bounded hv.locallyIntegrable hm hca.mul_right)
  have i1 : ∀ j : G, Integrable fun x => M i j * (a x * p j x) := fun j =>
    ((hp j (hG j j.2).1).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      ha.continuous hca).const_mul (M i j)
  calc ∫ x, a x • ((v' x - v x) * p i x) = ∫ x, a x * ((v' x - v x) * γ.orbital i x) :=
        integral_congr_ae ((hpφ i hi).mono fun x hx => by simp only [hx, smul_eq_mul])
    _ = (∫ x, v' x * (a x * γ.orbital i x)) - ∫ x, v x * (a x * γ.orbital i x) := by
        rw [← e5]
        congr 1
        ext x
        ring
    _ = ∑ j : G, M i j * ∫ x, a x * p j x := by
        simp only [M, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, ← hpi, mul_comm ⟪_, _⟫_ℝ]
        linarith
    _ = ∫ x, a x • ∑ j : G, M i j * p j x := by
        simp only [← integral_const_mul]
        rw [← integral_finsetSum _ fun j _ => i1 j]
        simp only [smul_eq_mul, Finset.mul_sum, mul_left_comm]

end MolecularGround
