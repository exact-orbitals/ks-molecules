module
public import MolecularGround.Analysis.PairInnerValueSpan
public import MolecularGround.Analysis.OneElectronPolynomialWeight
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- A finite separated multiplier family sends the span of a fixed finite
one-electron basis into one finite weighted span uniformly in the tag
coordinate. The choice of source index need not be finite. -/
theorem IsSplit.exists_weighted_mulSpan {m : ℕ} {C : Set (Config m)} {k : ℝ}
    {M : Config m → Config 1 → ℂ} (hM : IsSplit C k M)
    {N : ℕ} (v : Fin N → R3→ℂ) {t ε : ℝ} (hε : 0<ε)
    (hv : ∀ a, HasWeight (t+ε) (v a)) :
    ∃ R : ℕ, ∃ b : Fin R → R3→ℂ, (∀ a, HasWeight t (b a)) ∧
      ∀ X∈C, ∀ (u : R3→ℂ), u∈Submodule.span ℂ (Set.range v) →
        (fun y=>M X (oneConfig y)*u y)∈Submodule.span ℂ (Set.range b) := by
  classical
  obtain ⟨ι,hι,f,g,hf,hg,he⟩ := hM
  let e := Fintype.equivFin (ι × Fin N)
  let b (a : Fin (Fintype.card (ι × Fin N))) : R3→ℂ :=
    fun y=>g (e.symm a).1 (oneConfig y)*v (e.symm a).2 y
  refine ⟨_,b,fun a=>?_,fun X hX u hu=>?_⟩
  · obtain ⟨K,p,hK⟩ := (hg (e.symm a).1).2
    apply (hv (e.symm a).2).polynomial_mul hε (abs_nonneg K)
      (((hg (e.symm a).1).1.comp oneConfig.continuous).aestronglyMeasurable)
      (p:=p)
    intro y
    refine (hK (oneConfig y)).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  · let V := Submodule.span ℂ (Set.range b)
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
    have hsum : (fun y=>M X (oneConfig y)*u y)=
        ∑ a : ι × Fin N, ((f a.1 X:ℂ)*c a.2) • b (e a) := by
      funext y
      rw [he X hX,←hc]
      simp only [b,Equiv.symm_apply_apply,Fintype.sum_prod_type,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul,Complex.real_smul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum]
    exact V.sum_mem fun a _=>V.smul_mem _ (Submodule.subset_span ⟨e a,rfl⟩)

end MolecularGround
