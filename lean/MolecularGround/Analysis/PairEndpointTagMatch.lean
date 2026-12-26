module
public import MolecularGround.Analysis.PairEndpointTagAlgebra
open Filter Topology Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1
variable {D d lam : ℝ}

theorem MatchesRight.tagForm {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    {f : 𝓐×ℝ→ℝ→ℂ} (hD : 0<D) (hd : 0<d) (ha : a₀∈pairNonparallel m)
    (hf : G.MatchesRight D d lam f)
    {ι : Type*} [Fintype ι] (v : ι→𝓐) (A B : ι→PairEndpointExpression 𝓐 a₀)
    {aa bb : ι→𝓐×ℝ→ℝ→ℝ} {mm : 𝓐→ℝ}
    {M0 : PairEndpointExpression 𝓐 a₀}
    (hA : ∀ e, ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a₀,0), ∀ τ,
      (A e).shifted lam p τ=(aa e (p.1,d/D*(1-p.2)) τ:ℂ))
    (hB : ∀ e, ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a₀,0), ∀ τ,
      (B e).shifted lam p τ=(bb e (p.1,d/D*(1-p.2)) τ:ℂ))
    (hM : ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a₀,0), ∀ τ,
      M0.shifted lam p τ=(mm p.1:ℂ)) (h : ℕ) :
    ((M0.mul G).sub ((differentialCorrection G D d ha v A B).constMul
      (if h=2 then 1 else 0))).MatchesRight D d lam (fun p τ=>
      mm p.1 • f p τ - if h=2 then (1/2:ℝ) • ∑ e,
        (pairDirectional D d (pairDirectional D d f (v e)) (v e) p τ+
         ((2*aa e p τ) • pairDirectional D d f (v e) p τ+
          (bb e p τ+aa e p τ^2) • f p τ)) else 0) := by
  classical
  have hdir : ∀ e, (G.directionalExpr D d ha (v e)).MatchesRight D d lam (pairDirectional D d f (v e)) :=
    fun e=>hf.directional hD hd ha (v e)
  have hdir2 : ∀ e, ((G.directionalExpr D d ha (v e)).directionalExpr D d ha (v e)).MatchesRight D d lam
      (pairDirectional D d (pairDirectional D d f (v e)) (v e)) :=
    fun e=>(hdir e).directional hD hd ha (v e)
  unfold MatchesRight at hf hdir hdir2 ⊢
  filter_upwards [hf,eventually_all.2 hdir,eventually_all.2 hdir2,eventually_all.2 hA,eventually_all.2 hB,hM,self_mem_nhdsWithin] with p h0 h1 h2 h3 h4 h5 hp τ
  have hu : p.2≠0 := (show 0<p.2 from hp).ne'
  have h3' := fun e=>h3 e τ
  have h4' := fun e=>h4 e τ
  have h5' := h5 τ
  simp only [shifted] at h3' h4' h5'
  simp only [shifted,eval_sub,eval_mul _ _ _ hu,eval_constMul,eval_differentialCorrection _ _ _ _ _ _ _ _ hu,
    h3',h4',h5']
  simp only [h0 τ, h1, h2,Complex.real_smul,shifted]
  split_ifs with hh
  · push_cast
    simp only [Finset.mul_sum,Finset.sum_mul]
    ring_nf
    congr 1
    rw [Finset.mul_sum]

    apply Finset.sum_congr rfl
    intro e _
    ring
  · ring

end MolecularGround.PairEndpointExpression
