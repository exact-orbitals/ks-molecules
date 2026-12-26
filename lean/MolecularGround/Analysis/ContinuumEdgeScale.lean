module
public import MolecularGround.Analysis.ContinuumEdgeExponential
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumEdgeScale (b Smin K R' κ₁ κ₂ : ℝ)
    (hb : 0<b) (hSmin : 0<Smin) (hK : 1<K) (hR' : 0<R') (hκ₁ : 0<κ₁) (hκ₂ : 0<κ₂) :
    ∃ ε : ℝ,0<ε ∧ ε≤κ₁ ∧ ε≤κ₂ ∧ ∀ e : ℝ,0<e → e≤ε →
      let S := b/e
      let T := Real.sqrt S
      Smin≤S ∧ 8*R'≤S ∧ R'≤T ∧ 8*K*T≤S ∧ e*S=b ∧ T=Real.sqrt b/Real.sqrt e := by
  let A := Smin+8*R'+R'^2+(8*K)^2+1
  have hA : 0<A := by unfold A;positivity
  let ε := min κ₁ (min κ₂ (b/A))
  refine ⟨ε,lt_min hκ₁ (lt_min hκ₂ (div_pos hb hA)),min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),?_⟩
  intro e he heε S T
  have heA : e≤b/A := heε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hAS : A≤S := (le_div_iff₀ he).2 (by
    have h := (le_div_iff₀ hA).1 heA
    nlinarith)
  have hS : 0<S := hA.trans_le hAS
  have hT : 0≤T := Real.sqrt_nonneg _
  have hT2 : T^2=S := Real.sq_sqrt hS.le
  have hR'T : R'≤T := le_of_sq_le_sq (by unfold A at hAS; nlinarith) hT
  have hKT : 8*K≤T := le_of_sq_le_sq (by unfold A at hAS; nlinarith) hT
  refine ⟨by unfold A at hAS;nlinarith,by unfold A at hAS;nlinarith,hR'T,?_,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hKT hT,hT2]
  · unfold S;field_simp
  · unfold T S;rw [Real.sqrt_div hb.le]

end MolecularGround
