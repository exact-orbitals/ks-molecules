module
public import MolecularGround.Analysis.PairLaurentShiftWellDefined
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The endpoint class supplies coefficient functions smooth in
the angular variable. At each angle in a common neighborhood the radial
series is convergent (with its own positive radius). This precisely
separates smooth coefficient functions from the unjustified
claim of uniform all-angle geometric growth. -/
theorem IsSmoothLaurentSectionAt.exists_coefficientFamily
    {f : E×ℝ→ℂ} {a₀ : E} {pmin : ℤ}
    (hf : IsSmoothLaurentSectionAt f a₀ pmin) :
    ∃ K : ℕ,∃ c : ℕ→ℕ→E→ℂ,
      (∀ n k,ContDiffAt ℝ ∞ (c n k) a₀) ∧
      (∀ n k,K<k → ∀ a,c n k a=0) ∧
      ∃ δ>0,∀ a,‖a-a₀‖<δ →
        ∃ F : LaurentLogSeries ℂ,F.lower=pmin ∧
          (∀ n k,F.coeff n k=c n k a) ∧
          ∃ R>0,∀ t,0<t → t<R → F.eval t=f (a,t) := by
  obtain ⟨G,hG,δ,hδ,he⟩ := hf
  choose r hr hg using fun j : Fin G.size=>(G.analytic_at j).exists_ball_analyticOnNhd
  obtain ⟨R,hR,hRr⟩ := JointLaurentSection.finite_common_radius r hr
  let q := min δ R
  have hq : 0<q := lt_min hδ hR
  refine ⟨G.extractLogDegree,G.extractCoeff pmin,G.extractCoeff_smooth pmin,
    G.extractCoeff_log_zero pmin,q,hq,fun a ha=>?_⟩
  have hmem (j : Fin G.size) : (a,(0:ℝ))∈ball (a₀,(0:ℝ)) (r j) := by
    rw [mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_self,Prod.norm_def]
    change max ‖a-a₀‖ ‖(0:ℝ)‖<r j
    rw [norm_zero]
    exact max_lt (ha.trans_le ((min_le_right _ _).trans (hRr j))) (hr j)
  let F := G.extractSeries pmin a (fun j=>hg j _ (hmem j))
  obtain ⟨S,hS,hse⟩ := G.extractSeries_eval pmin a (fun j=>hg j _ (hmem j)) hG
  refine ⟨F,rfl,fun _ _=>rfl,min S δ,lt_min hS hδ,fun t ht htS=>?_⟩
  rw [hse t ht (htS.trans_le (min_le_left _ _)),
    he a t (ha.trans_le (min_le_left _ _)) ht (htS.trans_le (min_le_right _ _))]
end MolecularGround
