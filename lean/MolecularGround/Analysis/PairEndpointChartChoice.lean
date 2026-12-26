module
public import MolecularGround.Analysis.PairEndpointPrimitiveReturn
public import MolecularGround.Analysis.PairLeadingShiftPolynomial
open Filter Topology Metric Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

lemma MatchesRight.chart_at_zero {a₀ : Config m × Config 1} {A : ℕ}
    {D d : ℝ} {f : 𝓐×ℝ→ℝ→ℂ} {G : Fin (A+1)→JointLaurentSection 𝓐 ℂ a₀}
    (hG : IsPairRightShiftChart f (d/D) a₀ G) :
    (ofChart G).MatchesRight D d 0 f := by
  obtain ⟨R,hR,he⟩ := hG
  unfold MatchesRight
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (a₀,(0:ℝ)) hR),self_mem_nhdsWithin] with p hp hp0 τ
  rw [Metric.mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_zero,Prod.norm_def,Real.norm_eq_abs] at hp
  have hu := (max_lt_iff.1 hp).2
  rw [abs_of_pos hp0] at hu
  rw [he p.1 p.2 (max_lt_iff.1 hp).1 hp0 hu τ,show (ofChart G).shifted 0 p τ=twoLogShift G p.1 p.2 τ 0 from shifted_ofChart G p.1 p.2 τ 0]
  simp

theorem MatchesRight.same_shift {a₀ : Config m × Config 1} {G H : PairEndpointExpression 𝓐 a₀}
    {D d lam : ℝ} {f g : 𝓐×ℝ→ℝ→ℂ}
    (hf : G.MatchesRight D d 0 f) (hg : H.MatchesRight D d 0 f)
    (hshift : G.MatchesRight D d lam g) : H.MatchesRight D d lam g := by
  have hz : ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a₀,0),∀ τ,
      (G.sub H).eval p.1 p.2 τ (Real.log p.2)=0 := by
    unfold MatchesRight at hf hg
    filter_upwards [hf,hg] with p hp hq τ
    have he := (hp τ).symm.trans (hq τ)
    simp only [zero_mul,Real.exp_zero,one_smul,shifted,add_zero] at he
    rw [eval_sub,he,sub_self]
  rw [eventually_nhdsWithin_iff] at hz
  obtain ⟨R,hR,hz⟩ := Metric.eventually_nhds_iff_ball.1 hz
  have hz' : ∃ R>0,∀ a u,‖a-a₀‖<R → 0<u → u<R → ∀ τ,(G.sub H).eval a u τ (Real.log u)=0 := by
    refine ⟨R,hR,fun a u ha hu huR τ=>?_⟩
    apply hz (a,u) ?_ hu τ
    rw [Metric.mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_zero,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hu]
    exact max_lt ha huR
  obtain ⟨S,hS,hs⟩ := (G.sub H).zero_both_logs hz'
  unfold MatchesRight at hshift ⊢
  filter_upwards [hshift,nhdsWithin_le_nhds (Metric.ball_mem_nhds (a₀,(0:ℝ)) hS),self_mem_nhdsWithin] with p hp hb hp0 τ
  rw [Metric.mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_zero,Prod.norm_def,Real.norm_eq_abs] at hb
  have hbu := (max_lt_iff.1 hb).2
  rw [abs_of_pos hp0] at hbu
  have he := hs p.1 p.2 (max_lt_iff.1 hb).1 hp0 hbu (τ+lam) (Real.log p.2+lam)
  rw [eval_sub] at he
  rw [hp τ,shifted,shifted,sub_eq_zero.mp he]

end MolecularGround.PairEndpointExpression
