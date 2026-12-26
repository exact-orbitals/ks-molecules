module
public import MolecularGround.Analysis.PairProjectedIdentity
public import MolecularGround.Analysis.PairEndpointJointSource
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
variable {m : ℕ}

lemma pairTransport_eq_unit (D d : ℝ) (r i : ℕ) (f : (Config m×Config 1)×ℝ→ℝ→ℂ)
    (hf : ∀ s t : ℝ,0<s → 0<t → ∀ a ρ τ,f ((s•a.1,t•a.2),ρ) τ=f (a,ρ) τ)
    {a : Config m×Config 1} (ha : a∈pairNonparallel m) (t τ : ℝ) :
    pairTransport D d r i f (a,t) τ=pairTransport D d r i f ((pairUnit a.1,pairUnit a.2),t) τ := by
  have he : (fun ρ=>f ((pairUnit a.1,pairUnit a.2),ρ) τ)=(fun ρ=>f (a,ρ) τ) :=
    funext fun ρ=>hf _ _ (inv_pos.2 (norm_pos_iff.2 ha.1)) (inv_pos.2 (norm_pos_iff.2 ha.2.1)) a ρ τ
  have hv := congrFun he t
  have hd := congrArg (fun g=>deriv g t) he
  simp only [pairTransport,pairPhaseResidue_unit ha,pairCrossNormalizedJoint,
    pairUnit_eq_self _ (pairUnit_norm _ ha.1),pairUnit_eq_self _ (pairUnit_norm _ ha.2.1),hv,hd]

namespace PairEndpointExpression

theorem MatchesRight.transfer_zero {a₀ : Config m × Config 1} {G : PairEndpointExpression (Config m×Config 1) a₀}
    {D d lam : ℝ} {f g : (Config m×Config 1)×ℝ→ℝ→ℂ}
    (h₀ : G.MatchesRight D d 0 f) (hshift : G.MatchesRight D d lam g)
    (hz : ∀ᶠ p in 𝓝[{p : (Config m×Config 1)×ℝ | 0<p.2}] (a₀,0),∀ τ,f (p.1,d/D*(1-p.2)) τ=0) :
    ∀ᶠ p in 𝓝[{p : (Config m×Config 1)×ℝ | 0<p.2}] (a₀,0),∀ τ,g (p.1,d/D*(1-p.2)) τ=0 := by
  have he : ∀ᶠ p in 𝓝[{p : (Config m×Config 1)×ℝ | 0<p.2}] (a₀,0),∀ τ,G.eval p.1 p.2 τ (Real.log p.2)=0 := by
    unfold MatchesRight at h₀
    filter_upwards [h₀,hz] with p hp hzp τ
    simpa [shifted,hzp τ] using (hp τ).symm
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨R,hR,he⟩ := Metric.eventually_nhds_iff_ball.1 he
  have hz' : ∃ R>0,∀ a u,‖a-a₀‖<R → 0<u → u<R → ∀ τ,G.eval a u τ (Real.log u)=0 := by
    refine ⟨R,hR,fun a u ha hu huR τ=>?_⟩
    apply he (a,u) ?_ hu τ
    rw [Metric.mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_zero,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hu]
    exact max_lt ha huR
  obtain ⟨S,hS,hs⟩ := G.zero_both_logs hz'
  unfold MatchesRight at hshift
  filter_upwards [hshift,nhdsWithin_le_nhds (Metric.ball_mem_nhds (a₀,(0:ℝ)) hS),self_mem_nhdsWithin] with p hp hb hp0 τ
  rw [Metric.mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_zero,Prod.norm_def,Real.norm_eq_abs] at hb
  have hbu := (max_lt_iff.1 hb).2
  rw [abs_of_pos hp0] at hbu
  rw [hp τ,shifted,hs p.1 p.2 (max_lt_iff.1 hb).1 hp0 hbu,smul_zero]

end PairEndpointExpression
end MolecularGround
