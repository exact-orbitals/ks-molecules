module
public import MolecularGround.Analysis.PairTwoLogEndpointShift
public import MolecularGround.Analysis.PairBoundedAngularComposition
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equality of two representations of the same scalar coefficient
germ implies equality at arbitrary independent endpoint logs on a
whole angular tube. There is no choice-dependent monodromy. -/
theorem JointLaurentSection.evalWithLog_eventuallyEq {a₀ : E}
    (G H : JointLaurentSection E ℂ a₀)
    {f : E×ℝ→ℂ}
    (hG : ∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a₀,0),f p=G.eval p.1 p.2)
    (hH : ∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a₀,0),f p=H.eval p.1 p.2) :
    ∃ q>0,∀ a u,‖a-a₀‖<q → 0<u → u<q → ∀ l,
      G.evalWithLog a u l=H.evalWithLog a u l := by
  have he := (hG.and hH).mono fun p hp=>hp.1.symm.trans hp.2
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.1 he
  let q : ℤ := - (∑ j : Fin G.size, Int.natAbs (G.power j) : ℤ) -
    (∑ j : Fin H.size, Int.natAbs (H.power j) : ℤ)
  have hG' : ∀ j,q≤G.power j := by
    intro j
    have h1 : (G.power j).natAbs≤∑ k : Fin G.size,(G.power k).natAbs :=
      Finset.single_le_sum (f:=fun k=>(G.power k).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
    have h2 : -((G.power j).natAbs:ℤ)≤G.power j := by omega
    dsimp [q]
    norm_cast at *
    omega
  have hH' : ∀ j,q≤H.power j := by
    intro j
    have h1 : (H.power j).natAbs≤∑ k : Fin H.size,(H.power k).natAbs :=
      Finset.single_le_sum (f:=fun k=>(H.power k).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
    have h2 : -((H.power j).natAbs:ℤ)≤H.power j := by omega
    dsimp [q]
    norm_cast at *
    omega
  apply G.evalWithLog_eq_on_tube H q hG' hH' hr
  intro a u ha hu hur
  apply hh (a,u)
  · rw [mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_zero,Prod.norm_def]
    exact max_lt ha (by simpa [Real.norm_eq_abs,abs_of_pos hu] using hur)
  · exact hu

end MolecularGround
