module
public import MolecularGround.Analysis.PairPhysicalPhase
public import MolecularGround.Analysis.OuterPhaseDerivative
open Filter Topology
open scoped InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

/-- Nonparallelity of each outer electron with the inner electron. In
particular the entire real ratio line is collision-free. -/
def pairNonparallel (m : ℕ) : Set (Config m × Config 1) :=
  {a | a.1≠0 ∧ a.2≠0 ∧ ∀ ν : Fin m, ∃ j k : Fin 3,
    pos a.1 ν j * pos a.2 0 k - pos a.1 ν k * pos a.2 0 j ≠ 0}

lemma pairNonparallel_open (m : ℕ) : IsOpen (pairNonparallel m) := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have hx : ∀ᶠ b : Config m×Config 1 in 𝓝 a,b.1≠0 :=
    continuous_fst.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds ha.1)
  have hu : ∀ᶠ b : Config m×Config 1 in 𝓝 a,b.2≠0 :=
    continuous_snd.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds ha.2.1)
  have hν (ν : Fin m) : ∀ᶠ b : Config m×Config 1 in 𝓝 a,∃ j k : Fin 3,
      pos b.1 ν j * pos b.2 0 k - pos b.1 ν k * pos b.2 0 j ≠ 0 := by
    obtain ⟨j,k,hjk⟩ := ha.2.2 ν
    let f (j : Fin 3) := ((EuclideanSpace.proj j).comp (posL ν)).comp
      (ContinuousLinearMap.fst ℝ (Config m) (Config 1))
    let g (j : Fin 3) := ((EuclideanSpace.proj j).comp (posL (0:Fin 1))).comp
      (ContinuousLinearMap.snd ℝ (Config m) (Config 1))
    have hc : Continuous (fun b => f j b*g k b-f k b*g j b) :=
      ((f j).continuous.mul (g k).continuous).sub ((f k).continuous.mul (g j).continuous)
    have hn : f j a*g k a-f k a*g j a ≠ 0 := by simpa [f,g,posL_apply] using hjk
    filter_upwards [hc.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds hn)] with b hb
    exact ⟨j,k,by simpa [f,g,posL_apply] using hb⟩
  filter_upwards [hx,hu,Filter.eventually_all.2 hν] with b hb hu hν
  exact ⟨hb,hu,hν⟩

lemma pairNonparallel_domain {m : ℕ} {a : Config m × Config 1}
    (ha : a∈pairNonparallel m) (t : ℝ) :
    (a,t)∈pairCrossNormalizedDomain m := by
  refine ⟨ha.1,ha.2.1,?_⟩
  intro ν h
  obtain ⟨j,k,hjk⟩ := ha.2.2 ν
  have hh : pos (pairUnit a.1) ν=t • pos (pairUnit a.2) 0 := sub_eq_zero.mp h
  have h1 := congrArg (fun z : R3=>z j) hh
  have h2 := congrArg (fun z : R3=>z k) hh
  simp only [pairUnit,pos_smul,PiLp.smul_apply,smul_eq_mul] at h1 h2
  have hX := norm_ne_zero_iff.2 ha.1
  have hU := norm_ne_zero_iff.2 ha.2.1
  field_simp at h1 h2
  apply hjk
  apply (mul_left_cancel₀ hU)
  rw [mul_zero]
  linear_combination pos a.2 0 k * h1 - pos a.2 0 j * h2

theorem pairNonparallel_tube {m : ℕ} {a : Config m × Config 1}
    (ha : a∈pairNonparallel m) :
    ∃ δ>0,∀ b,‖b-a‖<δ → ∀ t : ℝ,(b,t)∈pairCrossNormalizedDomain m := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 (pairNonparallel_open m) a ha
  exact ⟨δ,hδ,fun b hb t=>pairNonparallel_domain (hball (by simpa [Metric.mem_ball,dist_eq_norm] using hb)) t⟩

end MolecularGround
