module
public import MolecularGround.Analysis.PairNonparallelTube
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- The nonparallel set is invariant under separate positive rescalings
of outer and inner tags. -/
theorem pairNonparallel_smul {m : ℕ} {a : Config m × Config 1}
    (ha : a∈pairNonparallel m) {s t : ℝ} (hs : 0<s) (ht : 0<t) :
    (s•a.1,t•a.2)∈pairNonparallel m := by
  refine ⟨smul_ne_zero hs.ne' ha.1,smul_ne_zero ht.ne' ha.2.1,?_⟩
  intro ν
  obtain ⟨j,k,hjk⟩ := ha.2.2 ν
  refine ⟨j,k,?_⟩
  simp only [pos_smul,PiLp.smul_apply,smul_eq_mul]
  have he : (s*pos a.1 ν j)*(t*pos a.2 0 k)-(s*pos a.1 ν k)*(t*pos a.2 0 j) =
      (s*t)*(pos a.1 ν j*pos a.2 0 k-pos a.1 ν k*pos a.2 0 j) := by ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero hs.ne' ht.ne') hjk

end MolecularGround
