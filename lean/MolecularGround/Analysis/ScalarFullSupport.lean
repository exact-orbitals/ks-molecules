module
public import MolecularGround.Analysis.Coulomb
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.PathConnected
open Set Topology
@[expose] public noncomputable section
namespace MolecularGround
variable (n : ℕ)

def scalarFullSupport : Set (Config n) := {x | ∀ j, pos x j ≠ 0}

lemma scalarFullSupport_open : IsOpen (scalarFullSupport n) := by
  have he : scalarFullSupport n = ⋂ j,{x | pos x j ≠ 0} := by
    ext x; simp [scalarFullSupport]
  rw [he]
  exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (posL j).continuous continuous_const

/-- Full-support configurations form a connected space, because each
electron's nonzero Cartesian block is path connected in dimension three.
Coincidence planes need not be removed for this contact argument. -/
lemma scalarFullSupport_pathConnected : IsPathConnected (scalarFullSupport n) := by
  let f : (Fin n → R3) → Config n := fun a => WithLp.toLp 2 (fun p => a p.1 p.2)
  have hf : Continuous f :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
      (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.comp (continuous_apply p.1))
  have hdim : 1 < Module.rank ℝ R3 := by
    have hr : Module.rank ℝ R3 = 3 := by
      rw [← Module.finrank_eq_rank]
      simp [R3]
    rw [hr]; norm_num
  have hR : IsPathConnected ({0}ᶜ : Set R3) := isPathConnected_compl_singleton_of_one_lt_rank hdim 0
  have hp : IsPathConnected (Set.univ.pi (fun _ : Fin n => ({0}ᶜ : Set R3))) :=
    IsPathConnected.pi (fun _ => hR)
  have he : f '' (Set.univ.pi (fun _ : Fin n => ({0}ᶜ : Set R3))) = scalarFullSupport n := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      intro j
      have h : pos (f a) j = a j := by ext k; rfl
      rw [h]
      simpa using (Set.mem_pi.1 ha j (Set.mem_univ j))
    · intro hx
      refine ⟨fun j => pos x j,?_,?_⟩
      · exact Set.mem_pi.2 fun j _ => by simpa using hx j
      · ext p; rfl
  rw [← he]
  exact hp.image hf

lemma scalarFullSupport_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : Config n} (hx : x ∈ scalarFullSupport n) :
    x ≠ 0 := by
  intro h
  let j : Fin n := ⟨0,by omega⟩
  apply hx j
  rw [h,← posL_apply,map_zero]

end MolecularGround
