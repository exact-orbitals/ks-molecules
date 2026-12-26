module

public import MolecularGround.Analysis.LevelSeparation
public import MolecularGround.Analysis.LocalizedSpinLift
public import MolecularGround.Analysis.OneElectronConfig
public import MolecularGround.Joins.Descent

/-!
# One weight for all localized solutions

For at most two electrons and an energy `L < 0` all localized solutions have one common exponential
weight. The rate of a solution is determined by a number `L' > L` that is zero or a level of one
electron, and these numbers stay away from `L`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

theorem commonWeight (escape : EscapeExists) (ion : IonAtInfinity) (levels : OneElectronLevels) :
    CommonWeight := by
  intro mol n L hn hL
  obtain ⟨t,ht,htL,hgap⟩ := exists_uniform_escape_rate levels mol hL
  refine ⟨t,ht,fun w hw => ?_⟩
  by_cases hz : w =ᵐ[volume] 0
  · refine (MemLp.zero' : MemLp (fun _ : Config n => (0:ℂ)) 2 volume).ae_eq ?_
    filter_upwards [hz] with x hx
    simp [hx]
  by_cases hzero : n = 0
  · subst n
    obtain ⟨g,hg⟩ := hw.memH1
    have hn (x : Config 0) : ‖x‖ = 0 := by rw [Subsingleton.elim x 0,norm_zero]
    simpa only [hn,mul_zero,Real.exp_zero,one_smul] using hg.memLp
  let Ψ := spinLift hn w
  have hΨ : IsLocalizedEigenvector mol L Ψ := spinLift_localized hn hw hz
  obtain ⟨m,q,e,D,C,hEsc⟩ := escape mol n L Ψ (by omega) hΨ
  obtain ⟨v,hv,-⟩ := ion mol n m q L D Ψ e C hΨ hEsc
  have hcard : m+q = n := by simpa using Fintype.card_congr e
  have hm := hEsc.leaving_pos
  have hq : q = 0 ∨ q = 1 := by omega
  have hE : L+1/2*D^2 = 0 ∨ (L+1/2*D^2 < 0 ∧ ∃ u, IsBoundState mol (L+1/2*D^2) u) := by
    rcases hq with rfl | rfl
    · exact Or.inl hv.energy_eq_zero
    · have hneg := hv.energy_neg escape ion (by omega : 1 ≤ (1:ℕ))
      obtain ⟨σ,hσ⟩ := hv.ne_zero
      obtain ⟨u,hu,-⟩ := (hv.solution σ).to_boundState hσ
      exact Or.inr ⟨hneg,u,hu⟩
  have hwt := hEsc.rate_below t (hgap D hEsc.rate_pos hE) (distinctSpins hn)
  change MemLp (fun x => Real.exp (t*‖x‖) • spinLift hn w (distinctSpins hn) x) 2 volume at hwt
  rw [spinLift_selected] at hwt
  exact hwt

end MolecularGround
