module
public import MolecularGround.Analysis.FreeConeSystem
public import MolecularGround.Analysis.EscapeNoFaster
public import MolecularGround.Proofs.KernelEstimate
public import MolecularGround.Analysis.Exchange
public import MolecularGround.Analysis.ClosedGraph
public import MolecularGround.Analysis.FasterDecaySums
open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround

variable {n m q : ℕ} {u v : Config n → ℂ} {e : Division n m q} {D : ℝ} {C : Set (Config m)}

lemma VanishesWhen.const_mul {j : Fin n} {p : R3} (h : VanishesWhen j p u) (c : ℂ) :
    VanishesWhen j p (fun x => c*u x) := by
  unfold VanishesWhen at *
  convert h.const_mul (‖c‖^2) using 1
  · funext r
    simp only [norm_mul,mul_pow,integral_const_mul]
    ring
  · simp

lemma HasStayingWeight.const_mul (h : HasStayingWeight e D C u) (c : ℂ) :
    HasStayingWeight e D C (fun x => c*u x) := by
  intro K hK hcomp
  obtain ⟨b,hb,hw⟩ := h K hK hcomp
  refine ⟨b,hb,fun ε hε => ?_⟩
  simpa only [← mul_smul_comm] using (hw ε hε).const_mul c

lemma HasStayingWeight.add (h : HasStayingWeight e D C u) (h' : HasStayingWeight e D C v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    HasStayingWeight e D C (fun x => u x+v x) := by
  intro K hK hcomp
  obtain ⟨b,hb,hw⟩ := h K hK hcomp
  obtain ⟨b',hb',hw'⟩ := h' K hK hcomp
  refine ⟨min b b',lt_min hb hb',fun ε hε => ?_⟩
  let μ := volume.restrict {x : Config n | e.leaving x ∈ coneOver K}
  have hle {c : ℝ} {w : Config n → ℂ} (hc : min b b' ≤ c) (hm : MemLp w 2 volume)
      (hmem : MemLp (fun x => Real.exp ((D-ε)*‖e.leaving x‖+c*‖e.staying x‖) • w x) 2 μ) :
      MemLp (fun x => Real.exp ((D-ε)*‖e.leaving x‖+min b b'*‖e.staying x‖) • w x) 2 μ := by
    refine hmem.mono ((Real.continuous_exp.comp (((e.continuous_leaving.norm).const_mul (D-ε)).add
      ((e.continuous_staying.norm).const_mul (min b b')))).aestronglyMeasurable.smul (hm.restrict _).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    simp only [norm_smul,Real.norm_eq_abs,Real.abs_exp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by gcongr)) (norm_nonneg _)
  simp only [smul_add]
  exact (hle (min_le_left _ _) hu (hw ε hε)).add (hle (min_le_right _ _) hv (hw' ε hε))

lemma HasFasterDecay.const_mul (h : HasFasterDecay e D C u) (c : ℂ) :
    HasFasterDecay e D C (fun x => c*u x) := by
  intro K hK hcomp
  obtain ⟨b,hb,hw⟩ := h K hK hcomp
  refine ⟨b,hb,?_⟩
  simpa only [← mul_smul_comm] using hw.const_mul c

/-- The permutation of all electrons interchanging just the two staying electrons. -/
def pairSwap (e : Division n m 2) : Equiv.Perm (Fin n) :=
  Equiv.swap (e (Sum.inr 0)) (e (Sum.inr 1))

lemma pairSwap_sq (e : Division n m 2) : ∀ j, pairSwap e (pairSwap e j)=j := by
  intro j
  exact Equiv.swap_apply_self _ _ _

lemma pairSwap_sign (e : Division n m 2) :
    Equiv.Perm.sign (pairSwap e) = -1 := by
  apply Equiv.Perm.sign_swap
  exact fun h => by have := Sum.inr.inj (e.injective h); omega

lemma pairSwap_join (e : Division n m 2) (x : Config n) :
    e.join (e.leaving x) (permute (Equiv.swap (0:Fin 2) 1) (e.staying x)) =
      permute (pairSwap e) x := by
  ext ⟨j,a⟩
  obtain ⟨k,rfl⟩ := e.surjective j
  rcases k with k|k
  · simp [Division.join,Division.leaving,select,permute,pairSwap,Equiv.swap_apply_of_ne_of_ne,
      e.injective.ne]
  · fin_cases k <;> simp [Division.join,Division.staying,select,permute,pairSwap]

/-- Sum and difference of two exchanged spin components are respectively odd and even
under exchange of the staying spatial variables. -/
def pairSector (e : Division n m 2) (Ψ : Spins n → Config n → ℂ) (i : Spins n × Bool)
    (x : Config n) : ℂ :=
  Ψ i.1 x + (if i.2 then (1:ℂ) else -1) * Ψ (i.1 ∘ pairSwap e) x

lemma pairSector_exchange {e : Division n m 2} {Ψ : Spins n → Config n → ℂ}
    (h : IsAntisymmetric Ψ) (i : Spins n × Bool) :
    ∀ᵐ x, pairSector e Ψ i (e.join (e.leaving x) (permute (Equiv.swap (0:Fin 2) 1) (e.staying x))) =
       (if i.2 then (-1:ℂ) else 1) * pairSector e Ψ i x := by
  have h1 := h (pairSwap e) i.1
  have h2 := h (pairSwap e) (i.1 ∘ pairSwap e)
  have hσ : (i.1 ∘ pairSwap e) ∘ pairSwap e = i.1 := by
    funext j
    simp only [Function.comp_apply,pairSwap_sq]
  rw [hσ] at h2
  filter_upwards [h1,h2] with x hx hx'
  rw [pairSwap_sign] at hx hx'
  push_cast at hx hx'
  rw [pairSwap_join]
  simp only [pairSector,hx,hx']
  cases i.2 <;> simp <;> ring

lemma pairSector_recover (e : Division n m 2) (Ψ : Spins n → Config n → ℂ) (σ : Spins n) :
    Ψ σ = fun x => (1/2:ℂ) * (pairSector e Ψ (σ,true) x+pairSector e Ψ (σ,false) x) := by
  funext x
  simp [pairSector]
  ring

theorem IsEscape.pairConeSystem {mol : Molecule} {E D : ℝ} {Ψ : Spins n → Config n → ℂ}
    {e : Division n m 2} {C : Set (Config m)} (escape : EscapeExists) (ion : IonAtInfinity)
    (h : IsLocalizedEigenvector mol E Ψ) (he : IsEscape Ψ e D C) :
    IsConeSystem mol e D (E+1/2*D^2) C (fun _ : Spins n × Bool => 0)
      (fun _ => ∅) (fun _ _ _ _ _ => 0) (pairSector e Ψ) := by
  have hfree := he.freeConeSystem escape ion h (by omega)
  refine ⟨hfree.leaving_pos,hfree.staying_le,hfree.rate_pos,hfree.energy_neg,
    hfree.cone,by simp,by simp,fun i => ?_,fun i => ?_⟩
  · have hs := (h.solution i.1).add ((h.solution (i.1 ∘ pairSwap e)).const_mul
        (if i.2 then (1:ℂ) else -1))
    refine ⟨hs.memH1,?_ ,fun η hη => ?_⟩
    · simp only [Finset.sum_empty]
      exact (integrable_zero (Config n) ℂ volume).locallyIntegrable
    · simp only [Finset.sum_empty,smul_zero,integral_zero]
      rw [show E+1/2*D^2-1/2*D^2=E by ring]
      exact hs.equation η hη
  · exact (he.weight i.1).add ((he.weight (i.1 ∘ pairSwap e)).const_mul _)
      ((h.solution i.1).memH1.choose_spec.memLp)
      (((h.solution (i.1 ∘ pairSwap e)).memH1.choose_spec.memLp).const_mul _)

lemma pairSector_vanishes {Ψ : Spins n → Config n → ℂ} {mol : Molecule} {E : ℝ}
    {e : Division n m 2} (h : IsLocalizedEigenvector mol E Ψ) {p : R3} (hz : VanishesAt p Ψ)
    (i : Spins n × Bool) (j : Fin n) : VanishesWhen j p (pairSector e Ψ i) :=
  (hz i.1 j).add ((hz (i.1 ∘ pairSwap e) j).const_mul _)
    ((h.solution i.1).memH1.choose_spec.memLp)
    (((h.solution (i.1 ∘ pairSwap e)).memH1.choose_spec.memLp).const_mul _)

lemma IsEscape.not_all_pairSector_faster {Ψ : Spins n → Config n → ℂ} {e : Division n m 2}
    {D : ℝ} {C : Set (Config m)} (he : IsEscape Ψ e D C) :
    ¬ ∀ i, HasFasterDecay e D C (pairSector e Ψ i) := by
  intro h
  apply he.not_all_faster
  intro σ
  rw [pairSector_recover e Ψ σ]
  exact ((h (σ,true)).add (h (σ,false))).const_mul _


end MolecularGround
