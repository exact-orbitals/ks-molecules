module

public import MolecularGround.Fractional.TrimerCyclicIon
import all MolecularGround.Fractional.TrimerMirrorGround
import all MolecularGround.Fractional.TrimerGroundWitness

/-! Mirror-even selection of the positive cyclic ionic channel. -/

open Filter MeasureTheory MolecularGround.State

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

theorem reflect_cycleConfig {n : ℕ} (x : Config n) :
    g.reflectConfig (g.cycleConfig x) =
      g.cycleConfig (g.cycleConfig (g.reflectConfig x)) := by
  have h : g.cycleConfig (g.reflectConfig (g.cycleConfig x)) = g.reflectConfig x := by
    simp only [cycleConfig, reflectConfig_involutive]
  have he := congrArg (fun y => g.cycleConfig (g.cycleConfig y)) h
  simpa only [cycleConfig_cube] using he

theorem exists_mirror_cyclic_ion :
    ∃ t : State g.molecule 2, g.IsIonSinglet t ∧ (∀ σ x, (t.ψ σ x).im = 0) ∧
      (∀ σ x, t.ψ σ (g.cycleConfig x) = t.ψ σ x) ∧
      (∀ σ x, t.ψ σ (g.reflectConfig x) = t.ψ σ x) ∧
      ∀ x, 0 ≤ (t.ψ ![0,1] x).re := by
  obtain ⟨s,hs,hReal,hCycle,hPos⟩ := g.exists_cyclic_ion
  obtain ⟨r,hrψ,hrN,hrE⟩ := g.reflect_state s
  have hr : r.IsGround := ⟨hrN.trans hs.1.1, by rw [hrE,hs.1.2]⟩
  let w := s.comb r 1 1
  have hw (σ : Spins 2) (x : Config 2) :
      w.ψ σ x = s.ψ σ x + s.ψ σ (g.reflectConfig x) := by
    simp [w, State.comb, State.of, hrψ]
  have hWcyc (σ : Spins 2) (x : Config 2) : w.ψ σ (g.cycleConfig x) = w.ψ σ x := by
    simp only [hw, g.reflect_cycleConfig, hCycle]
  have hWmir (σ : Spins 2) (x : Config 2) : w.ψ σ (g.reflectConfig x) = w.ψ σ x := by
    rw [hw,hw,g.reflectConfig_involutive,add_comm]
  have hPosW : 0 < w.normSq := by
    refine w.normSq_nonneg.lt_of_ne fun hz => ?_
    have hzero : s.ψ ![0,1] =ᵐ[volume] 0 := by
      filter_upwards [normSq_zero hz.symm ![0,1]] with x hx
      have he := congrArg Complex.re hx
      simp only [hw, Complex.add_re, Pi.zero_apply, Complex.zero_re] at he
      refine Complex.ext ?_ (hReal _ _)
      simp only [Pi.zero_apply, Complex.zero_re]
      linarith [hPos x,hPos (g.reflectConfig x)]
    have hzero' : s.ψ ![1,0] =ᵐ[volume] 0 := by
      filter_upwards [hzero,hs.2.2] with x hx hy
      simpa [hx] using hy.symm
    have hMass := hs.1.1
    change (∑ σ, ∫ x, ‖s.ψ σ x‖ ^ 2) = 1 at hMass
    have he : (Finset.univ : Finset (Spins 2)) = {![0,0], ![0,1], ![1,0], ![1,1]} := by decide
    rw [he, Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_singleton] at hMass
    have hzInt (σ : Spins 2) (hσ : s.ψ σ =ᵐ[volume] 0) :
        (∫ x, ‖s.ψ σ x‖ ^ 2) = 0 :=
      integral_eq_zero_of_ae (hσ.mono fun _ hy => by simp [hy])
    rw [hzInt _ (hs.2.1 _ rfl),hzInt _ hzero,hzInt _ hzero',hzInt _ (hs.2.1 _ rfl)] at hMass
    norm_num at hMass
  have hS : s.excess s.energy = 0 := hs.1.excess_eq_zero
  have hR : r.excess s.energy = 0 := by rw [← hrE]; exact hr.excess_eq_zero
  have he : w.excess s.energy = 0 := by
    unfold w
    rw [excess_comb,hS,hR,s.pairing_eq_zero hs.1.2.le hS r]
    ring
  obtain ⟨z,hz,a,ha⟩ := normalizeEven w hPosW hs.1.2 he
  have hZcyc (x : Config 2) : z.length (g.cycleConfig x) = z.length x := by
    unfold length spinor
    simp_rw [ha,hWcyc]
  have hZmir (x : Config 2) : z.length (g.reflectConfig x) = z.length x := by
    unfold length spinor
    simp_rw [ha,hWmir]
  obtain ⟨t,ht,htψ⟩ := length_state z hz (fun σ => -singlet σ)
    (fun τ σ => by rw [singlet_sign,mul_neg]) (by simpa using singlet_norm)
  refine ⟨t,⟨ht,?_,?_⟩,?_,?_,?_,?_⟩
  · intro σ h
    exact ae_of_all _ fun x => by simp [htψ,singlet,h]
  · exact ae_of_all _ fun x => by simp [htψ,singlet,neg_div]
  · intro σ x
    simp [htψ,Complex.real_smul]
  · intro σ x
    rw [htψ,htψ,hZcyc]
  · intro σ x
    rw [htψ,htψ,hZmir]
  · intro x
    simp [htψ,Complex.real_smul,singlet,neg_div]
    have := z.length_nonneg x
    positivity

end MolecularGround.Fractional.EquilateralTrimer

namespace MolecularGround.Fractional.Trimer

/-- The ionic component respects the same mirror as the selected neutral. -/
def PhysicalPair.IonMirror {D : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g) : Prop :=
  ∀ σ, ∀ᵐ y, P.ion.ψ σ (g.reflectConfig y) = P.ion.ψ σ y

theorem eventually_mirrorCyclicPair :
    ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D, ∃ P : PhysicalPair g,
      P.IonCyclic ∧ (∀ᵐ y, 0 ≤ (P.ionMode y).re) ∧ P.IonMirror := by
  filter_upwards [eventually_neutral_member] with D h g
  obtain ⟨s,hs⟩ := h g
  obtain ⟨u,hu,hr,hc,hm,hp⟩ := g.exists_mirror_cyclic_ion
  let P : PhysicalPair g := ⟨s,u,hs,hu,hr⟩
  refine ⟨P,?_,?_,fun σ => ae_of_all _ (hm σ)⟩
  · have h := (g.otherMirror.reflectConfig_mp (n := 2)).comp g.reflectConfig_mp
    have hmp : MeasurePreserving (g.cycleConfig (n := 2)) volume volume := h.comp h
    unfold PhysicalPair.IonCyclic
    filter_upwards [P.ionMode_ae,hmp.quasiMeasurePreserving.ae P.ionMode_ae] with y hy hz
    rw [hz,hy]
    exact congrArg (fun z : ℂ => Real.sqrt 2 • z) (hc ![0,1] y)
  · filter_upwards [P.ionMode_ae] with y hy
    rw [hy]
    simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (hp y)

end MolecularGround.Fractional.Trimer
