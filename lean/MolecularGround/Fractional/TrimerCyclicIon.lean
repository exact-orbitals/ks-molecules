module

public import MolecularGround.Fractional.TrimerIonEqualAmplitudes
import all MolecularGround.Fractional.TrimerGroundWitness
import all MolecularGround.Fractional.TrimerMirrorGround

/-! Cyclic symmetrization of the nonnegative spatial singlet before fixing the ionic state. -/

open MeasureTheory Filter MolecularGround.State
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

lemma siteCycle_cube (x : R3) : g.siteCycle (g.siteCycle (g.siteCycle x)) = x := by
  let y := g.siteCycle (g.siteCycle (g.siteCycle x))
  have he (i : Fin 3) : dist y (g.position i) = dist x (g.position i) := by
    have h : g.siteCycle (g.siteCycle (g.siteCycle (g.position i))) = g.position i := by
      rw [g.siteCycle_position,g.siteCycle_position,g.siteCycle_position]
      fin_cases i <;> rfl
    conv_lhs => rhs; rw [← h]
    simp only [y,siteCycle,reflect_dist]
  have hh (i : Fin 3) : ‖y‖^2 - 2 * ⟪y,g.position i⟫_ℝ =
      ‖x‖^2 - 2 * ⟪x,g.position i⟫_ℝ := by
    have h := congrArg (fun r : ℝ => r^2) (he i)
    simp only [dist_eq_norm_sub,norm_sub_sq_real] at h
    linarith
  have hz (i : Fin 3) : ⟪y-x,g.position 2-g.position i⟫_ℝ = 0 := by
    simp only [inner_sub_left,inner_sub_right]
    linarith [hh i,hh 2]
  have ha (v : R3) : ⟪y-x,g.reflect v⟫_ℝ = ⟪y-x,v⟫_ℝ := by
    simp [reflect,inner_sub_right,real_inner_smul_right,hz 1]
  have hb (v : R3) : ⟪y-x,g.otherMirror.reflect v⟫_ℝ = ⟪y-x,v⟫_ℝ := by
    have h : ⟪y-x,g.otherMirror.position 2-g.otherMirror.position 1⟫_ℝ = 0 := hz 0
    simp [reflect,inner_sub_right,real_inner_smul_right,h]
  have hr : ⟪y-x,y⟫_ℝ = ⟪y-x,x⟫_ℝ := by
    change ⟪y-x,g.siteCycle (g.siteCycle (g.siteCycle x))⟫_ℝ = _
    simp only [siteCycle,ha,hb]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (by rw [inner_sub_right,hr,sub_self] :
    ⟪y-x,y-x⟫_ℝ = 0))

lemma cycleConfig_cube {n : ℕ} (x : Config n) :
    g.cycleConfig (g.cycleConfig (g.cycleConfig x)) = x := by
  have he (i : Fin n) : pos (g.cycleConfig (g.cycleConfig (g.cycleConfig x))) i = pos x i := by
    rw [g.pos_cycleConfig,g.pos_cycleConfig,g.pos_cycleConfig,g.siteCycle_cube]
  generalize g.cycleConfig (g.cycleConfig (g.cycleConfig x)) = y at *
  ext i
  exact congrArg (fun z : R3 => z i.2) (he i.1)

private lemma cyclicState (s : State g.molecule 2) (hs : s.IsGround) :
    ∃ t : State g.molecule 2, t.IsGround ∧ ∀ σ x, t.ψ σ x = s.ψ σ (g.cycleConfig x) := by
  have hV (x : Config 2) : g.molecule.coulombEnergy (g.otherMirror.reflectConfig x) =
      g.molecule.coulombEnergy x := by
    rw [← g.other_coulomb, g.otherMirror.reflect_coulomb, g.other_coulomb]
  obtain ⟨t,ht,hm,he⟩ := g.otherMirror.reflect_state_aux hV s
  obtain ⟨u,hu,hn,hf⟩ := g.reflect_state t
  obtain ⟨v,hv,hp,hh⟩ := g.otherMirror.reflect_state_aux hV u
  obtain ⟨w,hw,hq,hi⟩ := g.reflect_state v
  exact ⟨w,⟨hq.trans (hp.trans (hn.trans (hm.trans hs.1))),by rw [hi,hh,hf,he,hs.2]⟩,
    fun σ x => by rw [hw,hv,hu,ht]; rfl⟩

private theorem symmetric_ground :
    ∃ w : State g.molecule 2, w.IsGround ∧ ∀ σ x, w.ψ σ (g.cycleConfig x) = w.ψ σ x := by
  obtain ⟨s, hs, _⟩ := g.exists_real_ionSinglet
  obtain ⟨t,ht,htψ⟩ := length_state s hs.1 singlet singlet_sign singlet_norm
  obtain ⟨u,hu,huψ⟩ := g.cyclicState t ht
  obtain ⟨v,hv,hvψ⟩ := g.cyclicState u hu
  let r := t.comb u 1 1
  let w := r.comb v 1 1
  have hw (σ x) : w.ψ σ x = t.ψ σ x + t.ψ σ (g.cycleConfig x) +
      t.ψ σ (g.cycleConfig (g.cycleConfig x)) := by
    simp [w,r,comb,of,hvψ,huψ]
  have hpos : 0 < w.normSq := by
    refine w.normSq_nonneg.lt_of_ne fun hz => ?_
    have hz' : ∀ᵐ x, s.length x = 0 := by
      filter_upwards [normSq_zero hz.symm ![1,0]] with x hx
      rw [hw,htψ,htψ,htψ,Pi.zero_apply,← smul_add,← smul_add,smul_eq_zero] at hx
      rcases hx with h|h
      · have : singlet ![1,0] ≠ 0 := by norm_num [singlet]
        contradiction
      · have he := congrArg Complex.re h
        simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at he
        linarith [s.length_nonneg x,s.length_nonneg (g.cycleConfig x),
          s.length_nonneg (g.cycleConfig (g.cycleConfig x))]
    have hz'' : s.normSq = 0 := by
      rw [s.normSq_eq]
      apply integral_eq_zero_of_ae
      filter_upwards [hz'] with x hx
      simp [← s.length_sq,hx]
    exact zero_ne_one (hz''.symm.trans hs.1.1)
  have h0 (z : State g.molecule 2) (hz : z.IsGround) : z.excess t.energy = 0 := by
    have he : z.energy = t.energy := EReal.coe_injective (hz.2.trans ht.2.symm)
    rw [excess,he,show z.normSq = 1 from hz.1,mul_one,sub_self]
  have hr : r.excess t.energy = 0 := by
    unfold r
    rw [excess_comb,h0 t ht,h0 u hu,t.pairing_eq_zero ht.2.le (h0 t ht) u]
    ring
  have he : w.excess t.energy = 0 := by
    unfold w
    rw [excess_comb,hr,h0 v hv,r.pairing_eq_zero ht.2.le hr v]
    ring
  obtain ⟨z,hz,c,hc⟩ := normalizeEven w hpos ht.2 he
  refine ⟨z,hz,fun σ x => ?_⟩
  rw [hc,hc,hw,hw,g.cycleConfig_cube]
  congr 1
  abel

theorem exists_cyclic_ion :
    ∃ t : State g.molecule 2, g.IsIonSinglet t ∧ (∀ σ x, (t.ψ σ x).im = 0) ∧
      (∀ σ x, t.ψ σ (g.cycleConfig x) = t.ψ σ x) ∧ ∀ x, 0 ≤ (t.ψ ![0,1] x).re := by
  obtain ⟨s,hs,hψ⟩ := g.symmetric_ground
  have he (x) : s.length (g.cycleConfig x) = s.length x := by
    unfold length spinor
    simp_rw [hψ]
  obtain ⟨t,ht,htψ⟩ := length_state s hs (fun σ => -singlet σ)
    (fun τ σ => by rw [singlet_sign,mul_neg]) (by simpa using singlet_norm)
  refine ⟨t,⟨ht,?_,?_⟩,?_,?_,?_⟩
  · intro σ h
    exact ae_of_all _ fun x => by simp [htψ,singlet,h]
  · exact ae_of_all _ fun x => by simp [htψ,singlet,neg_div]
  · intro σ x
    simp [htψ,Complex.real_smul]
  · intro σ x
    rw [htψ,htψ,he]
  · intro x
    simp [htψ,Complex.real_smul,singlet,neg_div]
    have := s.length_nonneg x
    positivity

end MolecularGround.Fractional.EquilateralTrimer

namespace MolecularGround.Fractional.Trimer

theorem eventually_cyclicPair :
    ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D, ∃ P : PhysicalPair g,
      P.IonCyclic ∧ ∀ᵐ y, 0 ≤ (P.ionMode y).re := by
  filter_upwards [eventually_neutral_member] with D h g
  obtain ⟨s,hs⟩ := h g
  obtain ⟨u,hu,hr,hc,hp⟩ := g.exists_cyclic_ion
  let P : PhysicalPair g := ⟨s,u,hs,hu,hr⟩
  refine ⟨P,?_,?_⟩
  · have hm := (g.otherMirror.reflectConfig_mp (n := 2)).comp g.reflectConfig_mp
    have hmp : MeasurePreserving (g.cycleConfig (n := 2)) volume volume := hm.comp hm
    unfold PhysicalPair.IonCyclic
    filter_upwards [P.ionMode_ae,hmp.quasiMeasurePreserving.ae P.ionMode_ae] with y hy hz
    rw [hz,hy]
    exact congrArg (fun z : ℂ => Real.sqrt 2 • z) (hc ![0,1] y)
  · filter_upwards [P.ionMode_ae] with y hy
    rw [hy]
    simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (hp y)

end MolecularGround.Fractional.Trimer
