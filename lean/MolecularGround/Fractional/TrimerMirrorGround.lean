module

public import MolecularGround.Fractional.TrimerGroundWitness
public import MolecularGround.Analysis.Rotations
public import MolecularGround.Analysis.Rotation
public import MolecularGround.Recenter

/-! Reflection and the even part of a trimer ground state. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D) {n : ℕ}

private def mirror : R3 ≃ₗᵢ[ℝ] R3 :=
  (ℝ ∙ (g.position 2 - g.position 1))ᗮ.reflection

private lemma mirror_center :
    g.mirror (g.position 0 - g.position 1) = g.position 0 - g.position 2 := by
  have h : ‖g.position 0 - g.position 1‖ = ‖g.position 0 - g.position 2‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, g.equilateral 0 1 (by decide),
      g.equilateral 0 2 (by decide)]
  unfold mirror
  convert Submodule.reflection_sub h using 3
  abel_nf

private lemma reflect_affine (x : R3) : g.reflect x =
    g.mirror (x - g.position 1) + g.position 2 := by
  unfold reflect mirror
  dsimp only
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    real_inner_comm, two_smul, sub_smul, one_smul, mul_div_assoc, two_mul, add_smul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  abel_nf

theorem reflect_involutive (x : R3) : g.reflect (g.reflect x) = x := by
  rw [g.reflect_affine, g.reflect_affine, add_sub_assoc, map_add]
  unfold mirror
  rw [Submodule.reflection_reflection, Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  abel_nf

theorem reflect_dist (x y : R3) : dist (g.reflect x) (g.reflect y) = dist x y := by
  rw [g.reflect_affine, g.reflect_affine, dist_add_right, LinearIsometryEquiv.dist_map,
    dist_sub_right]

theorem reflect_position (i : Fin 3) : g.reflect (g.position i) =
    g.position (Equiv.swap (1 : Fin 3) 2 i) := by
  have h1 : g.reflect (g.position 1) = g.position 2 := by
    rw [g.reflect_affine, sub_self, map_zero, zero_add]
  fin_cases i
  · change g.reflect (g.position 0) = g.position 0
    rw [g.reflect_affine, g.mirror_center, sub_add_cancel]
  · exact h1
  · change g.reflect (g.position 2) = g.position 1
    rw [← h1, g.reflect_involutive]

theorem reflect_potential (x : R3) :
    g.molecule.potential (g.reflect x) = g.molecule.potential x := by
  change (∑ i : Fin 3, 1 / dist (g.reflect x) (g.position i)) =
    ∑ i : Fin 3, 1 / dist x (g.position i)
  rw [← Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2)
      (fun i => 1 / dist (g.reflect x) (g.position i))]
  simp only [← g.reflect_position, g.reflect_dist]

theorem reflect_coulomb (x : Config n) :
    g.molecule.coulombEnergy (g.reflectConfig x) = g.molecule.coulombEnergy x := by
  have hp (i : Fin n) : pos (g.reflectConfig x) i = g.reflect (pos x i) := rfl
  simp only [Molecule.coulombEnergy, hp, g.reflect_potential, g.reflect_dist]

private lemma reflect_linear (x : Config n) :
    g.reflectConfig x = turn g.mirror x + diagonal (g.reflect 0) := by
  suffices h : ∀ i, pos (g.reflectConfig x) i = pos (turn g.mirror x + diagonal (g.reflect 0)) i by
    ext q
    exact congrArg (fun v : R3 => v q.2) (h q.1)
  intro i
  rw [pos_add_diagonal, pos_turn]
  change g.reflect (pos x i) = _
  rw [g.reflect_affine, g.reflect_affine, zero_sub, map_neg, map_sub, sub_eq_add_neg, add_assoc]

theorem reflectConfig_involutive (x : Config n) :
    g.reflectConfig (g.reflectConfig x) = x := by
  ext q
  change g.reflect (g.reflect (pos x q.1)) q.2 = _
  rw [g.reflect_involutive]
  rfl

theorem reflectConfig_mp :
    MeasurePreserving (g.reflectConfig (n := n)) volume volume := by
  rw [show (g.reflectConfig (n := n)) = (fun x => x + diagonal (g.reflect 0)) ∘ turn g.mirror from
    funext g.reflect_linear]
  exact (measurePreserving_add_right _ _).comp (turn g.mirror).measurePreserving

private lemma rotate_sq_real {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (v : ι → ℝ) :
    ∑ i, (∑ j, T (EuclideanSpace.single i 1) j * v j)^2 = ∑ j, v j ^ 2 := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have h (i : ι) : ∑ j, T (EuclideanSpace.single i 1) j * v j = T.symm x i := by
    have he := T.inner_map_eq_flip (EuclideanSpace.single i 1) x
    rw [EuclideanSpace.inner_single_left] at he
    simpa [PiLp.inner_apply, Real.inner_apply, x, mul_comm] using he
  simp only [h, ← EuclideanSpace.real_norm_sq_eq, T.symm.norm_map]
  rfl

private lemma rotate_sq {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (v : ι → ℂ) :
    ∑ i, ‖∑ j, T (EuclideanSpace.single i 1) j • v j‖^2 = ∑ j, ‖v j‖ ^ 2 := by
  have h (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp only [h, Complex.re_sum, Complex.im_sum, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [rotate_sq_real T (fun j => (v j).re), rotate_sq_real T (fun j => (v j).im)]


private lemma reflect_integral (f : Config n → ℝ) :
    (∫ x, f (g.reflectConfig x)) = ∫ x, f x := by
  simp_rw [g.reflect_linear]
  rw [(turn g.mirror).measurePreserving.integral_comp
    (turn g.mirror).toHomeomorph.measurableEmbedding (fun x => f (x + diagonal (g.reflect 0)))]
  exact integral_add_right_eq_self _ _

private theorem reflect_state_aux {mol : Molecule}
    (hV : ∀ x : Config n, mol.coulombEnergy (g.reflectConfig x) = mol.coulombEnergy x)
    (s : State mol n) :
    ∃ t : State mol n, (∀ σ x, t.ψ σ x = s.ψ σ (g.reflectConfig x)) ∧
      t.normSq = s.normSq ∧ t.energy = s.energy := by
  have h1 (σ : Spins n) : HasH1Gradient (fun x => s.ψ σ (g.reflectConfig x))
      (fun i x => ∑ j, turn g.mirror (EuclideanSpace.single i 1) j •
        s.grad σ j (g.reflectConfig x)) := by
    simp_rw [g.reflect_linear]
    exact ((s.hasH1Gradient σ).translate _).comp_isometry _
  let t : State mol n := .of _ _ h1 fun π σ => by
    exact g.reflectConfig_mp.quasiMeasurePreserving.ae (s.antisymmetric π σ)
  refine ⟨t, fun _ _ => rfl, Finset.sum_congr rfl (fun σ _ =>
    g.reflect_integral fun x => ‖s.ψ σ x‖ ^ 2), ?_⟩
  rw [t.energy_eq, s.energy_eq]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold energyForm
  rw [← g.reflect_integral (fun x => 1/2 * ∑ q, ‖s.grad σ q x‖ ^ 2 +
    mol.coulombEnergy x * ‖s.ψ σ x‖ ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [t, State.of, hV]
  rw [rotate_sq (turn g.mirror) (fun j => s.grad σ j (g.reflectConfig x))]

theorem reflect_state (s : State g.molecule n) :
    ∃ t : State g.molecule n, (∀ σ x, t.ψ σ x = s.ψ σ (g.reflectConfig x)) ∧
      t.normSq = s.normSq ∧ t.energy = s.energy :=
  g.reflect_state_aux g.reflect_coulomb s

open MolecularGround.State

private lemma normSq_zero {mol : Molecule} {u : State mol n} (h : u.normSq = 0) (σ : Spins n) :
    u.ψ σ =ᵐ[volume] 0 := by
  have hσ := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ =>
    integral_nonneg fun x => sq_nonneg ‖u.ψ τ x‖)).mp h σ (Finset.mem_univ σ)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    (u.hasH1Gradient σ).integrable_sq).mp hσ] with x hx
  simpa using hx

private lemma normalizeEven {mol : Molecule} (u : State mol n) (h0 : 0 < u.normSq)
    {E : ℝ} (he : (E : EReal) = groundEnergy mol n) (hu : u.excess E = 0) :
    ∃ t : State mol n, t.IsGround ∧ ∃ c : ℝ, ∀ σ x, t.ψ σ x = c • u.ψ σ x := by
  let c := (√u.normSq)⁻¹
  have hc : c ^ 2 * u.normSq = 1 := by
    rw [inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  have h1 : (u.comb u c 0).normSq = 1 := by
    rw [← hc, normSq, normSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [comb, of, zero_smul, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hx := u.excess_comb u E c 0
  simp only [hu, mul_zero, zero_mul, add_zero] at hx
  rw [excess, h1, mul_one, sub_eq_zero] at hx
  exact ⟨_, ⟨h1, by rw [hx, he]⟩, c, fun σ x => by simp [comb, of]⟩

/-- The case excluded by the exchange comparison is a ground
space on which the fixed site transposition acts by minus the identity. -/
def GroundMirrorOdd : Prop :=
  ∀ s : State g.molecule 3, s.IsGround →
    ∀ σ, ∀ᵐ x, s.ψ σ (g.reflectConfig x) = -s.ψ σ x

theorem even_ground_of_not_odd (s : State g.molecule n) (hs : s.IsGround)
    (hne : ¬ ∀ σ, ∀ᵐ x, s.ψ σ (g.reflectConfig x) = -s.ψ σ x) :
    ∃ t : State g.molecule n, t.IsGround ∧ (∀ σ x, t.ψ σ (g.reflectConfig x) = t.ψ σ x) ∧
      ∃ c : ℝ, ∀ σ x, t.ψ σ x = c • (s.ψ σ x + s.ψ σ (g.reflectConfig x)) := by
  obtain ⟨r, hr, hm, he⟩ := g.reflect_state s
  let u := s.comb r 1 1
  have hu (σ x) : u.ψ σ x = s.ψ σ x + s.ψ σ (g.reflectConfig x) := by
    simp [u, comb, of, hr]
  have hpos : 0 < u.normSq := by
    refine u.normSq_nonneg.lt_of_ne fun hz => hne ?_
    intro σ
    filter_upwards [normSq_zero hz.symm σ] with x hx
    rw [hu, Pi.zero_apply, add_comm] at hx
    exact eq_neg_of_add_eq_zero_left hx
  have hs0 : s.excess s.energy = 0 := by
    rw [excess, show s.normSq = 1 from hs.1, mul_one, sub_self]
  have hr0 : r.excess s.energy = 0 := by
    rw [excess, he, hm]; exact hs0
  have hx : u.excess s.energy = 0 := by
    rw [show u = s.comb r 1 1 from rfl, excess_comb, hs0, hr0,
      s.pairing_eq_zero hs.2.le hs0 r]
    ring
  obtain ⟨t, ht, c, hc⟩ := normalizeEven _ hpos hs.2 hx
  refine ⟨t, ht, ?_, c, fun σ x => by rw [hc, hu]⟩
  intro σ x
  rw [hc, hc, hu, hu, g.reflectConfig_involutive, add_comm]

theorem neutralMember_iff_not_groundMirrorOdd :
    (∃ t : State g.molecule 3, g.IsNeutralMember t) ↔ ¬ g.GroundMirrorOdd := by
  rw [g.exists_neutralMember_iff]
  constructor
  · rintro ⟨s, hs, hR⟩ ho
    have hz (σ) : s.ψ σ =ᵐ[volume] 0 := by
      filter_upwards [hR σ, ho s hs σ] with x hx hy
      rw [hx] at hy
      change s.ψ σ x = 0
      linear_combination hy / 2
    have hn := hs.1
    unfold IsNormalized at hn
    have hi (σ) : (∫ x, ‖s.ψ σ x‖ ^ 2) = 0 := by
      rw [← integral_zero (α := Config 3) (G := ℝ) (μ := volume)]
      refine integral_congr_ae ?_
      filter_upwards [hz σ] with x hx
      simp [hx]
    simp [hi] at hn
  · intro h
    unfold GroundMirrorOdd at h
    obtain ⟨s, hs⟩ := not_forall.mp h
    obtain ⟨hs, hne⟩ := not_imp.mp hs
    obtain ⟨t, ht, he, _⟩ := g.even_ground_of_not_odd s hs hne
    exact ⟨t, ht, fun σ => ae_of_all _ (he σ)⟩

def otherMirror : EquilateralTrimer D where
  position := g.position ∘ Equiv.swap 0 1
  injective := g.injective.comp (Equiv.swap 0 1).injective
  equilateral _ _ hij := g.equilateral _ _ ((Equiv.swap 0 1).injective.ne hij)

private lemma other_coulomb (x : Config n) :
    g.otherMirror.molecule.coulombEnergy x = g.molecule.coulombEnergy x := by
  have hp (y : R3) : g.otherMirror.molecule.potential y = g.molecule.potential y :=
    Equiv.sum_comp (Equiv.swap (0 : Fin 3) 1) (fun i => 1 / dist y (g.position i))
  simp only [Molecule.coulombEnergy, hp]

/-- The cyclic site motion, written as a commutator of two reflections. -/
def siteCycle (x : R3) : R3 :=
  g.otherMirror.reflect (g.reflect (g.otherMirror.reflect (g.reflect x)))

def cycleConfig (x : Config n) : Config n :=
  g.otherMirror.reflectConfig (g.reflectConfig (g.otherMirror.reflectConfig (g.reflectConfig x)))

theorem pos_cycleConfig (x : Config n) (i : Fin n) :
    pos (g.cycleConfig x) i = g.siteCycle (pos x i) := rfl

theorem siteCycle_position (i : Fin 3) :
    g.siteCycle (g.position i) = g.position ((![1,2,0] : Fin 3 → Fin 3) i) := by
  have h (j : Fin 3) : g.otherMirror.reflect (g.position j) =
      g.position (Equiv.swap 0 1 (Equiv.swap 1 2 (Equiv.swap 0 1 j))) := by
    have he := g.otherMirror.reflect_position (Equiv.swap 0 1 j)
    simpa only [otherMirror, Function.comp_apply, Equiv.swap_apply_self] using he
  unfold siteCycle
  rw [g.reflect_position, h, g.reflect_position, h]
  fin_cases i <;> rfl

theorem GroundMirrorOdd.cycle_fixed {g : EquilateralTrimer D} (ho : g.GroundMirrorOdd)
    {s : State g.molecule 3} (hs : s.IsGround) (σ : Spins 3) :
    ∀ᵐ x, s.ψ σ (g.cycleConfig x) = s.ψ σ x := by
  have hV (x : Config 3) : g.molecule.coulombEnergy (g.otherMirror.reflectConfig x) =
      g.molecule.coulombEnergy x := by
    rw [← g.other_coulomb, g.otherMirror.reflect_coulomb, g.other_coulomb]
  obtain ⟨t, ht, hm, he⟩ := g.otherMirror.reflect_state_aux hV s
  have htG : t.IsGround := ⟨hm.trans hs.1, by rw [he, hs.2]⟩
  have hmp := (g.otherMirror.reflectConfig_mp (n := 3)).comp g.reflectConfig_mp
  filter_upwards [ho s hs σ, hmp.quasiMeasurePreserving.ae (ho t htG σ)] with x hx hy
  simp only [Function.comp_apply, ht, g.otherMirror.reflectConfig_involutive, hx, neg_neg] at hy
  exact hy

/-- A nontrivial cycle action on even one physical ground vector suffices. -/
theorem exists_neutralMember_of_cycle {s : State g.molecule 3} (hs : s.IsGround)
    (hcycle : ¬ ∀ σ, ∀ᵐ x, s.ψ σ (g.cycleConfig x) = s.ψ σ x) :
    ∃ t : State g.molecule 3, g.IsNeutralMember t :=
  g.neutralMember_iff_not_groundMirrorOdd.mpr fun ho => hcycle (ho.cycle_fixed hs)


/-- A concrete sufficient margin in the two-time three-cycle comparison.
The common trivial coefficient disappears on subtraction. -/
structure ExchangeComparison (a b : ℝ) where
  u : ℝ
  A₀ : ℝ
  Aₐ : ℝ
  Aᵦ : ℝ
  time_pos : 0 < u
  alternating_pos : 0 < a
  standard_nonneg : 0 ≤ b
  small : u * b ≤ 1 / 16
  alternating_weight : Aₐ ≤ 17 / 16
  standard_weight : 15 / 16 ≤ Aᵦ
  first : |A₀ + Aₐ * Real.exp (-(u*a)) - 2 * Aᵦ * Real.exp (-(u*b))| ≤ u*a / 16
  second : |A₀ + Aₐ * Real.exp (-(2*u*a)) - 2 * Aᵦ * Real.exp (-(2*u*b))| ≤ u*a / 16

private lemma heat_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) * (1 - Real.exp (-x)) ≤ x := by
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  exact (mul_le_of_le_one_left (sub_nonneg.mpr h) h).trans
    (by linarith [Real.add_one_le_exp (-x)])

private lemma heat_lower {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1 / 16) :
    (15 / 16) * ((15 / 16) * x) ≤ Real.exp (-x) * (1 - Real.exp (-x)) := by
  have h : 15 / 16 ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h1 : (15 / 16) * x ≤ 1 - Real.exp (-x) := by
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at ht
    linarith [mul_le_mul_of_nonneg_right h hx]
  exact mul_le_mul h h1 (by positivity) (Real.exp_pos _).le

theorem ExchangeComparison.standard_lt_alternating {a b : ℝ} (h : ExchangeComparison a b) :
    b < a := by
  have ha := mul_pos h.time_pos h.alternating_pos
  have hb := mul_nonneg h.time_pos.le h.standard_nonneg
  have h1 := (abs_le.mp h.first).1
  have h2 := (abs_le.mp h.second).2
  have hdouble (x : ℝ) : Real.exp (-(2*h.u*x)) =
      Real.exp (-(h.u*x)) * Real.exp (-(h.u*x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hdouble a, hdouble b] at h2
  have h3 := mul_le_mul h.alternating_weight (heat_upper ha.le)
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)))) (by norm_num)
  have h4 := mul_le_mul h.standard_weight (heat_lower hb h.small)
    (by positivity) (by linarith [h.standard_weight])
  exact lt_of_mul_lt_mul_left (a := h.u) (by linarith) h.time_pos.le

/-- Physical spectral inputs separating the site-standard block from the
cycle-fixed states. No assumptions about the spin or reality of a minimizer. -/
structure NeutralExchange where
  E : ℝ
  a : ℝ
  b : ℝ
  comparison : ExchangeComparison a b
  standard_trial : groundEnergy g.molecule 3 ≤ ((E + b : ℝ) : EReal)
  cycle_lower : ∀ s : State g.molecule 3, s.IsGround →
    (∀ σ, ∀ᵐ x, s.ψ σ (g.cycleConfig x) = s.ψ σ x) → E + a ≤ s.energy

theorem exists_neutralMember_of_exchange (h : g.NeutralExchange) :
    ∃ t : State g.molecule 3, g.IsNeutralMember t := by
  obtain ⟨s, hs⟩ := g.exists_neutral_ground
  apply g.exists_neutralMember_of_cycle hs
  intro hc
  have hu : s.energy ≤ h.E + h.b :=
    EReal.coe_le_coe_iff.mp (hs.2.trans_le h.standard_trial)
  linarith [h.cycle_lower s hs hc, h.comparison.standard_lt_alternating]

end MolecularGround.Fractional.EquilateralTrimer
