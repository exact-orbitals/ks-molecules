module
public import MolecularGround.Proofs.EscapeExists
public import MolecularGround.Joins.Descent
public import MolecularGround.Analysis.ScalarFullContact
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
@[expose] public noncomputable section
namespace MolecularGround
variable {mol : Molecule} {n m : ℕ} {E D : ℝ} {Ψ : Spins n → Config n → ℂ}

lemma scalar_fullWeight_to_single (hΨ : AEStronglyMeasurable (Ψ σ) volume)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin n)
    (h : MemLp (fun x => Real.exp (t*‖x‖) • Ψ σ x) 2 volume) :
    MemLp (fun x => Real.exp (t*‖pos x j‖) • Ψ σ x) 2 volume := by
  have hf : Continuous (fun x => Real.exp (t*‖pos x j‖)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pos j).norm)
  refine h.of_le_mul (c := 1) (hf.aestronglyMeasurable.smul hΨ) (ae_of_all _ fun x => ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _),one_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (norm_pos_le x j) ht)) (norm_nonneg _)

/-- The decay rate of any supplied escape datum agrees with the D2
exponent-domain radius. It is not necessary for the datum to have been
chosen by the particular escapeExists proof. -/
lemma scalar_escape_rate_eq_bdist (hU : IsExponentDomain (interior (exponents Ψ)))
    (hΨ : ∀ σ, AEStronglyMeasurable (Ψ σ) volume)
    (hn : 1 ≤ n) {e : Division n m 0} {𝒞 : Set (Config m)} (hEsc : IsEscape Ψ e D 𝒞) :
    D = bdist (interior (exponents Ψ)) 0 := by
  let j : Fin n := ⟨0,by omega⟩
  have hpos := hU.bdist_pos hU.zero_mem
  have hD := hEsc.rate_pos
  apply le_antisymm
  · by_contra! hlt
    let t := (D+bdist (interior (exponents Ψ)) 0)/2
    obtain ⟨σ,hσ⟩ := not_memLp_of_gt hU hΨ (t := t) (by dsimp [t]; linarith) j
    exact hσ (scalar_fullWeight_to_single (hΨ σ) (by dsimp [t]; positivity) j
      (hEsc.rate_below t (by dsimp [t]; linarith) σ))
  · by_contra! hlt
    let t := (D+bdist (interior (exponents Ψ)) 0)/2
    obtain ⟨σ,hσ⟩ := hEsc.rate_above t (by dsimp [t]; linarith) j
    exact hσ (scalar_fullWeight_to_single (hΨ σ) (by dsimp [t]; positivity) j
      (memLp_of_lt hU hΨ (t := t) (by dsimp [t]; linarith) σ))

/-- A zero-spectator division has full Cartesian norm and every
configuration is reconstructed from its outgoing coordinates. -/
lemma scalar_vacuum_join_leaving (e : Division n m 0) (x : Config n) :
    e.join (e.leaving x) 0 = x := by
  rw [show (0 : Config 0) = e.staying x from Subsingleton.elim _ _,e.join_leaving_staying]

/-- No-gain of the given open escape cone forces a full-support contact.
If Dω were interior, a single stronger exponent in that direction
would already improve a smaller open subcone. -/
lemma scalar_escape_has_fullContact (hU : IsExponentDomain (interior (exponents Ψ)))
    (hΨ : ∀ σ, AEStronglyMeasurable (Ψ σ) volume)
    (hn : 1 ≤ n) {e : Division n m 0} {𝒞 : Set (Config m)} (hEsc : IsEscape Ψ e D 𝒞) :
    ∃ ω : Config n, Touches (interior (exponents Ψ)) 0 ω ∧ ω ∈ scalarFullSupport n := by
  obtain ⟨X,hX⟩ := hEsc.cone.nonempty
  have hD := hEsc.rate_pos
  have hDeq := scalar_escape_rate_eq_bdist hU hΨ hn hEsc
  have hm := hEsc.leaving_pos
  have hXfull : X ∈ scalarFullSupport m := (hEsc.cone.separated X hX).1
  have hX0 := scalarFullSupport_ne_zero hm hXfull
  let ω := ‖X‖⁻¹ • e.join X 0
  have hω1 : ‖ω‖ = 1 := by
    dsimp [ω]
    rw [norm_smul,norm_inv,norm_norm,e.norm_join_zero,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hX0)]
  have hωfull : ω ∈ scalarFullSupport n := by
    intro j
    obtain ⟨i | i,rfl⟩ := e.surjective j
    · dsimp [ω]
      rw [pos_smul,e.pos_join_inl]
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hX0)) (hXfull i)
    · exact Fin.elim0 i
  refine ⟨ω,⟨hω1,?_⟩,hωfull⟩
  rw [zero_add,← hDeq]
  intro hinside
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 hU.isOpen (D • ω) hinside
  let ε := δ/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  let η := (D+2*ε) • ω
  have hη : η ∈ interior (exponents Ψ) := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,show η-D • ω = (2*ε) • ω by dsimp [η]; module,
      norm_smul,Real.norm_of_nonneg (by positivity),hω1,mul_one]
    dsimp [ε]; linarith
  let 𝒞' : Set (Config m) := 𝒞 ∩ {Y | (D+ε)*‖Y‖ < ⟪η,e.join Y 0⟫_ℝ}
  have hC' : IsDirectionCone 𝒞' := by
    refine ⟨hEsc.cone.isOpen.inter (isOpen_lt (continuous_const.mul continuous_norm)
      ((continuous_const.inner e.continuous_join_zero))),?_,?_,?_⟩
    · refine ⟨X,hX,?_⟩
      have hωX : e.join X 0 = ‖X‖ • ω := by
        dsimp [ω]
        rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hX0),one_smul]
      change (D+ε)*‖X‖ < ⟪η,e.join X 0⟫_ℝ
      rw [hωX,real_inner_smul_right]
      dsimp [η]
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hω1,one_pow,mul_one]
      nlinarith [norm_pos_iff.mpr hX0]
    · intro t ht Y hY
      refine ⟨hEsc.cone.smul_mem t ht Y hY.1,?_⟩
      change (D+ε)*‖t • Y‖ < ⟪η,e.join (t • Y) 0⟫_ℝ
      rw [norm_smul,Real.norm_of_nonneg ht.le,e.join_smul_zero,real_inner_smul_right]
      have hlt := mul_lt_mul_of_pos_left hY.2 ht
      nlinarith
    · intro Y hY
      exact hEsc.cone.separated Y hY.1
  obtain ⟨σ,hbad⟩ := hEsc.no_gain 𝒞' (fun _ hy => hy.1) hC' 1 one_pos ε hε
  have hmem := (interior_subset hη : η ∈ exponents Ψ) σ
  apply hbad
  let S : Set (Config n) := {x | e.leaving x ∈ 𝒞' ∧ ‖e.staying x‖ < 1*‖e.leaving x‖}
  have hSo : IsOpen S := (hC'.isOpen.preimage e.continuous_leaving).inter
    (isOpen_lt e.continuous_staying.norm (continuous_const.mul e.continuous_leaving.norm))
  have hf : Continuous (fun x : Config n => Real.exp ((D+ε)*‖e.leaving x‖)) :=
    Real.continuous_exp.comp (continuous_const.mul e.continuous_leaving.norm)
  refine (hmem.restrict S).of_le_mul (c := 1) (hf.aestronglyMeasurable.smul (hΨ σ)).restrict
    (ae_restrict_of_forall_mem hSo.measurableSet fun x hx => ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _),one_mul]
  have hlt := hx.1.2
  change (D+ε)*‖e.leaving x‖ < ⟪η,e.join (e.leaving x) 0⟫_ℝ at hlt
  rw [scalar_vacuum_join_leaving e x] at hlt
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hlt.le) (norm_nonneg _)

/-- Any escape datum with no spectators forces all full-support
directions to be contacts of the same D2 exponent domain. -/
theorem scalar_escape_all_contacts (hU : IsExponentDomain (interior (exponents Ψ)))
    (hΨ : ∀ σ, AEStronglyMeasurable (Ψ σ) volume)
    (hn : 1 ≤ n) {e : Division n m 0} {𝒞 : Set (Config m)} (hEsc : IsEscape Ψ e D 𝒞) :
    ∀ x ∈ scalarFullSupport n, Touches (interior (exponents Ψ)) 0 (scalarNormalize x) := by
  obtain ⟨ω,hω,hωfull⟩ := scalar_escape_has_fullContact hU hΨ hn hEsc
  exact scalar_fullContact_all hU hn hω hωfull

end MolecularGround

namespace MolecularGround
/-- D4 supplies a nonzero localized vacuum ion. Its energy is exactly
zero by the existing Descent lemma, hence E=-D²/2. -/
lemma scalar_vacuum_energy (ion : IonAtInfinity)
    {mol : Molecule} {n m : ℕ} {E D : ℝ} {Ψ : Spins n → Config n → ℂ}
    {e : Division n m 0} {𝒞 : Set (Config m)}
    (hΨ : IsLocalizedEigenvector mol E Ψ) (hEsc : IsEscape Ψ e D 𝒞) :
    E = -D^2/2 := by
  obtain ⟨w,hw,_⟩ := ion mol n m 0 E D Ψ e 𝒞 hΨ hEsc
  linarith [hw.energy_eq_zero]

end MolecularGround

namespace MolecularGround
variable {n m : ℕ} {Ψ : Spins n → Config n → ℂ} {D : ℝ}

end MolecularGround

namespace MolecularGround
variable {n : ℕ}

end MolecularGround
