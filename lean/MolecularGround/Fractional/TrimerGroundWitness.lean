module

public import MolecularGround.Fractional.TrimerStatements
public import MolecularGround.Fractional.SectorLocalizedCore
public import MolecularGround.Analysis.StateLength
public import MolecularGround.Analysis.Factors

/-! Selection of ground states for the equilateral trimer. -/

open MeasureTheory
open MolecularGround.State

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

theorem exists_neutral_ground : ∃ s : State g.molecule 3, s.IsGround := by
  exact (binding localCompactness g.molecule 2
    (groundEnergy_strictBinding _ _ (by rw [Molecule.totalCharge]; change _ < ∑ _ : Fin 3, (1 : ℝ); norm_num))).1

private def singlet (τ : Spins 2) : ℝ :=
  (((τ 0 : ℕ) - (τ 1 : ℕ) : ℤ) : ℝ) / Real.sqrt 2

private lemma singlet_sign (π : Equiv.Perm (Fin 2)) (τ : Spins 2) :
    singlet (τ ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * singlet τ := by
  have h : ∀ (π : Equiv.Perm (Fin 2)) (τ : Fin 2 → Fin 2),
      ((τ (π 0) : ℕ) - (τ (π 1) : ℕ) : ℤ) = Equiv.Perm.sign π * ((τ 0 : ℕ) - (τ 1 : ℕ)) := by
    decide
  simp only [singlet, Function.comp_apply, h π τ, Int.cast_mul, mul_div_assoc]

private lemma singlet_norm : ∑ τ, singlet τ ^ 2 = 1 := by
  have hu : (Finset.univ : Finset (Spins 2)) = {![0,0], ![0,1], ![1,0], ![1,1]} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [singlet, div_pow, Real.sq_sqrt]

private theorem length_state {mol : Molecule} {n : ℕ} (s : State mol n) (hs : s.IsGround)
    (χ : Spins n → ℝ) (hχ : ∀ (π : Equiv.Perm (Fin n)) τ,
      χ (τ ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * χ τ) (hn : ∑ τ, χ τ ^ 2 = 1) :
    ∃ t : State mol n, t.IsGround ∧ ∀ σ x, t.ψ σ x = χ σ • (s.length x : ℂ) := by
  have hw := s.hasH1Gradient_length
  have h1 : ∀ τ, HasH1Gradient (fun x => χ τ • (s.length x : ℂ))
      fun q x => χ τ • (s.lengthGradient q x : ℂ) := fun τ => hw.ofReal.const_smul (χ τ)
  let t : State mol n := of _ _ h1 fun π τ => by
    filter_upwards [s.length_permute π] with x hx
    rw [hx, hχ]
    simp only [Complex.real_smul]
    push_cast
    ring
  -- the energy of `t` is not larger
  have h2 : ∀ τ, energyForm mol (t.ψ τ) (t.grad τ) ≤ χ τ ^ 2 * s.energy := fun τ => by
    have i1 : ∀ σ, Integrable fun x => 1 / 2 * ∑ q, ‖s.grad σ q x‖ ^ 2 +
        mol.coulombEnergy x * ‖s.ψ σ x‖ ^ 2 := fun σ =>
      (s.hasH1Gradient σ).integrable_kinetic.add ((s.hasH1Gradient σ).integrable_coulomb mol)
    have h3 : χ τ ^ 2 * s.energy = ∫ x, χ τ ^ 2 * ∑ σ, (1 / 2 * ∑ q, ‖s.grad σ q x‖ ^ 2 +
        mol.coulombEnergy x * ‖s.ψ σ x‖ ^ 2) := by
      rw [integral_const_mul, integral_finsetSum _ fun σ _ => i1 σ]
      rfl
    rw [h3]
    refine integral_mono ((h1 τ).integrable_kinetic.add ((h1 τ).integrable_coulomb mol))
      ((integrable_finsetSum _ fun σ _ => i1 σ).const_mul _) fun x => ?_
    change 1 / 2 * ∑ q, ‖χ τ • (s.lengthGradient q x : ℂ)‖ ^ 2 +
      mol.coulombEnergy x * ‖χ τ • (s.length x : ℂ)‖ ^ 2 ≤ _
    simp only [norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, s.length_sq,
      totalDensity, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h4 : ∑ q, s.lengthGradient q x ^ 2 ≤ ∑ σ, ∑ q, ‖s.grad σ q x‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun q _ => s.lengthGradient_sq_le q x
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (χ τ))
    linarith
  have h3 : ∀ τ, ∫ x, ‖t.ψ τ x‖ ^ 2 = χ τ ^ 2 * s.normSq := fun τ => by
    rw [normSq_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [t, of, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, s.length_sq]
  have ht : t.IsNormalized := by
    unfold State.IsNormalized
    simp_rw [h3, show s.normSq = 1 from hs.1, mul_one]
    exact hn
  have hu : t.energy ≤ s.energy := by
    rw [t.energy_eq]
    refine (Finset.sum_le_sum (fun τ _ => h2 τ)).trans_eq ?_
    rw [← Finset.sum_mul, show ∑ τ, χ τ ^ 2 = 1 from hn, one_mul]
  refine ⟨t, ⟨ht, le_antisymm ((EReal.coe_le_coe_iff.mpr hu).trans_eq hs.2) ?_⟩, fun _ _ => rfl⟩
  exact iInf_le (fun u : {u : State mol n // u.IsNormalized} => (u.1.energy : EReal)) ⟨t, ht⟩

/-- The length construction of State.length_equation retains a normalized
real singlet and preserves the complete spin-summed configuration density. -/
theorem exists_real_ionSinglet :
    ∃ t : State g.molecule 2, g.IsIonSinglet t ∧ ∀ σ x, (t.ψ σ x).im = 0 := by
  obtain ⟨s, hs⟩ := (binding localCompactness g.molecule 1
    (groundEnergy_strictBinding _ _ (by rw [Molecule.totalCharge]; change _ < ∑ _ : Fin 3, (1 : ℝ); norm_num))).1
  obtain ⟨t, ht, htψ⟩ := length_state s hs singlet singlet_sign singlet_norm
  refine ⟨t, ⟨ht, ?_, ?_⟩, ?_⟩
  · intro σ h
    exact ae_of_all _ fun x => by simp [htψ, singlet, h]
  · exact ae_of_all _ fun x => by simp [htψ, singlet, neg_div]
  · intro σ x
    simp [htψ, Complex.real_smul]

private def ups (σ : Spins 3) : ℕ := (Finset.univ.filter fun i => σ i = 0).card

private lemma ups_perm (π : Equiv.Perm (Fin 3)) (σ : Spins 3) : ups (σ ∘ π) = ups σ := by
  unfold ups
  simp only [Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp π (fun i => if σ i = 0 then 1 else 0 : Fin 3 → ℕ)

private def mult (p : Spins 2) : ℕ := if p 0 = p 1 then 1 else 3

set_option maxHeartbeats 800000 in
private lemma spin_count : ∀ τ : Spins 3,
    ∑ p : Spins 2, mult p * ∑ σ : Spins 3,
      (if ups σ = 2 then if p ∘ σ = τ then 1 else 0 else 0) = 3 := by
  decide +kernel

private lemma spin_sum (f : Spins 3 → ℝ) :
    ∑ p : Spins 2, (mult p : ℝ) * ∑ σ : Spins 3, (if ups σ = 2 then f (p ∘ σ) else 0) =
      3 * ∑ τ, f τ := by
  have hc (τ : Spins 3) : ∑ p : Spins 2, (mult p : ℝ) * ∑ σ : Spins 3,
      (if ups σ = 2 then if p ∘ σ = τ then (1 : ℝ) else 0 else 0) = 3 := by
    exact_mod_cast spin_count τ
  conv_rhs =>
    rw [Finset.mul_sum]
    arg 2; ext τ; rw [← hc τ, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Spins 3))]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Spins 3)) (t := Finset.univ (α := Spins 3))]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : ups σ = 2 <;> simp [h]

private def part : Bool → ℂ →L[ℝ] ℝ
  | true => Complex.reCLM
  | false => Complex.imCLM

private def takePart {mol : Molecule} (s : State mol 3) (p : Spins 2) (b : Bool) :
    State mol 3 :=
  of _ _ (fun σ : Spins 3 =>
    (((s.hasH1Gradient (p ∘ σ)).clm (part b)).ofReal.const_smul
      (if ups σ = 2 then (1 : ℝ) else 0))) fun π σ => by
    filter_upwards [s.antisymmetric π (p ∘ σ)] with x hx
    rw [ups_perm, ← Function.comp_assoc, hx]
    cases b <;> simp [part]

section
variable {mol : Molecule} (s : State mol 3)

private lemma split_sq (σ : Spins 3) (z : ℂ) :
    ∑ b : Bool, ‖(if ups σ = 2 then (1 : ℝ) else 0) • (part b z : ℂ)‖ ^ 2 =
      if ups σ = 2 then ‖z‖ ^ 2 else 0 := by
  by_cases h : ups σ = 2 <;>
    simp [h, part, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma split_mass :
    ∑ p : Spins 2, (mult p : ℝ) * ∑ b : Bool, (takePart s p b).normSq = 3 * s.normSq := by
  unfold normSq
  rw [← spin_sum]
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_finsetSum _ (fun b _ => ((takePart s p b).hasH1Gradient σ).integrable_sq)]
  simp only [takePart, of, split_sq]
  by_cases h : ups σ = 2 <;> simp [h]

private lemma split_energy :
    ∑ p : Spins 2, (mult p : ℝ) * ∑ b : Bool, (takePart s p b).energy = 3 * s.energy := by
  simp_rw [energy_eq]
  rw [← spin_sum]
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold energyForm
  rw [← integral_finsetSum]
  swap
  · exact fun b _ => ((takePart s p b).hasH1Gradient σ).integrable_kinetic.add
      ((takePart s p b).integrable_coulomb σ)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  conv_lhs =>
    arg 2; ext x; lhs; rhs; rw [Finset.sum_comm]
  simp only [takePart, of, split_sq]
  by_cases h : ups σ = 2 <;> simp [h]

private lemma select_part (hs : s.IsGround) :
    ∃ p b, 0 < (takePart s p b).normSq ∧ (takePart s p b).excess s.energy = 0 := by
  have hM := split_mass s
  rw [show s.normSq = 1 from hs.1, mul_one] at hM
  have hp : ∃ p b, 0 < (takePart s p b).normSq := by
    by_contra! h
    have hz (p b) := le_antisymm (h p b) (takePart s p b).normSq_nonneg
    simp [hz] at hM
  obtain ⟨p, b, hb⟩ := hp
  refine ⟨p, b, hb, ?_⟩
  have he : ∑ q : Spins 2, (mult q : ℝ) *
      ∑ a : Bool, (takePart s q a).excess s.energy = 0 := by
    simp only [excess, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum,
      mul_left_comm (↑(mult _)) s.energy, split_energy, hM]
    ring
  have hn (q : Spins 2) (a : Bool) := (takePart s q a).excess_nonneg hs.2.le
  have hpz := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ =>
    mul_nonneg (Nat.cast_nonneg (mult q)) (Finset.sum_nonneg fun a _ => hn q a))).mp he p
      (Finset.mem_univ p)
  have hpos : (mult p : ℝ) ≠ 0 := by unfold mult; split <;> norm_num
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hn p a)).mp
    ((mul_eq_zero.mp hpz).resolve_left hpos) b (Finset.mem_univ b)

private lemma normalize {n : ℕ} (u : State mol n) (h0 : 0 < u.normSq)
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

/-- Real spin-projection selection preserves every spatial symmetry of the input. -/
theorem select_real_spinHalf (hs : s.IsGround) :
    ∃ t : State mol 3, t.IsGround ∧ (∀ σ x, (t.ψ σ x).im = 0) ∧
      (∀ σ, (Finset.univ.filter fun i => σ i = 0).card ≠ 2 → ∀ x, t.ψ σ x = 0) ∧
      ∀ R : Config 3 → Config 3, (∀ σ, ∀ᵐ x, s.ψ σ (R x) = s.ψ σ x) →
        ∀ σ, ∀ᵐ x, t.ψ σ (R x) = t.ψ σ x := by
  obtain ⟨p,b,hb,he⟩ := select_part s hs
  obtain ⟨t,ht,c,hc⟩ := normalize _ hb hs.2 he
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · intro σ x
    by_cases h : ups σ = 2 <;> simp [hc, takePart, of, h]
  · intro σ h x
    change ups σ ≠ 2 at h
    simp [hc, takePart, of, h]
  · intro R hR σ
    filter_upwards [hR (p ∘ σ)] with x hx
    simp only [hc, takePart, of, hx]

end

theorem exists_neutralMember_iff :
    (∃ t : State g.molecule 3, g.IsNeutralMember t) ↔
      ∃ s : State g.molecule 3, s.IsGround ∧ ∀ σ, ∀ᵐ x, s.ψ σ (g.reflectConfig x) = s.ψ σ x := by
  constructor
  · rintro ⟨t, ht, _, hr, _⟩
    exact ⟨t,ht,hr⟩
  · rintro ⟨s,hs,hr⟩
    obtain ⟨t, ht, hreal, hspin, hsym⟩ := select_real_spinHalf s hs
    exact ⟨t, ht, fun σ => ae_of_all _ (hreal σ), hsym _ hr,
      fun σ h => ae_of_all _ (hspin σ h)⟩

end MolecularGround.Fractional.EquilateralTrimer
