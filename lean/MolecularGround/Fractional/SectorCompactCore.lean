module

public import MolecularGround.Fractional.SectorExteriorBump
public import MolecularGround.Analysis.Compactness
public import MolecularGround.Analysis.BoundedGradient

/-! Smooth compact approximation of antisymmetric Coulomb trials. -/

open MeasureTheory Filter Topology Equiv
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ}

/-- Hardy's estimate makes the Coulomb form continuous under strong `H¹` convergence. -/
theorem tendsto_coulombEnergyForm {mol : Molecule} {u : ℕ → Config n → ℂ}
    {du : ℕ → Fin n × Fin 3 → Config n → ℂ} {v : Config n → ℂ}
    {dv : Fin n × Fin 3 → Config n → ℂ}
    (hu : ∀ k, HasH1Gradient (u k) (du k)) (hv : HasH1Gradient v dv)
    (hL : L2Limit Set.univ u v) (hD : ∀ p, L2Limit Set.univ (fun k => du k p) (dv p)) :
    Tendsto (fun k => energyForm mol (u k) (du k)) atTop (𝓝 (energyForm mol v dv)) := by
  obtain ⟨C, _, hC⟩ := exists_coulomb_bound mol n
  have hV : L2Limit Set.univ (fun k x => mol.coulombEnergy x • u k x)
      (fun x => mol.coulombEnergy x • v x) := by
    refine L2Limit.of_integral_sq_sub (fun k => (hu k).memLp_coulombEnergy_smul)
      hv.memLp_coulombEnergy_smul ?_
    have h0 := (tendsto_finsetSum Finset.univ fun p _ => (hD p).tendsto_integral_sq_sub).const_mul C
    simp only [Finset.sum_const_zero, mul_zero] at h0
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) h0
    simpa only [smul_sub] using hC _ _ ((hu k).sub hv)
  have hPot := hV.integral_inner hL
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq] at hPot
  have hKin := (tendsto_finsetSum Finset.univ fun p _ => (hD p).tendsto_integral_sq).const_mul
    (1 / 2 : ℝ)
  simpa only [(hu _).energyForm_eq, hv.energyForm_eq] using hKin.add hPot

private def sectorPermutationSign (π : Perm (Fin n)) : ℝ := ((Perm.sign π : ℤ) : ℝ)

private lemma sectorPermutationSign_mul (π τ : Perm (Fin n)) :
    sectorPermutationSign (π * τ) = sectorPermutationSign π * sectorPermutationSign τ := by
  simp [sectorPermutationSign, Perm.sign_mul]

private lemma sectorPermutationSign_sq (π : Perm (Fin n)) :
    sectorPermutationSign π * sectorPermutationSign π = 1 := by
  rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [sectorPermutationSign, h]

private def sectorAlternatingSum (u : Spins n → Config n → ℂ) (σ : Spins n) (x : Config n) : ℂ :=
  ∑ π : Perm (Fin n), sectorPermutationSign π • u (σ ∘ π) (permute π x)

private lemma sectorAlternatingSum_antisymmetric (u : Spins n → Config n → ℂ) :
    IsAntisymmetric (sectorAlternatingSum u) := by
  intro τ σ
  apply ae_of_all
  intro x
  simp only [sectorAlternatingSum, Complex.real_smul, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft τ) (fun π =>
    ((Perm.sign τ : ℤ) : ℂ) * ((sectorPermutationSign π : ℂ) * u (σ ∘ π) (permute π x)))]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hx : permute π (permute τ x) = permute (τ * π) x := by ext q; rfl
  have hs : (σ ∘ ⇑τ) ∘ ⇑π = σ ∘ ⇑(τ * π) := rfl
  rw [show ((Perm.sign τ : ℤ) : ℂ) = (sectorPermutationSign τ : ℂ) from by
    simp [sectorPermutationSign]]
  change _ = (sectorPermutationSign τ : ℂ) * ((sectorPermutationSign (τ * π) : ℂ) *
    u (σ ∘ ⇑(τ * π)) (permute (τ * π) x))
  rw [hx, hs, sectorPermutationSign_mul, Complex.ofReal_mul,
    ← mul_assoc (sectorPermutationSign τ : ℂ) ((sectorPermutationSign τ : ℂ) * (sectorPermutationSign π : ℂ)),
    ← mul_assoc (sectorPermutationSign τ : ℂ) (sectorPermutationSign τ : ℂ),
    ← Complex.ofReal_mul, sectorPermutationSign_sq, Complex.ofReal_one, one_mul]

private def sectorAlternatingGradient (G : Spins n → Fin n × Fin 3 → Config n → ℂ)
    (σ : Spins n) (p : Fin n × Fin 3) (x : Config n) : ℂ :=
  ∑ π : Perm (Fin n), sectorPermutationSign π • G (σ ∘ π) (π.symm p.1, p.2) (permute π x)

private lemma sectorAlternatingSum_hasH1 {u : Spins n → Config n → ℂ}
    {G : Spins n → Fin n × Fin 3 → Config n → ℂ}
    (h : ∀ σ, HasH1Gradient (u σ) (G σ)) (σ : Spins n) :
    HasH1Gradient (sectorAlternatingSum u σ) (sectorAlternatingGradient G σ) := by
  refine HasH1Gradient.sum Finset.univ fun π _ => ?_
  have hπ := (h (σ ∘ π)).reindex (Equiv.prodCongr π (Equiv.refl (Fin 3))).symm
  change HasH1Gradient (fun x => u (σ ∘ π) (permuteL π x))
    (fun p x => G (σ ∘ π) (π.symm p.1, p.2) (permuteL π x)) at hπ
  simpa only [permuteL_apply] using hπ.const_smul (sectorPermutationSign π)

private lemma isTest_sectorAlternatingSum {u : Spins n → Config n → ℂ}
    (h : ∀ σ, IsTest (u σ)) (σ : Spins n) : IsTest (sectorAlternatingSum u σ) := by
  have hπ (π : Perm (Fin n)) :
      IsTest (fun x => sectorPermutationSign π • u (σ ∘ π) (permute π x)) := by
    simp_rw [← permuteL_apply]
    exact IsTest.smul contDiff_const
      ⟨(h (σ ∘ π)).smooth.comp (permuteL π).contDiff,
        (h (σ ∘ π)).compact.comp_homeomorph (permuteL π).toHomeomorph⟩
  unfold sectorAlternatingSum
  generalize (Finset.univ : Finset (Perm (Fin n))) = S
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨contDiff_const, HasCompactSupport.zero⟩
  | insert t S ht ih =>
      simp only [Finset.sum_insert ht]
      exact ⟨(hπ t).smooth.add ih.smooth, (hπ t).compact.add ih.compact⟩

private lemma sectorAlternatingSum_ae {u : Spins n → Config n → ℂ}
    (ha : IsAntisymmetric u) (σ : Spins n) :
    sectorAlternatingSum u σ =ᵐ[volume] fun x => (n.factorial : ℝ) • u σ x := by
  filter_upwards [ae_all_iff.2 fun π => ha π σ] with x hx
  unfold sectorAlternatingSum
  have h (π : Perm (Fin n)) : sectorPermutationSign π • u (σ ∘ π) (permute π x) = u σ x := by
    rw [hx, Complex.real_smul]
    change (sectorPermutationSign π : ℂ) * ((sectorPermutationSign π : ℂ) * _) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, sectorPermutationSign_sq, Complex.ofReal_one, one_mul]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul ℝ]


private lemma l2Limit_bounded_multipliers {f : Config n → ℂ} (hf : MemLp f 2 volume)
    {b C : ℝ} {a : ℕ → Config n → ℝ} (hm : ∀ k, Continuous (a k))
    (hC : ∀ k x, |a k x| ≤ C) (ha : ∀ x, ∀ᶠ k in atTop, a k x = b) :
    L2Limit Set.univ (fun k x => a k x • f x) (fun x => b • f x) := by
  have hL (k : ℕ) : MemLp (fun x => a k x • f x) 2 volume :=
    memLp_smul_of_bounded (hm k).aestronglyMeasurable (hC k) hf
  have h := hf.const_smul b
  refine L2Limit.of_integral_sq_sub hL h ?_
  have ht : Tendsto (fun k => ∫ x, ‖a k x • f x - b • f x‖ ^ 2)
      atTop (𝓝 (∫ _ : Config n, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (C + |b|) ^ 2 * ‖f x‖ ^ 2)
      (fun k => ((hL k).sub h).aestronglyMeasurable.norm.pow 2)
      ((hf.integrable_norm_pow two_ne_zero).const_mul _) (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · have hdiff : |a k x - b| ≤ C + |b| :=
        (abs_sub _ _).trans (add_le_add (hC k x) le_rfl)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hdiff 2) (sq_nonneg _)
    · refine tendsto_const_nhds.congr' ((ha x).mono fun k hk => ?_)
      simp [hk]
  simpa using ht

private lemma exists_compact_cutoff_approx {f : Config n → ℂ}
    {G : Fin n × Fin 3 → Config n → ℂ} (h : HasH1Gradient f G) :
    ∃ (v : ℕ → Config n → ℂ) (V : ℕ → Fin n × Fin 3 → Config n → ℂ),
      (∀ k, HasCompactSupport (v k) ∧ HasH1Gradient (v k) (V k)) ∧
      L2Limit Set.univ v f ∧ ∀ p, L2Limit Set.univ (fun k => V k p) (G p) := by
  let b : ContDiffBump (0 : Config n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let hb : IsTest b := ⟨b.contDiff, b.hasCompactSupport⟩
  let r (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  let a (k : ℕ) (x : Config n) : ℝ := b (r k • x)
  have hr (k : ℕ) : 0 < r k := by positivity
  have hr1 (k : ℕ) : r k ≤ 1 := by
    dsimp only [r]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ha (k : ℕ) : IsTest (a k) :=
    ⟨b.contDiff.comp (contDiff_const_smul _), b.hasCompactSupport.comp_smul (hr k).ne'⟩
  have ha1 (k : ℕ) (x : Config n) : |a k x| ≤ 1 :=
    (abs_of_nonneg (b.nonneg)).trans_le b.le_one
  have hbd (p : Fin n × Fin 3) : ∃ C ≥ 0, ∀ x, |partialDeriv p b x| ≤ C := by
    let ht := hb.partialDeriv p
    obtain ⟨C, hC⟩ := ht.compact.isCompact.exists_bound_of_continuousOn
      ht.smooth.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport (partialDeriv p b)
    · simpa only [Real.norm_eq_abs] using (hC x hx).trans (le_max_left _ _)
    · have hz : partialDeriv p b x = 0 :=
        not_not.mp (fun hz => hx (subset_tsupport _ hz))
      rw [hz, abs_zero]
      exact le_max_right _ _
  choose C hC0 hC using hbd
  have had (k : ℕ) (p : Fin n × Fin 3) (x : Config n) : |partialDeriv p (a k) x| ≤ C p := by
    rw [show a k = fun z => b (r k • z) from rfl, partialDeriv_comp_smul, smul_eq_mul, abs_mul,
      abs_of_nonneg (hr k).le]
    exact (mul_le_mul_of_nonneg_left (hC p _) (hr k).le).trans
      (mul_le_of_le_one_left (hC0 p) (hr1 k))
  have hbounded (k : ℕ) : IsBoundedSmooth (a k) := by
    refine ⟨(ha k).smooth, ⟨1, ha1 k⟩, ∑ p, C p, fun p x => (had k p x).trans ?_⟩
    exact Finset.single_le_sum (fun p _ => hC0 p) (Finset.mem_univ p)
  have ht : Tendsto r atTop (𝓝 0) := by
    simpa only [r, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0))
  have hball (k : ℕ) (x : Config n) (hx : ‖r k • x‖ < 1 / 2) : a k x = 1 :=
    b.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right, b] using hx.le)
  have hevent (x : Config n) : ∀ᶠ k in atTop, ‖r k • x‖ < 1 / 2 := by
    have hz := (ht.smul_const x).norm
    simp only [zero_smul, norm_zero] at hz
    exact hz.eventually (gt_mem_nhds (by norm_num))
  have hderiv (k : ℕ) (x : Config n) (p : Fin n × Fin 3) (hx : ‖r k • x‖ < 1 / 2) :
      partialDeriv p (a k) x = 0 := by
    apply partialDeriv_eq_zero_of_eq_one
      (V := {y | ‖r k • y‖ < 1 / 2})
    · exact isOpen_lt (continuous_const_smul _).norm continuous_const
    · exact hball k
    · exact hx
  refine ⟨fun k x => a k x • f x, fun k => mulGradient (a k) f G,
    fun k => ⟨(ha k).compact.smul_right, h.mul (hbounded k)⟩, ?_, ?_⟩
  · simpa only [one_smul] using l2Limit_bounded_multipliers h.memLp
      (fun k => (ha k).smooth.continuous) ha1 (fun x => (hevent x).mono (fun k hk => hball k x hk))
  · intro p
    have h0 := l2Limit_bounded_multipliers (h.memLp_gradient p)
      (fun k => (ha k).smooth.continuous) ha1 (fun x => (hevent x).mono (fun k hk => hball k x hk))
    have h1 := l2Limit_bounded_multipliers h.memLp
      (fun k => ((ha k).partialDeriv p).smooth.continuous) (fun k => had k p)
      (fun x => (hevent x).mono (fun k hk => hderiv k x p hk))
    change L2Limit Set.univ (fun k x => a k x • G p x + partialDeriv p (a k) x • f x) (G p)
    simpa only [one_smul, zero_smul, add_zero] using h0.add h1


private def sectorH1Error (f v : Config n → ℂ)
    (df dv : Fin n × Fin 3 → Config n → ℂ) : ℝ :=
  (∫ x, ‖f x - v x‖ ^ 2) + ∑ p, ∫ x, ‖df p x - dv p x‖ ^ 2

private lemma tendsto_sectorH1Error {u : ℕ → Config n → ℂ} {f : Config n → ℂ}
    {U : ℕ → Fin n × Fin 3 → Config n → ℂ} {F : Fin n × Fin 3 → Config n → ℂ}
    (h : L2Limit Set.univ u f) (hd : ∀ p, L2Limit Set.univ (fun k => U k p) (F p)) :
    Tendsto (fun k => sectorH1Error (u k) f (U k) F) atTop (𝓝 0) := by
  simpa only [sectorH1Error, Finset.sum_const_zero, add_zero] using
    h.tendsto_integral_sq_sub.add
      (tendsto_finsetSum Finset.univ fun p _ => (hd p).tendsto_integral_sq_sub)

private lemma sectorH1Error_triangle {u v w : Config n → ℂ}
    {U V W : Fin n × Fin 3 → Config n → ℂ}
    (hu : HasH1Gradient u U) (hv : HasH1Gradient v V) (hw : HasH1Gradient w W) :
    sectorH1Error u w U W ≤ 2 * sectorH1Error u v U V + 2 * sectorH1Error v w V W := by
  have htri {f g h : Config n → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
      (hh : MemLp h 2 volume) :
      (∫ x, ‖f x - h x‖ ^ 2) ≤ 2 * (∫ x, ‖f x - g x‖ ^ 2) + 2 * ∫ x, ‖g x - h x‖ ^ 2 := by
    have hle := integral_sq_norm_sub_le (hf.sub hg) (hh.sub hg)
    simpa only [Pi.sub_apply, sub_sub_sub_cancel_right, norm_sub_rev (h _) (g _)] using hle
  have h0 := htri hu.memLp hv.memLp hw.memLp
  have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
    htri (hu.memLp_gradient p) (hv.memLp_gradient p) (hw.memLp_gradient p)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  unfold sectorH1Error
  linarith

/-- Smooth compactly supported functions approximate the wave and its weak
gradient in L². -/
lemma exists_smoothCompact_H1_l2Limit {f : Config n → ℂ}
    {G : Fin n × Fin 3 → Config n → ℂ} (h : HasH1Gradient f G) :
    ∃ u : ℕ → Config n → ℂ, (∀ k, IsTest (u k)) ∧
      L2Limit Set.univ u f ∧ ∀ p, L2Limit Set.univ (fun k => partialDeriv p (u k)) (G p) := by
  have hApprox (ε : ℝ) (hε : 0 < ε) :
      ∃ u : Config n → ℂ, IsTest u ∧ sectorH1Error u f (fun p => partialDeriv p u) G < ε := by
    obtain ⟨v, V, hv, hvL, hvD⟩ := exists_compact_cutoff_approx h
    obtain ⟨k, hk⟩ := ((tendsto_sectorH1Error hvL hvD).eventually
      (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
    obtain ⟨K, hK, w, hw, hwL, hwD, -⟩ := (hv k).2.exists_smoothing_compact (hv k).1
    obtain ⟨l, hl⟩ := ((tendsto_sectorH1Error hwL.mono_univ (fun p => (hwD p).mono_univ)).eventually
      (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
    exact ⟨w l, hw l, (sectorH1Error_triangle (hw l).hasH1Gradient (hv k).2 h).trans_lt
      (by linarith)⟩
  choose u hu hε using fun k : ℕ => hApprox (1 / ((k : ℝ) + 1)) (by positivity)
  have hb : ∀ k, 0 ≤ sectorH1Error (u k) f (fun p => partialDeriv p (u k)) G := by
    intro k
    unfold sectorH1Error
    positivity
  have h0 : Tendsto (fun k => sectorH1Error (u k) f (fun p => partialDeriv p (u k)) G)
      atTop (𝓝 0) :=
    squeeze_zero hb (fun k => (hε k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, hu, L2Limit.of_integral_sq_sub (fun k => (hu k).memLp) h.memLp ?_,
    fun p => L2Limit.of_integral_sq_sub (fun k => (hu k).hasH1Gradient.memLp_gradient p)
      (h.memLp_gradient p) ?_⟩
  · refine squeeze_zero (fun k => by positivity) (fun k => ?_) h0
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  · refine squeeze_zero (fun k => by positivity) (fun k => ?_) h0
    have hp : (∫ x, ‖partialDeriv p (u k) x - G p x‖ ^ 2) ≤
        ∑ p, ∫ x, ‖partialDeriv p (u k) x - G p x‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun p : Fin n × Fin 3 => ∫ x, ‖partialDeriv p (u k) x - G p x‖ ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ p)
    unfold sectorH1Error
    exact hp.trans (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))


private lemma l2Limit_sector_permute {u : ℕ → Config n → ℂ} {f : Config n → ℂ}
    (h : L2Limit Set.univ u f) (π : Perm (Fin n)) :
    L2Limit Set.univ (fun k x => u k (permute π x)) (fun x => f (permute π x)) := by
  let hπ := measurePreserving_permute π
  refine L2Limit.of_integral_sq_sub (fun k => (h.memLp k).comp_measurePreserving hπ)
    (h.memLp_limit.comp_measurePreserving hπ) (h.tendsto_integral_sq_sub.congr fun k => ?_)
  have hm : MeasurableEmbedding (permute π) := by
    rw [← funext (permuteL_apply π)]
    exact (permuteL π).toHomeomorph.measurableEmbedding
  exact (hπ.integral_comp hm (fun x => ‖u k x - f x‖ ^ 2)).symm

private lemma l2Limit_sector_ae {u v : ℕ → Config n → ℂ} {f g : Config n → ℂ}
    (h : L2Limit Set.univ u f) (hu : ∀ k, u k =ᵐ[volume] v k)
    (hf : f =ᵐ[volume] g) : L2Limit Set.univ v g := by
  refine L2Limit.of_integral_sq_sub (fun k => (h.memLp k).ae_eq (hu k))
    (h.memLp_limit.ae_eq hf) (h.tendsto_integral_sq_sub.congr fun k => ?_)
  refine integral_congr_ae ?_
  filter_upwards [hu k, hf] with x hx hy
  rw [hx, hy]

/-- Compact smooth antisymmetric waves approximate the state and its weak
gradient, spin component by spin component. -/
theorem State.exists_smoothCompact_l2Limit {mol : Molecule} (s : State mol n) :
    ∃ u : ℕ → Spins n → Config n → ℂ, (∀ k σ, IsTest (u k σ)) ∧
      (∀ k, IsAntisymmetric (u k)) ∧ (∀ σ, L2Limit Set.univ (fun k => u k σ) (s.ψ σ)) ∧
      ∀ σ p, L2Limit Set.univ (fun k => partialDeriv p (u k σ)) (s.grad σ p) := by
  classical
  choose v hv hvL hvD using fun σ => exists_smoothCompact_H1_l2Limit (s.hasH1Gradient σ)
  let c : ℝ := (n.factorial : ℝ)⁻¹
  have hc : c * (n.factorial : ℝ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n)
  let w (k : ℕ) (σ : Spins n) := v σ k
  let W (k : ℕ) (σ : Spins n) (p : Fin n × Fin 3) := partialDeriv p (w k σ)
  let u (k : ℕ) (σ : Spins n) (x : Config n) := c • sectorAlternatingSum (w k) σ x
  let U (k : ℕ) (σ : Spins n) (p : Fin n × Fin 3) (x : Config n) :=
    c • sectorAlternatingGradient (W k) σ p x
  have hu (k : ℕ) (σ : Spins n) : IsTest (u k σ) :=
    (isTest_sectorAlternatingSum (fun τ => hv τ k) σ).smul contDiff_const
  have hU (k : ℕ) (σ : Spins n) : HasH1Gradient (u k σ) (U k σ) :=
    (sectorAlternatingSum_hasH1 (fun τ => (hv τ k).hasH1Gradient) σ).const_smul c
  have hψ (σ : Spins n) :
      (fun x => c • sectorAlternatingSum s.ψ σ x) =ᵐ[volume] s.ψ σ :=
    (sectorAlternatingSum_ae s.antisymmetric σ).mono fun x hx => by
      change c • sectorAlternatingSum s.ψ σ x = _
      simp only [hx, smul_smul, hc, one_smul]
  refine ⟨u, hu, fun k π σ => ?_, fun σ => ?_, fun σ p => ?_⟩
  · filter_upwards [sectorAlternatingSum_antisymmetric (w k) π σ] with x hx
    change c • sectorAlternatingSum (w k) (σ ∘ π) (permute π x) =
      ((Perm.sign π : ℤ) : ℂ) * (c • sectorAlternatingSum (w k) σ x)
    rw [hx]
    simp only [Complex.real_smul]
    ring
  · have raw : L2Limit Set.univ (fun k => sectorAlternatingSum (w k) σ)
        (sectorAlternatingSum s.ψ σ) :=
      L2Limit.sum fun π _ => (l2Limit_sector_permute (hvL (σ ∘ π)) π).const_smul
        (sectorPermutationSign π)
    exact l2Limit_sector_ae (raw.const_smul c) (fun _ => .rfl) (hψ σ)
  · have raw : L2Limit Set.univ (fun k => sectorAlternatingGradient (W k) σ p)
        (sectorAlternatingGradient s.grad σ p) :=
      L2Limit.sum fun π _ => (l2Limit_sector_permute (hvD (σ ∘ π) (π.symm p.1, p.2)) π).const_smul
        (sectorPermutationSign π)
    have h1 (k : ℕ) : U k σ p =ᵐ[volume] partialDeriv p (u k σ) :=
      (hU k σ).gradient_ae_eq (hu k σ).hasH1Gradient .rfl p
    have h2 := ((sectorAlternatingSum_hasH1 s.hasH1Gradient σ).const_smul c).gradient_ae_eq
      (s.hasH1Gradient σ) (hψ σ) p
    exact l2Limit_sector_ae (raw.const_smul c) h1 h2


private lemma energyForm_test_const_smul {mol : Molecule} {u : Config n → ℂ}
    (hu : IsTest u) (c : ℝ) :
    energyForm mol (fun x => c • u x) (fun p => partialDeriv p (fun x => c • u x)) =
      c ^ 2 * energyForm mol u (fun p => partialDeriv p u) := by
  have hd (p : Fin n × Fin 3) (x : Config n) :
      partialDeriv p (fun x => c • u x) x = c • partialDeriv p u x := by
    change fderiv ℝ (c • u) x (EuclideanSpace.single p 1) = _
    rw [fderiv_const_smul (hu.smooth.differentiable (by simp) x), smul_apply, partialDeriv]
  unfold energyForm
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  ring

/-- A normalized Coulomb state is approximated in energy by normalized
smooth compact antisymmetric waves. The convergence also holds for any
particle-number shift of the form. -/
theorem State.exists_normalized_smoothCompact_energyApproximants {mol : Molecule} (s : State mol n)
    (hs : s.IsNormalized) :
    ∃ u : ℕ → Spins n → Config n → ℂ, (∀ k σ, IsTest (u k σ)) ∧
      (∀ k, IsAntisymmetric (u k)) ∧ (∀ k, sectorNormSq (u k) = 1) ∧
      ∀ shift : ℝ, Tendsto (fun k => (∑ σ,
        energyForm mol (u k σ) (fun p => partialDeriv p (u k σ))) +
        shift * (n : ℝ) * sectorNormSq (u k)) atTop (𝓝 (s.energy + shift * (n : ℝ))) := by
  obtain ⟨v, hv, hvAnti, hvL, hvD⟩ := State.exists_smoothCompact_l2Limit s
  let m (k : ℕ) := sectorNormSq (v k)
  have hM : Tendsto m atTop (𝓝 1) := by
    have h := tendsto_finsetSum Finset.univ fun σ _ => (hvL σ).tendsto_integral_sq
    exact h.trans_eq (congrArg nhds hs)
  obtain ⟨N, hN⟩ := (hM.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists_forall_of_atTop
  let c (k : ℕ) : ℝ := (Real.sqrt (m (k + N)))⁻¹
  have hc (k : ℕ) : c k ^ 2 = (m (k + N))⁻¹ := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (hN _ (Nat.le_add_left N k)).le]
  let u (k : ℕ) (σ : Spins n) (x : Config n) := c k • v (k + N) σ x
  have hNorm (k : ℕ) : sectorNormSq (u k) = 1 := by
    simp only [sectorNormSq, u, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul,
      ← Finset.mul_sum]
    change c k ^ 2 * m (k + N) = 1
    rw [hc, inv_mul_cancel₀ (hN _ (Nat.le_add_left N k)).ne']
  refine ⟨u, fun k σ => (hv _ σ).smul contDiff_const, fun k π σ => ?_, hNorm, fun shift => ?_⟩
  · filter_upwards [hvAnti (k + N) π σ] with x hx
    change c k • v (k + N) (σ ∘ π) (permute π x) =
      ((Perm.sign π : ℤ) : ℂ) * (c k • v (k + N) σ x)
    rw [hx]
    simp only [Complex.real_smul]
    ring
  · have hE : Tendsto (fun k => ∑ σ, energyForm mol (v k σ) (fun p => partialDeriv p (v k σ)))
        atTop (𝓝 s.energy) :=
      tendsto_finsetSum Finset.univ fun σ _ => tendsto_coulombEnergyForm
        (fun k => (hv k σ).hasH1Gradient) (s.hasH1Gradient σ) (hvL σ) (hvD σ)
    have hscale (k : ℕ) : (∑ σ, energyForm mol (u k σ) (fun p => partialDeriv p (u k σ))) =
          (m (k + N))⁻¹ * ∑ σ, energyForm mol (v (k + N) σ) (fun p => partialDeriv p (v (k + N) σ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change energyForm mol (fun x => c k • v (k + N) σ x)
        (fun p => partialDeriv p (fun x => c k • v (k + N) σ x)) = _
      rw [energyForm_test_const_smul (hv (k + N) σ), hc]
    simp_rw [hNorm, mul_one, hscale]
    simpa only [inv_one, one_mul, Function.comp_def] using
      ((((hM.comp (tendsto_add_atTop_nat N)).inv₀ one_ne_zero).mul
        (hE.comp (tendsto_add_atTop_nat N))).add_const (shift * (n : ℝ)))

/-- A particle can be added with arbitrarily small energy cost at infinity. -/
theorem groundEnergy_succ_le (mol : Molecule) (n : ℕ) :
    groundEnergy mol (n + 1) ≤ groundEnergy mol n := by
  obtain ⟨E, hE⟩ := exists_real_integerGroundEnergies mol
  refine le_iInf fun s => ?_
  obtain ⟨u, hu, huAnti, huNorm, hE_u⟩ :=
    State.exists_normalized_smoothCompact_energyApproximants s.1 s.2
  have hlim : Tendsto (fun k => ∑ σ, energyForm mol (u k σ) (fun p => partialDeriv p (u k σ)))
      atTop (𝓝 s.1.energy) := by
    simpa only [zero_mul, zero_add, add_zero] using hE_u 0
  rw [← hE, EReal.coe_le_coe_iff]
  refine ge_of_tendsto hlim (.of_forall fun k => ?_)
  exact EReal.coe_le_coe_iff.mp ((hE _).le.trans
    (groundEnergy_succ_le_compactTrial (mol := mol) (hu k) (huNorm k) (huAnti k)))

/-- Integer Coulomb ground energies are antitone in particle number. -/
theorem groundEnergy_antitone (mol : Molecule) : Antitone (groundEnergy mol) :=
  antitone_nat_of_succ_le (groundEnergy_succ_le mol)

end MolecularGround.Fractional
