module

public import MolecularGround.Statements.Shared
public import MolecularGround.Analysis.NearlyIon
public import MolecularGround.Analysis.SecondOrder

/-!
# Nearly bound ions converge to a bound ion

Let functions of `q` electrons solve the equation `H_q w = L w` up to errors that tend to zero, with
one uniform exponential weight. By local compactness and the weight a subsequence converges in `L²`,
by the energy bound it converges in `H²`, and its limit is a localized eigenvector with the energy
`L` (`exists_localizedEigenvector`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

section Reindex

variable {ι κ F : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Other names for the coordinates. -/
lemma HasH1Gradient.reindex (s : ι ≃ κ) {f : EuclideanSpace ℝ κ → F}
    {g : κ → EuclideanSpace ℝ κ → F} (h : HasH1Gradient f g) :
    HasH1Gradient (fun x => f (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s x)) fun i x =>
      g (s i) (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s x) := by
  set T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s
  have hT := T.measurePreserving
  refine ⟨h.memLp.comp_measurePreserving hT,
    fun i => (h.memLp_gradient (s i)).comp_measurePreserving hT, fun η hη i => ?_⟩
  have hη' : IsTest fun y => η (T.symm y) :=
    ⟨hη.smooth.comp T.symm.contDiff, hη.compact.comp_homeomorph T.symm.toHomeomorph⟩
  have h1 : ∀ x, partialDeriv (s i) (fun y => η (T.symm y)) (T x) = partialDeriv i η x := by
    intro x
    have h2 : HasFDerivAt (fun y => η (T.symm y))
        ((fderiv ℝ η (T.symm (T x))).comp (T.symm : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι))
        (T x) := (hη.smooth.differentiable (by simp) _).hasFDerivAt.comp (T x)
          (T.symm : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι).hasFDerivAt
    rw [partialDeriv, h2.fderiv, T.symm_apply_apply, partialDeriv]
    change fderiv ℝ η x (T.symm _) = _
    rw [← EuclideanSpace.piLpCongrLeft_single s i (1 : ℝ), T.symm_apply_apply]
  have h3 := h.weak _ hη' (s i)
  rw [← hT.integral_comp T.toHomeomorph.measurableEmbedding,
    ← hT.integral_comp T.toHomeomorph.measurableEmbedding] at h3
  simpa only [h1, T.symm_apply_apply] using h3

end Reindex

variable {q : ℕ}

/-- Local compactness for functions of `q` electrons. -/
lemma LocalCompactness.config (h : LocalCompactness) {f : ℕ → Config q → ℂ}
    {g : ℕ → Fin q × Fin 3 → Config q → ℂ} (hf : ∀ k, HasH1Gradient (f k) (g k)) {B : ℝ}
    (hb : ∀ k, ∫ x, ‖f k x‖ ^ 2 ≤ B ∧ ∀ i, ∫ x, ‖g k i x‖ ^ 2 ≤ B) :
    ∃ (φ : ℕ → ℕ) (u : Config q → ℂ), StrictMono φ ∧ MemLp u 2 volume ∧
      ∀ R : ℝ, Tendsto (fun k => ∫ x in Metric.ball 0 R, ‖f (φ k) x - u x‖ ^ 2) atTop (𝓝 0) := by
  set s : Fin (q * 3) ≃ Fin q × Fin 3 := finProdFinEquiv.symm
  set T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s
  have hT := T.measurePreserving
  have hB : ∀ v : Config q → ℂ, MemLp v 2 volume → ∫ x, ‖v x‖ ^ 2 ≤ B →
      eLpNorm (fun x => v (T x)) 2 volume ≤ Real.toNNReal √B := by
    intro v hv hvB
    rw [show (fun x => v (T x)) = v ∘ T from rfl,
      eLpNorm_comp_measurePreserving hv.aestronglyMeasurable hT,
      ← ENNReal.ofReal_toReal hv.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ((toReal_eLpNorm_sq hv).trans_le hvB))
  obtain ⟨φ, u, hφ, hu, hlim⟩ := h (q * 3) (fun k x => f k (T x)) (fun k i x => g k (s i) (T x))
    (Real.toNNReal √B) (fun k => (hf k).reindex s) fun k =>
      ⟨hB _ (hf k).memLp (hb k).1, fun i => hB _ ((hf k).memLp_gradient _) ((hb k).2 _)⟩
  have hT' := T.symm.measurePreserving
  refine ⟨φ, fun y => u (T.symm y), hφ, hu.comp_measurePreserving hT', fun R => ?_⟩
  have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim R)).pow 2
  simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  refine h1.congr fun k => ?_
  have h2 : MemLp ((fun x => f (φ k) (T x)) - u) 2 volume :=
    ((hf (φ k)).memLp.comp_measurePreserving hT).sub hu
  refine (toReal_eLpNorm_sq (h2.restrict _)).trans ?_
  rw [← hT.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding]
  have h3 : T ⁻¹' Metric.ball 0 R = Metric.ball 0 R := by
    ext x
    simp
  rw [h3]
  simp only [T.symm_apply_apply]
  rfl

/-- One subsequence for finitely many sequences. -/
lemma LocalCompactness.config_finset (h : LocalCompactness) {κ : Type*} [DecidableEq κ]
    {f : κ → ℕ → Config q → ℂ} {g : κ → ℕ → Fin q × Fin 3 → Config q → ℂ}
    (hf : ∀ i k, HasH1Gradient (f i k) (g i k)) {B : ℝ}
    (hb : ∀ i k, ∫ x, ‖f i k x‖ ^ 2 ≤ B ∧ ∀ p, ∫ x, ‖g i k p x‖ ^ 2 ≤ B) (s : Finset κ) :
    ∃ (φ : ℕ → ℕ) (u : κ → Config q → ℂ), StrictMono φ ∧ ∀ i ∈ s, MemLp (u i) 2 volume ∧
      ∀ R : ℝ, Tendsto (fun k => ∫ x in Metric.ball 0 R, ‖f i (φ k) x - u i x‖ ^ 2)
        atTop (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id, fun _ _ => 0, strictMono_id, by simp⟩
  | insert a s ha ih =>
    obtain ⟨φ, u, hφ, hu⟩ := ih
    obtain ⟨ψ, v, hψ, hv, hv'⟩ := h.config (fun k => hf a (φ k)) fun k => hb a (φ k)
    refine ⟨φ ∘ ψ, Function.update u a v, hφ.comp hψ, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simpa using ⟨hv, hv'⟩
    · have hia : i ≠ a := fun h => ha (h ▸ hi)
      simp only [Function.update_of_ne hia]
      exact ⟨(hu i hi).1, fun R => ((hu i hi).2 R).comp hψ.tendsto_atTop⟩

/-- The integral over the outside of a large ball is small. -/
lemma exists_integral_compl_ball_le {h : Config q → ℝ} (hh : Integrable h) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∫ x in (Metric.ball 0 (k : ℝ))ᶜ, h x ≤ ε := by
  have h1 := tendsto_setIntegral_of_antitone (μ := volume) (f := h)
    (s := fun k : ℕ => (Metric.ball (0 : Config q) (k : ℝ))ᶜ)
    (fun k => measurableSet_ball.compl)
    (fun j k hjk => Set.compl_subset_compl.2 (Metric.ball_subset_ball (by exact_mod_cast hjk)))
    ⟨0, hh.integrableOn⟩
  have h2 : ⋂ k : ℕ, (Metric.ball (0 : Config q) (k : ℝ))ᶜ = ∅ := by
    rw [← Set.compl_iUnion, Metric.iUnion_ball_nat, Set.compl_univ]
  rw [h2, setIntegral_empty] at h1
  exact (h1.eventually_le_const hε).exists_forall_of_atTop

lemma sq_norm_sub_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  nlinarith [norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖b‖)]

lemma integral_sq_norm_sub_le {f g : Config q → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    ∫ x, ‖f x - g x‖ ^ 2 ≤ 2 * (∫ x, ‖f x‖ ^ 2) + 2 * ∫ x, ‖g x‖ ^ 2 := by
  have h1 := (hf.integrable_norm_pow two_ne_zero).const_mul 2
  have h2 := (hg.integrable_norm_pow two_ne_zero).const_mul 2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
  exact integral_mono ((hf.sub hg).integrable_norm_pow two_ne_zero) (h1.add h2)
    fun x => sq_norm_sub_le _ _

/-- Convergence on balls and small tails give convergence. -/
lemma l2Limit_of_tight {f : ℕ → Config q → ℂ} {u : Config q → ℂ} (hf : ∀ k, MemLp (f k) 2 volume)
    (hu : MemLp u 2 volume)
    (hloc : ∀ R : ℝ, Tendsto (fun k => ∫ x in Metric.ball 0 R, ‖f k x - u x‖ ^ 2) atTop (𝓝 0))
    (htail : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ᶠ k in atTop,
      ∫ x in (Metric.ball 0 (N : ℝ))ᶜ, ‖f k x‖ ^ 2 ≤ ε) : L2Limit Set.univ f u := by
  refine L2Limit.of_integral_sq_sub hf hu (tendsto_order.2 ⟨fun a ha => Eventually.of_forall
    fun k => ha.trans_le (integral_nonneg fun x => sq_nonneg _), fun a ha => ?_⟩)
  have hui := hu.integrable_norm_pow two_ne_zero
  obtain ⟨N₁, hN₁⟩ := exists_integral_compl_ball_le hui (show 0 < a / 8 by positivity)
  obtain ⟨N₂, hN₂⟩ := htail (a / 8) (by positivity)
  set N := max N₁ N₂
  filter_upwards [(tendsto_order.1 (hloc N)).2 (a / 4) (by positivity),
    hN₂ N (le_max_right _ _)] with k hk h2
  have hfi := (hf k).integrable_norm_pow two_ne_zero
  have hdi : Integrable fun x => ‖f k x - u x‖ ^ 2 :=
    ((hf k).sub hu).integrable_norm_pow two_ne_zero
  have h3 : ∫ x in (Metric.ball 0 (N : ℝ))ᶜ, ‖f k x - u x‖ ^ 2 ≤ a / 2 := by
    have h4 : ∫ x in (Metric.ball 0 (N : ℝ))ᶜ, ‖f k x - u x‖ ^ 2 ≤
        2 * (∫ x in (Metric.ball 0 (N : ℝ))ᶜ, ‖f k x‖ ^ 2) +
          2 * ∫ x in (Metric.ball 0 (N : ℝ))ᶜ, ‖u x‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        (hfi.integrableOn.const_mul 2) (hui.integrableOn.const_mul 2)]
      exact integral_mono hdi.integrableOn
        ((hfi.integrableOn.const_mul 2).add (hui.integrableOn.const_mul 2))
        fun x => sq_norm_sub_le _ _
    linarith [hN₁ N (le_max_left _ _)]
  rw [← integral_add_compl measurableSet_ball hdi]
  linarith

/-- An exponential weight bounds the tails. -/
lemma l2Limit_of_local {f : ℕ → Config q → ℂ} {u : Config q → ℂ} (hf : ∀ k, MemLp (f k) 2 volume)
    (hu : MemLp u 2 volume)
    (hloc : ∀ R : ℝ, Tendsto (fun k => ∫ x in Metric.ball 0 R, ‖f k x - u x‖ ^ 2) atTop (𝓝 0))
    {b C : ℝ} (hb : 0 < b)
    (htail : ∀ k, MemLp (fun x => Real.exp (b * ‖x‖) • f k x) 2 volume ∧
      ∫ x, ‖Real.exp (b * ‖x‖) • f k x‖ ^ 2 ≤ C) : L2Limit Set.univ f u := by
  refine l2Limit_of_tight hf hu hloc fun ε hε => ?_
  have h1 : Tendsto (fun N : ℕ => C * Real.exp (-(2 * b * N))) atTop (𝓝 (C * 0)) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul C
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  rw [mul_zero] at h1
  obtain ⟨N₀, hN₀⟩ := (h1.eventually_le_const hε).exists_forall_of_atTop
  refine ⟨N₀, fun N hN => Eventually.of_forall fun k => ?_⟩
  have h3 := (htail k).1.integrable_norm_pow two_ne_zero
  calc _ ≤ ∫ x in (Metric.ball 0 (N : ℝ))ᶜ,
        Real.exp (-(2 * b * N)) * ‖Real.exp (b * ‖x‖) • f k x‖ ^ 2 := by
        refine setIntegral_mono_on ((hf k).integrable_norm_pow two_ne_zero).integrableOn
          (h3.const_mul _).integrableOn measurableSet_ball.compl fun x hx => ?_
        have hx' : (N : ℝ) ≤ ‖x‖ := by simpa using hx
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul,
          ← mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp ?_)
        push_cast
        nlinarith
    _ ≤ ∫ x, Real.exp (-(2 * b * N)) * ‖Real.exp (b * ‖x‖) • f k x‖ ^ 2 :=
        setIntegral_le_integral (h3.const_mul _) (ae_of_all _ fun x => by positivity)
    _ ≤ C * Real.exp (-(2 * b * N)) := by
        rw [integral_const_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (htail k).2 (Real.exp_pos _).le
    _ ≤ ε := hN₀ N hN

/-- The symmetry passes to the limit. -/
lemma IsAntisymmetric.of_limit {w : ℕ → Spins q → Config q → ℂ} {u : Spins q → Config q → ℂ}
    (h : ∀ k, IsAntisymmetric (w k)) (hlim : ∀ σ, L2Limit Set.univ (fun k => w k σ) (u σ)) :
    IsAntisymmetric u := by
  intro π σ
  have hπ := measurePreserving_permute (n := q) π
  have h1 : L2Limit Set.univ (fun k y => w k (σ ∘ π) (permute π y))
      fun y => u (σ ∘ π) (permute π y) := by
    refine L2Limit.of_integral_sq_sub (fun k => ((hlim _).memLp k).comp_measurePreserving hπ)
      ((hlim _).memLp_limit.comp_measurePreserving hπ) ?_
    refine (hlim (σ ∘ π)).tendsto_integral_sq_sub.congr fun k => ?_
    have h2 : Integrable fun y => ‖w k (σ ∘ π) y - u (σ ∘ π) y‖ ^ 2 :=
      (((hlim _).memLp k).sub (hlim _).memLp_limit).integrable_norm_pow two_ne_zero
    have h3 := integral_map hπ.aemeasurable
      (f := fun y => ‖w k (σ ∘ π) y - u (σ ∘ π) y‖ ^ 2)
      (by rw [hπ.map_eq]; exact h2.aestronglyMeasurable)
    rwa [hπ.map_eq] at h3
  have h2 := (hlim σ).const_smul ((Equiv.Perm.sign π : ℤ) : ℝ)
  have h3 := h1.ae_eq h2 fun k => (h k π σ).mono fun y hy => by
    simp only [hy, Complex.real_smul]
    push_cast
    rfl
  filter_upwards [h3] with y hy
  rw [hy, Complex.real_smul]
  push_cast
  rfl

/-- A nearly bound ion with norm one. -/
lemma IsNearlyIon.exists_normalized {mol : Molecule} {L β C ε : ℝ} {Z : Set R3}
    {w : Spins q → Config q → ℂ} {g : Spins q → Fin q × Fin 3 → Config q → ℂ}
    {l : Spins q → Config q → ℂ} (h : IsNearlyIon mol L β C ε Z w g l) :
    ∃ (w' : Spins q → Config q → ℂ) (g' : Spins q → Fin q × Fin 3 → Config q → ℂ)
      (l' : Spins q → Config q → ℂ), IsNearlyIon mol L β C ε Z w' g' l' ∧
        ∑ σ, ∫ y, ‖w' σ y‖ ^ 2 = 1 := by
  set M := ∑ σ, ∫ y, ‖w σ y‖ ^ 2 with hM
  have hM0 : 0 < M := h.pos
  set c := (√M)⁻¹
  have hc : c ^ 2 * M = 1 := by
    rw [inv_pow, Real.sq_sqrt hM0.le, inv_mul_cancel₀ hM0.ne']
  have h1 : ∀ v : Config q → ℂ, ∫ y, ‖c • v y‖ ^ 2 = c ^ 2 * ∫ y, ‖v y‖ ^ 2 := fun v => by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact integral_const_mul _ _
  have h2 : ∑ σ, ∫ y, ‖c • w σ y‖ ^ 2 = 1 := by
    simp only [h1, ← Finset.mul_sum]
    exact hc
  have h3 : ∀ {A K : ℝ}, A ≤ K * M → c ^ 2 * A ≤ K * 1 := fun {A K} hA => by
    calc c ^ 2 * A ≤ c ^ 2 * (K * M) := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
      _ = K * (c ^ 2 * M) := by ring
      _ = K * 1 := by rw [hc]
  have h4 : ∀ σ y, mol.shifted L (fun y => c • w σ y) (fun y => c • l σ y) y =
      c • mol.shifted L (w σ) (l σ) y := fun σ y => by
    simp only [Molecule.shifted]
    module
  refine ⟨fun σ y => c • w σ y, fun σ i y => c • g σ i y, fun σ y => c • l σ y,
    ⟨fun σ => (h.memH2 σ).const_smul c, fun π σ => ?_, by rw [h2]; exact one_pos, fun σ => ?_, ?_,
      ?_, fun p hp σ j => ?_⟩, h2⟩
  · filter_upwards [h.antisymmetric π σ] with y hy
    simp only [hy, mul_smul_comm]
  · simp only [smul_comm _ c]
    exact (h.memLp_weight σ).const_smul c
  · rw [h2]
    simp only [smul_comm _ c, h1, ← Finset.mul_sum]
    exact h3 h.weight_le
  · rw [h2]
    simp only [h4, h1, ← Finset.mul_sum]
    exact h3 h.residual_le
  · have h5 := (h.zero p hp σ j).const_mul (c ^ 2)
    rw [mul_zero] at h5
    refine h5.congr fun r => ?_
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_const_mul, mul_div_assoc]

/-- A solution in `H²` that decays exponentially. -/
lemma IsH2Solution.isLocalizedSolution {mol : Molecule} {L b : ℝ} {w : Config q → ℂ}
    {g : Fin q × Fin 3 → Config q → ℂ} (h : IsH2Solution mol L w g) (hb : 0 < b)
    (hw : MemLp (fun x => Real.exp (b * ‖x‖) • w x) 2 volume) : IsLocalizedSolution mol L w := by
  refine ⟨⟨g, h.hasH1Gradient⟩, fun η hη => ?_, b, hb, hw⟩
  have h1 := L2Limit.integrable_smul hη.laplacian.memLp h.hasH1Gradient.memLp
  have h2 := L2Limit.integrable_smul hη.memLp h.memLp_laplacian
  have h3 : ∀ x, (mol.hamiltonian η x - L * η x) • w x = (-(1 / 2) : ℝ) • Δ η x • w x +
      (1 / 2 : ℝ) • η x • (2 * (mol.coulombEnergy x - L)) • w x := fun x => by
    simp only [Molecule.hamiltonian]
    module
  simp only [h3]
  refine (integral_add (h1.smul (-(1 / 2) : ℝ)) (h2.smul (1 / 2 : ℝ))).trans ?_
  simp only [Pi.smul_apply]
  rw [integral_smul, integral_smul, h.weak η hη]
  module

/-- **The operator `H_q - L` is closed.** If functions in `H²` and their images under `H_q - L`
converge in `L²`, then the limit is in `H²`, and its image is the limit of the images. -/
lemma exists_shifted_limit {mol : Molecule} {L : ℝ} {v lv : ℕ → Config q → ℂ}
    {dv : ℕ → Fin q × Fin 3 → Config q → ℂ} {u f : Config q → ℂ}
    (h : ∀ k, HasH2Laplacian (v k) (dv k) (lv k)) (hu : L2Limit Set.univ v u)
    (hf : L2Limit Set.univ (fun k => mol.shifted L (v k) (lv k)) f) :
    ∃ G, HasH2Laplacian u G fun y => (2 : ℝ) • ((mol.coulombEnergy y - L) • u y - f y) := by
  obtain ⟨A, hA, hH2⟩ := exists_H2_bound mol q L
  have hG : ∀ i, ∃ G, L2Limit Set.univ (fun k => dv k i) G := by
    intro i
    refine exists_l2Limit (fun k => (h k).hasH1Gradient.memLp_gradient i)
      (b := fun k => A * (2 * (∫ y, ‖v k y - u y‖ ^ 2) +
        2 * ∫ y, ‖mol.shifted L (v k) (lv k) y - f y‖ ^ 2)) ?_ fun j k => ?_
    · simpa using ((hu.tendsto_integral_sq_sub.const_mul 2).add
        (hf.tendsto_integral_sq_sub.const_mul 2)).const_mul A
    · have h1 := hH2 _ _ _ ((h j).sub (h k))
      have h2 := integral_sq_norm_sub_le ((hu.memLp j).sub hu.memLp_limit)
        ((hu.memLp k).sub hu.memLp_limit)
      have h3 := integral_sq_norm_sub_le ((hf.memLp j).sub hf.memLp_limit)
        ((hf.memLp k).sub hf.memLp_limit)
      simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at h2 h3
      have h4 : ∀ y, mol.shifted L (fun y => v j y - v k y) (fun y => lv j y - lv k y) y =
          mol.shifted L (v j) (lv j) y - mol.shifted L (v k) (lv k) y := fun y => by
        simp only [Molecule.shifted]
        module
      simp only [h4] at h1
      have h5 := Finset.single_le_sum (f := fun i => ∫ y, ‖dv j i y - dv k i y‖ ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ i)
      have h6 : 0 ≤ ∫ y, ‖v j y - v k y‖ ^ 2 := by positivity
      have h7 : 0 ≤ ∫ y, ‖lv j y - lv k y‖ ^ 2 := by positivity
      have h8 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hA
      linarith
  choose G hG using hG
  have hH1 : HasH1Gradient u G := .of_limit (fun k => (h k).hasH1Gradient) hu hG
  obtain ⟨K, hK, hW⟩ := exists_coulomb_bound mol q
  have h1 : L2Limit Set.univ (fun k y => mol.coulombEnergy y • v k y)
      fun y => mol.coulombEnergy y • u y := by
    refine L2Limit.of_integral_sq_sub (fun k => (h k).hasH1Gradient.memLp_coulombEnergy_smul)
      hH1.memLp_coulombEnergy_smul ?_
    have h2 := (tendsto_finsetSum Finset.univ fun i _ =>
      (hG i).tendsto_integral_sq_sub).const_mul K
    simp only [Finset.sum_const_zero, mul_zero] at h2
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) h2
    simpa only [smul_sub] using hW _ _ ((h k).hasH1Gradient.sub hH1)
  have h2 := ((h1.const_smul 2).add (hu.const_smul (-(2 * L)))).add (hf.const_smul (-2))
  refine ⟨G, .of_limit h hu hG ?_⟩
  convert h2 using 3
  · simp only [Molecule.shifted]
    module
  · module

/-- **The limit of nearly exact solutions.** Take finitely many sequences in `H²` with one common
exponential weight. If their residuals tend to zero, a subsequence converges in `L²`, and the limits
are localized solutions. -/
theorem LocalCompactness.exists_solution (hLC : LocalCompactness) (mol : Molecule) {κ : Type*}
    [Fintype κ] {L β B : ℝ} (hβ : 0 < β) {w l : ℕ → κ → Config q → ℂ}
    {g : ℕ → κ → Fin q × Fin 3 → Config q → ℂ}
    (h : ∀ k σ, HasH2Laplacian (w k σ) (g k σ) (l k σ))
    (hB : ∀ k σ, MemLp (fun y => Real.exp (β * ‖y‖) • w k σ y) 2 volume ∧
      ∫ y, ‖Real.exp (β * ‖y‖) • w k σ y‖ ^ 2 ≤ B)
    (hr : ∀ σ, Tendsto (fun k => ∫ y, ‖mol.shifted L (w k σ) (l k σ) y‖ ^ 2) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (u : κ → Config q → ℂ) (G : κ → Fin q × Fin 3 → Config q → ℂ), StrictMono φ ∧
      ∀ σ, L2Limit Set.univ (fun k => w (φ k) σ) (u σ) ∧ IsH2Solution mol L (u σ) (G σ) ∧
        IsLocalizedSolution mol L (u σ) := by
  classical
  obtain ⟨A, hA, hH2⟩ := exists_H2_bound mol q L
  have hw1 : ∀ k σ, ∫ y, ‖w k σ y‖ ^ 2 ≤ B := fun k σ => by
    refine (integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
      ((hB k σ).1.integrable_norm_pow two_ne_zero) (ae_of_all _ fun y => ?_)).trans (hB k σ).2
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  obtain ⟨B', hB'⟩ : ∃ B', ∀ σ k, ∫ y, ‖mol.shifted L (w k σ) (l k σ) y‖ ^ 2 ≤ B' := by
    choose b hb using fun σ => (hr σ).bddAbove_range
    exact ⟨∑ σ, |b σ|, fun σ k => (hb σ ⟨k, rfl⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun σ => |b σ|) (fun σ _ => abs_nonneg _) (Finset.mem_univ σ)))⟩
  -- A subsequence converges in `L²`.
  obtain ⟨φ, u, hφ, hu⟩ := hLC.config_finset (f := fun σ k => w k σ) (g := fun σ k => g k σ)
    (fun σ k => (h k σ).hasH1Gradient) (B := A * (B + B')) (fun σ k => by
      have h1 := (hH2 _ _ _ (h k σ)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hw1 k σ) (hB' σ k)) hA)
      have h2 : 0 ≤ ∫ y, ‖w k σ y‖ ^ 2 := by positivity
      have h3 : 0 ≤ ∫ y, ‖l k σ y‖ ^ 2 := by positivity
      have h4 : 0 ≤ ∑ i, ∫ y, ‖g k σ i y‖ ^ 2 := by positivity
      refine ⟨by linarith, fun i => ?_⟩
      have h5 := Finset.single_le_sum (f := fun i => ∫ y, ‖g k σ i y‖ ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ i)
      linarith) Finset.univ
  have hwm : ∀ k σ, MemLp (w k σ) 2 volume := fun k σ => (h k σ).hasH1Gradient.memLp
  have hlim : ∀ σ, L2Limit Set.univ (fun k => w (φ k) σ) (u σ) := fun σ =>
    l2Limit_of_local (fun k => hwm (φ k) σ) (hu σ (Finset.mem_univ σ)).1
      (hu σ (Finset.mem_univ σ)).2 hβ fun k => hB (φ k) σ
  have hsol : ∀ σ, ∃ G, IsH2Solution mol L (u σ) G := fun σ => by
    have h1 : L2Limit Set.univ (fun k => mol.shifted L (w (φ k) σ) (l (φ k) σ)) fun _ => 0 :=
      L2Limit.of_integral_sq_sub (fun k => (h (φ k) σ).memLp_shifted) MemLp.zero'
        (by simpa [Function.comp_def] using (hr σ).comp hφ.tendsto_atTop)
    simpa only [IsH2Solution, sub_zero, ← mul_smul] using
      exists_shifted_limit (fun k => h (φ k) σ) (hlim σ) h1
  choose G hsol using hsol
  refine ⟨φ, u, G, hφ, fun σ => ⟨hlim σ, hsol σ, (hsol σ).isLocalizedSolution hβ ?_⟩⟩
  obtain ⟨ψ, -, h1⟩ := (hlim σ).exists_subseq
  exact (memLp_of_tendsto (fun k => (hB (φ (ψ k)) σ).1) (h1.mono fun y hy => hy.const_smul _)
    fun k => (hB (φ (ψ k)) σ).2).1

/-- **The limit of nearly bound ions.** -/
theorem exists_localizedEigenvector (hLC : LocalCompactness) (mol : Molecule) {L β C : ℝ}
    (hβ : 0 < β) {Z : Set R3} (h : ∀ ε > 0, ∃ (w : Spins q → Config q → ℂ)
      (g : Spins q → Fin q × Fin 3 → Config q → ℂ) (l : Spins q → Config q → ℂ),
      IsNearlyIon mol L β C ε Z w g l) :
    ∃ w : Spins q → Config q → ℂ, IsLocalizedEigenvector mol L w ∧ ∀ p ∈ Z, VanishesAt p w := by
  have h' : ∀ k : ℕ, ∃ (w : Spins q → Config q → ℂ)
      (g : Spins q → Fin q × Fin 3 → Config q → ℂ) (l : Spins q → Config q → ℂ),
      IsNearlyIon mol L β C (1 / ((k : ℝ) + 1)) Z w g l ∧ ∑ σ, ∫ y, ‖w σ y‖ ^ 2 = 1 := by
    intro k
    obtain ⟨w, g, l, hw⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    exact hw.exists_normalized
  choose w₀ g₀ l₀ hw₀ hn₀ using h'
  obtain ⟨B, hB, hH2⟩ := exists_H2_bound mol q L
  have hr₀ : ∀ k σ, ∫ y, ‖mol.shifted L (w₀ k σ) (l₀ k σ) y‖ ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
    intro k σ
    have h1 := (hw₀ k).residual_le
    rw [hn₀ k, mul_one] at h1
    exact (Finset.single_le_sum (f := fun σ => ∫ y, ‖mol.shifted L (w₀ k σ) (l₀ k σ) y‖ ^ 2)
      (fun σ _ => by positivity) (Finset.mem_univ σ)).trans h1
  have hweight : ∀ k σ, ∫ y, ‖Real.exp (β * ‖y‖) • w₀ k σ y‖ ^ 2 ≤ C := by
    intro k σ
    have h1 := (hw₀ k).weight_le
    rw [hn₀ k, mul_one] at h1
    exact (Finset.single_le_sum (f := fun σ => ∫ y, ‖Real.exp (β * ‖y‖) • w₀ k σ y‖ ^ 2)
      (fun σ _ => by positivity) (Finset.mem_univ σ)).trans h1
  have hr₁ := fun σ => squeeze_zero (fun k => by positivity) (fun k => hr₀ k σ)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, u, G, hφ, hu⟩ := hLC.exists_solution mol hβ (fun k σ => (hw₀ k).memH2 σ)
    (fun k σ => ⟨(hw₀ k).memLp_weight σ, hweight k σ⟩) hr₁
  set w := fun k => w₀ (φ k)
  set g := fun k => g₀ (φ k)
  set l := fun k => l₀ (φ k)
  have hw : ∀ k, IsNearlyIon mol L β C (1 / (((φ k : ℕ) : ℝ) + 1)) Z (w k) (g k) (l k) :=
    fun k => hw₀ (φ k)
  have hwm : ∀ k σ, MemLp (w k σ) 2 volume := fun k σ => ((hw k).memH2 σ).hasH1Gradient.memLp
  have hlim : ∀ σ, L2Limit Set.univ (fun k => w k σ) (u σ) := fun σ => (hu σ).1
  have hsol : ∀ σ, IsH2Solution mol L (u σ) (G σ) := fun σ => (hu σ).2.1
  have hr : ∀ σ, Tendsto (fun k => ∫ y, ‖mol.shifted L (w k σ) (l k σ) y‖ ^ 2) atTop (𝓝 0) :=
    fun σ => (hr₁ σ).comp hφ.tendsto_atTop
  refine ⟨u, ⟨?_, .of_limit (fun k => (hw k).antisymmetric) hlim,
    fun σ => (hu σ).2.2⟩, fun p hp σ j => ?_⟩
  · -- The norm of the limit is one.
    by_contra hc
    push Not at hc
    have h1 := tendsto_finsetSum Finset.univ fun σ _ => (hlim σ).tendsto_integral_sq
    simp only [show ∀ k, ∑ σ, ∫ y, ‖w k σ y‖ ^ 2 = 1 from fun k => hn₀ (φ k)] at h1
    have h2 : ∑ σ, ∫ y, ‖u σ y‖ ^ 2 = 0 := Finset.sum_eq_zero fun σ _ => by
      rw [integral_congr_ae ((hc σ).mono fun y hy => by simp only [hy]; rfl)]
      simp
    rw [h2] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  · -- Zeros pass to the limit.
    refine VanishesWhen.of_approx (hlim σ).memLp_limit fun ε hε => ?_
    have h1 := ((hlim σ).tendsto_integral_sq_sub.add (hr σ)).const_mul B
    rw [add_zero, mul_zero] at h1
    obtain ⟨k, hk⟩ := (h1.eventually_le_const hε).exists
    have h2 := (hsol σ).sub ((hw k).memH2 σ)
    refine ⟨w k σ, _, _, hwm k σ, (hw k).zero p hp σ j, h2, (hH2 _ _ _ h2).trans ?_⟩
    refine le_trans (le_of_eq ?_) hk
    congr 2
    · exact integral_congr_ae (ae_of_all _ fun y => by simp only [norm_sub_rev])
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have h3 : mol.shifted L (fun y => u σ y - w k σ y)
          (fun y => (2 * (mol.coulombEnergy y - L)) • u σ y - l k σ y) y =
          -mol.shifted L (w k σ) (l k σ) y := by
        simp only [Molecule.shifted]
        module
      simp only [h3, norm_neg]

end MolecularGround
