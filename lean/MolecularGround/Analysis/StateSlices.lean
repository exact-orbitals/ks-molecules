module

public import MolecularGround.Analysis.Interaction
public import MolecularGround.Analysis.NearlyIon
public import MolecularGround.Analysis.StateSpace

/-!
# Slices of a state

Fix the positions and the spins of the electrons that leave. For almost all positions the wave
function is then a state of the electrons that stay (`State.exists_slice`), because a smooth
approximation of a function in `H¹` converges on almost all slices along a subsequence
(`HasH1Gradient.slice`). So the energy of the electrons that stay is at least their ground-state
energy, also with a weight in the positions of the others (`State.staying_nonneg`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} (e : Division n m q)

namespace Division

/-- A property that holds almost everywhere holds on almost all slices. -/
lemma ae_join_staying {P : Config n → Prop} (h : ∀ᵐ x, P x) : ∀ᵐ X, ∀ᵐ y, P (e.join X y) :=
  Measure.ae_ae_of_ae_prod (e.measurePreserving_join.quasiMeasurePreserving.ae h)

/-- A property that holds almost everywhere on every slice holds almost everywhere. -/
lemma ae_of_join {P : Config n → Prop} (hP : MeasurableSet {x | P x})
    (h : ∀ y, ∀ᵐ X, P (e.join X y)) : ∀ᵐ x, P x := by
  have h1 := e.measurePreserving_join
  rw [← h1.map_eq, ae_map_iff h1.measurable.aemeasurable hP]
  exact (Measure.ae_prod_iff_ae_ae (h1.measurable hP)).2
    ((Measure.ae_ae_comm (h1.measurable hP)).2 (ae_of_all _ h))

/-- The integral as an iterated integral, first over the electrons that stay. -/
lemma integral_join {f : Config n → ℝ} (hf : Integrable f) :
    (∀ᵐ X, Integrable fun y => f (e.join X y)) ∧ (Integrable fun X => ∫ y, f (e.join X y)) ∧
      ∫ X, ∫ y, f (e.join X y) = ∫ x, f x := by
  obtain ⟨h1, h2⟩ := e.integrable_join hf
  refine ⟨h1.prod_right_ae, h1.integral_prod_left, ?_⟩
  rw [← h2, integral_integral_swap h1]

lemma memLp_join {F : Type*} [NormedAddCommGroup F] {f : Config n → F} (hf : MemLp f 2 volume) :
    ∀ᵐ X, MemLp (fun y => f (e.join X y)) 2 volume := by
  filter_upwards [(e.integral_join (hf.integrable_norm_pow two_ne_zero)).1,
    (e.aestronglyMeasurable_join hf.aestronglyMeasurable).prodMk_left] with X h1 h2
  exact (memLp_two_iff_integrable_sq_norm h2).2 h1

/-- Limits in `L²` are limits on almost all slices, along one subsequence for finitely many
sequences. -/
lemma exists_l2Limit_join {κ : Type*} [Fintype κ] {u : κ → ℕ → Config n → ℂ}
    {f : κ → Config n → ℂ} (h : ∀ i, L2Limit Set.univ (u i) (f i)) :
    ∃ φ : ℕ → ℕ, ∀ᵐ X, ∀ i, L2Limit Set.univ (fun k y => u i (φ k) (e.join X y))
      fun y => f i (e.join X y) := by
  have h1 := fun i k => e.integral_join (f := fun x => ‖u i k x - f i x‖ ^ 2)
    (((h i).memLp k).sub (h i).memLp_limit |>.integrable_norm_pow two_ne_zero)
  let F : ℕ → Config m → ℝ := fun k X => ∑ i, ∫ y, ‖u i k (e.join X y) - f i (e.join X y)‖ ^ 2
  have hF : ∀ k, Integrable (F k) := fun k => integrable_finsetSum _ fun i _ => (h1 i k).2.1
  have hF0 : ∀ k X, 0 ≤ F k X := fun k X => by positivity
  have h2 : Tendsto (fun k => ∫ X, F k X) atTop (𝓝 0) := by
    have h3 := tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_integral_sq_sub
    rw [Finset.sum_const_zero] at h3
    refine h3.congr fun k => ?_
    rw [integral_finsetSum _ fun i _ => (h1 i k).2.1]
    exact Finset.sum_congr rfl fun i _ => (h1 i k).2.2.symm
  have h3 : TendstoInMeasure volume F atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    have h4 : ∀ k, eLpNorm (F k - 0) 1 volume = ENNReal.ofReal (∫ X, F k X) := fun k => by
      rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hF k).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hF k)]
      simp only [Real.norm_of_nonneg (hF0 k _)]
    simp only [h4]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h2
  obtain ⟨φ, -, hφ⟩ := h3.exists_seq_tendsto_ae
  refine ⟨φ, ?_⟩
  have h5 : ∀ᵐ X, ∀ i, (∀ k, MemLp (fun y => u i k (e.join X y)) 2 volume) ∧
      MemLp (fun y => f i (e.join X y)) 2 volume := ae_all_iff.2 fun i =>
    (ae_all_iff.2 fun k => e.memLp_join ((h i).memLp k)).and (e.memLp_join (h i).memLp_limit)
  filter_upwards [hφ, h5] with X hX hX' i
  refine L2Limit.of_integral_sq_sub (fun k => (hX' i).1 _) (hX' i).2 ?_
  refine squeeze_zero (fun k => integral_nonneg fun y => sq_nonneg _) (fun k => ?_) hX
  exact Finset.single_le_sum (f := fun i => ∫ y, ‖u i (φ k) (e.join X y) - f i (e.join X y)‖ ^ 2)
    (fun i _ => integral_nonneg fun y => sq_nonneg _) (Finset.mem_univ i)

/-- The electrons that stay moved by `z`. -/
def shiftStaying : Config q →L[ℝ] Config n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => e.join 0 z
      map_add' := fun z z' => by simpa using e.join_add 0 0 z z'
      map_smul' := fun r z => by simpa using e.join_smul r 0 z }

lemma shiftStaying_single (p : Fin q × Fin 3) :
    e.shiftStaying (EuclideanSpace.single p 1) = EuclideanSpace.single (e (.inr p.1), p.2) 1 := by
  conv_rhs => rw [← e.join_leaving_staying (EuclideanSpace.single _ _), e.leaving_single_inr,
    e.staying_single_inr]
  rfl

/-- The derivative of a slice. -/
lemma partialDeriv_join {v : Config n → ℂ} (hv : ContDiff ℝ ∞ v) (X : Config m) :
    ContDiff ℝ ∞ (fun y => v (e.join X y)) ∧ ∀ (p : Fin q × Fin 3) (y : Config q),
      partialDeriv p (fun y => v (e.join X y)) y =
        partialDeriv (e (.inr p.1), p.2) v (e.join X y) := by
  have h1 : (fun y => e.join X y) = fun y => e.join X 0 + e.shiftStaying y := funext fun y => by
    have h := e.join_add X 0 0 y
    rwa [add_zero, zero_add] at h
  have h2 : ContDiff ℝ ∞ fun y => e.join X y := by
    rw [h1]
    exact contDiff_const.add e.shiftStaying.contDiff
  refine ⟨hv.comp h2, fun p y => ?_⟩
  have h3 : HasFDerivAt (fun y => e.join X y) e.shiftStaying y := by
    rw [h1]
    exact e.shiftStaying.hasFDerivAt.const_add _
  have h4 := ((hv.differentiable (by simp)) (e.join X y)).hasFDerivAt.comp y h3
  rw [partialDeriv, partialDeriv, ← e.shiftStaying_single]
  exact congrArg (· (EuclideanSpace.single p 1)) h4.fderiv

end Division

/-- **Slices of functions in `H¹`.** -/
theorem HasH1Gradient.slice {u : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}
    (h : HasH1Gradient u g) : ∀ᵐ X, HasH1Gradient (fun y => u (e.join X y))
      fun p y => g (e (.inr p.1), p.2) (e.join X y) := by
  obtain ⟨v, hv, h1, h2, -⟩ := h.exists_smoothing
  obtain ⟨φ, hφ⟩ := e.exists_l2Limit_join (κ := Option (Fin q × Fin 3))
    (u := fun o k => o.elim (v k) fun p => partialDeriv (e (.inr p.1), p.2) (v k))
    (f := fun o => o.elim u fun p => g (e (.inr p.1), p.2)) fun o => by
      cases o
      exacts [h1.mono_univ, (h2 _).mono_univ]
  filter_upwards [hφ] with X hX
  refine HasH1Gradient.of_limit (fun k => ⟨(hX none).memLp k, fun p => (hX (some p)).memLp k, ?_⟩)
    (hX none) fun p => hX (some p)
  obtain ⟨h3, h4⟩ := e.partialDeriv_join (hv (φ k)) X
  have h5 := hasWeakGradient_of_contDiff h3
  intro η hη p
  refine (h5 η hη p).trans ?_
  simp only [h4]
  rfl

namespace State

variable {mol : Molecule} (s : State mol n)

/-- **Slices of a state.** -/
theorem exists_slice : ∀ᵐ X, ∀ τ : Spins m, ∃ t : State mol q,
    (∀ σ y, t.ψ σ y = s.ψ (e.joinSpin (τ, σ)) (e.join X y)) ∧
      ∀ σ p y, t.grad σ p y = s.grad (e.joinSpin (τ, σ)) (e (.inr p.1), p.2) (e.join X y) := by
  have h1 : ∀ᵐ X, ∀ σ, HasH1Gradient (fun y => s.ψ σ (e.join X y))
      fun p y => s.grad σ (e (.inr p.1), p.2) (e.join X y) :=
    ae_all_iff.2 fun σ => (s.hasH1Gradient σ).slice e
  have h2 : ∀ᵐ X, ∀ (π : Equiv.Perm (Fin q)) (σ : Spins n), ∀ᵐ y,
      s.ψ (σ ∘ e.permStaying π) (permute (e.permStaying π) (e.join X y)) =
        ((Equiv.Perm.sign (e.permStaying π) : ℤ) : ℂ) * s.ψ σ (e.join X y) :=
    ae_all_iff.2 fun π => ae_all_iff.2 fun σ => e.ae_join_staying (s.antisymmetric _ σ)
  filter_upwards [h1, h2] with X hX hX' τ
  refine ⟨State.of (fun σ y => s.ψ (e.joinSpin (τ, σ)) (e.join X y))
    (fun σ p y => s.grad (e.joinSpin (τ, σ)) (e (.inr p.1), p.2) (e.join X y))
    (fun σ => hX _) fun π σ => ?_, fun _ _ => rfl, fun _ _ _ => rfl⟩
  filter_upwards [hX' π (e.joinSpin (τ, σ))] with y hy
  rwa [e.joinSpin_comp, e.permute_join, e.sign_permStaying] at hy

/-- The energy density of the electrons that stay, above the level `E`. -/
def stayingDensity (E : ℝ) (σ : Spins n) (x : Config n) : ℝ :=
  1 / 2 * ∑ p : Fin q × Fin 3, ‖s.grad σ (e (.inr p.1), p.2) x‖ ^ 2 +
    (mol.coulombEnergy (e.staying x) - E) * ‖s.ψ σ x‖ ^ 2

lemma integrable_stayingDensity (E : ℝ) (σ : Spins n) : Integrable (s.stayingDensity e E σ) := by
  have h := s.hasH1Gradient σ
  have h1 := (integrable_finsetSum Finset.univ fun (p : Fin q × Fin 3) _ =>
    h.integrable_gradient_sq (e (.inr p.1), p.2)).const_mul (1 / 2)
  have h2 := integrable_inner_of_memLp (h.memLp_coulombEnergy_select (mol := mol)
    (e := fun i => e (.inr i)) (e.injective.comp Sum.inr_injective)) h.memLp
  refine (h1.add (h2.sub (h.integrable_sq.const_mul E))).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
    stayingDensity, Division.staying]
  ring

/-- **The energy of the electrons that stay.** -/
theorem staying_nonneg {E : ℝ} (hE : (E : EReal) ≤ groundEnergy mol q) {b : Config m → ℝ}
    (hb : Continuous b) (hb0 : ∀ X, 0 ≤ b X) {C : ℝ} (hC : ∀ X, b X ≤ C) :
    0 ≤ ∑ σ, ∫ x, b (e.leaving x) * s.stayingDensity e E σ x := by
  have h1 : ∀ σ, Integrable fun x => b (e.leaving x) * s.stayingDensity e E σ x := fun σ =>
    (s.integrable_stayingDensity e E σ).bdd_mul
      (hb.comp e.continuous_leaving).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hb0 _)]
        exact hC _)
  have h2 := fun σ => e.integral_join (h1 σ)
  simp only [← (h2 _).2.2]
  rw [← integral_finsetSum _ fun σ _ => (h2 σ).2.1]
  refine integral_nonneg_of_ae ?_
  filter_upwards [s.exists_slice e] with X hX
  change 0 ≤ ∑ σ, ∫ y, b (e.leaving (e.join X y)) * s.stayingDensity e E σ (e.join X y)
  simp only [e.leaving_join, integral_const_mul, ← Finset.mul_sum]
  refine mul_nonneg (hb0 X) ?_
  rw [← e.joinSpin.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun τ _ => ?_
  obtain ⟨t, ht, ht'⟩ := hX τ
  refine (t.excess_nonneg hE).trans_eq ?_
  rw [t.excess_eq_pairing, pairing]
  refine Finset.sum_congr rfl fun σ _ => integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [stayingDensity, ht, ht', e.staying_join, real_inner_self_eq_norm_sq]

end State

end MolecularGround
