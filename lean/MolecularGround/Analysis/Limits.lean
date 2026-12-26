module

public import MolecularGround.Analysis.Translations
public import MolecularGround.Analysis.WeightedEnergy

/-!
# Limits of solutions

Completeness of `L²` for sequences of functions, sums and limits of functions in `H¹` and `H²`, and
the bound of the norm in `H²` by `w` and `(H_n - E) w` (`exists_H2_bound`). By this bound and the
bound of the mass near one position, zeros survive limits (`VanishesWhen.of_approx`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

section Complete

variable {α F : Type*} [MeasureSpace α] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A sequence with small mutual distances in `L²` has a limit. -/
lemma exists_l2Limit [CompleteSpace F] {u : ℕ → α → F} (hu : ∀ k, MemLp (u k) 2 volume)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ j k, ∫ x, ‖u j x - u k x‖ ^ 2 ≤ b j + b k) :
    ∃ f, L2Limit Set.univ u f := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h1 : CauchySeq fun k => (hu k).toLp (u k) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := (hb.eventually
      (gt_mem_nhds (show 0 < ε ^ 2 / 2 by positivity))).exists_forall_of_atTop
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [toReal_eLpNorm_sq ((hu j).sub (hu k))]
    exact (h j k).trans_lt (by linarith [hN j hj, hN k hk])
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete h1
  have h2 : MemLp f 2 volume := Lp.memLp f
  refine ⟨f, hu, h2, ?_, fun _ x hx => (hx (Set.mem_univ x)).elim,
    ae_of_all _ fun x hx => (hx (Set.mem_univ x)).elim⟩
  rw [← Lp.toLp_coeFn f h2] at hf
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu f h2).1 hf

namespace L2Limit

variable {u v : ℕ → α → F} {f g : α → F}

lemma const_smul (h : L2Limit Set.univ u f) (c : ℝ) :
    L2Limit Set.univ (fun k x => c • u k x) fun x => c • f x :=
  h.smul (a := fun _ => c) aestronglyMeasurable_const (C := |c|) fun _ _ => le_rfl

/-- Limits of functions that are equal almost everywhere. -/
lemma ae_eq (h : L2Limit Set.univ u f) (h' : L2Limit Set.univ v g) (hk : ∀ k, u k =ᵐ[volume] v k) :
    f =ᵐ[volume] g := by
  have h1 := (h.add (h'.const_smul (-1))).tendsto_integral_sq
  have h2 : ∀ k, ∫ x, ‖u k x + (-1 : ℝ) • v k x‖ ^ 2 = 0 := fun k => by
    rw [integral_congr_ae ((hk k).mono fun x hx => by simp only [hx]; rfl)]
    simp
  simp only [h2] at h1
  have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
  have h4 : MemLp (fun x => f x + (-1 : ℝ) • g x) 2 volume :=
    h.memLp_limit.add (h'.memLp_limit.const_smul (-1))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    (h4.integrable_norm_pow two_ne_zero)).1 h3] with x hx
  have h5 : f x + (-1 : ℝ) • g x = 0 := by simpa using hx
  simpa [← sub_eq_add_neg, sub_eq_zero] using h5

omit [InnerProductSpace ℝ F] in
lemma integrable_smul [NormedSpace ℝ F] {a : α → ℝ} (ha : MemLp a 2 volume)
    (hf : MemLp f 2 volume) : Integrable fun x => a x • f x :=
  memLp_one_iff_integrable.1 (ha.smul hf)

/-- Integrals against a function in `L²` converge. -/
lemma tendsto_integral_smul (h : L2Limit Set.univ u f) {a : α → ℝ} (ha : MemLp a 2 volume) :
    Tendsto (fun k => ∫ x, a x • u k x) atTop (𝓝 (∫ x, a x • f x)) := by
  have h1 : ∀ k, MemLp (fun x => ‖u k x - f x‖) 2 volume := fun k =>
    ((h.memLp k).sub h.memLp_limit).norm
  have h2 : L2Limit Set.univ (fun k x => ‖u k x - f x‖) fun _ => 0 := by
    refine of_integral_sq_sub h1 MemLp.zero' ?_
    simpa using h.tendsto_integral_sq_sub
  have h3 : L2Limit Set.univ (fun _ : ℕ => fun x => |a x|) fun x => |a x| :=
    of_integral_sq_sub (fun _ => ha.abs) ha.abs (by simp)
  have h4 := h3.integral_inner h2
  simp only [inner_zero_right, integral_zero] at h4
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h4
  rw [← integral_sub (integrable_smul ha (h.memLp k)) (integrable_smul ha h.memLp_limit)]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (ae_of_all _ fun x => ?_)))
  simp only [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_comm _ _

end L2Limit

end Complete

section Sobolev

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {f f' : EuclideanSpace ℝ ι → F} {g g' : ι → EuclideanSpace ℝ ι → F}
  {l l' : EuclideanSpace ℝ ι → F}

variable [DecidableEq ι]

lemma HasH1Gradient.const_smul (h : HasH1Gradient f g) (c : ℝ) :
    HasH1Gradient (fun x => c • f x) fun i x => c • g i x := by
  refine ⟨h.memLp.const_smul c, fun i => (h.memLp_gradient i).const_smul c, fun η hη i => ?_⟩
  simp only [smul_comm _ c, integral_smul]
  rw [h.weak η hη i, smul_neg]

lemma HasH2Laplacian.const_smul (h : HasH2Laplacian f g l) (c : ℝ) :
    HasH2Laplacian (fun x => c • f x) (fun i x => c • g i x) fun x => c • l x := by
  refine ⟨h.hasH1Gradient.const_smul c, h.memLp_laplacian.const_smul c, fun η hη => ?_⟩
  simp only [smul_comm _ c, integral_smul]
  rw [h.weak η hη]

lemma HasH1Gradient.sub (h : HasH1Gradient f g) (h' : HasH1Gradient f' g') :
    HasH1Gradient (fun x => f x - f' x) fun i x => g i x - g' i x := by
  refine ⟨h.memLp.sub h'.memLp, fun i => (h.memLp_gradient i).sub (h'.memLp_gradient i),
    fun η hη i => ?_⟩
  simp only [smul_sub]
  rw [integral_sub (L2Limit.integrable_smul (hη.partialDeriv i).memLp h.memLp)
    (L2Limit.integrable_smul (hη.partialDeriv i).memLp h'.memLp), h.weak η hη i, h'.weak η hη i,
    integral_sub (L2Limit.integrable_smul hη.memLp (h.memLp_gradient i))
    (L2Limit.integrable_smul hη.memLp (h'.memLp_gradient i))]
  abel

lemma HasH1Gradient.add (h : HasH1Gradient f g) (h' : HasH1Gradient f' g') :
    HasH1Gradient (fun x => f x + f' x) fun i x => g i x + g' i x := by
  simpa only [neg_one_smul, sub_neg_eq_add] using h.sub (h'.const_smul (-1))

lemma HasH2Laplacian.sub (h : HasH2Laplacian f g l) (h' : HasH2Laplacian f' g' l') :
    HasH2Laplacian (fun x => f x - f' x) (fun i x => g i x - g' i x) fun x => l x - l' x := by
  refine ⟨h.hasH1Gradient.sub h'.hasH1Gradient, h.memLp_laplacian.sub h'.memLp_laplacian,
    fun η hη => ?_⟩
  simp only [smul_sub]
  rw [integral_sub (L2Limit.integrable_smul hη.laplacian.memLp h.hasH1Gradient.memLp)
    (L2Limit.integrable_smul hη.laplacian.memLp h'.hasH1Gradient.memLp), h.weak η hη, h'.weak η hη,
    integral_sub (L2Limit.integrable_smul hη.memLp h.memLp_laplacian)
    (L2Limit.integrable_smul hη.memLp h'.memLp_laplacian)]

lemma HasH2Laplacian.add (h : HasH2Laplacian f g l) (h' : HasH2Laplacian f' g' l') :
    HasH2Laplacian (fun x => f x + f' x) (fun i x => g i x + g' i x) fun x => l x + l' x := by
  simpa only [neg_one_smul, sub_neg_eq_add] using h.sub (h'.const_smul (-1))

/-- Limits of functions in `H¹`. -/
lemma HasH1Gradient.of_limit {u : ℕ → EuclideanSpace ℝ ι → F}
    {v : ℕ → ι → EuclideanSpace ℝ ι → F} (h : ∀ k, HasH1Gradient (u k) (v k))
    (hu : L2Limit Set.univ u f) (hv : ∀ i, L2Limit Set.univ (fun k => v k i) (g i)) :
    HasH1Gradient f g := by
  refine ⟨hu.memLp_limit, fun i => (hv i).memLp_limit, fun η hη i => ?_⟩
  refine tendsto_nhds_unique (hu.tendsto_integral_smul (hη.partialDeriv i).memLp) ?_
  simp only [(h _).weak η hη i]
  exact ((hv i).tendsto_integral_smul hη.memLp).neg

end Sobolev

section Bounds

variable {n : ℕ}

/-- The Coulomb energy times a function is bounded by the gradient. -/
lemma exists_coulomb_bound (mol : Molecule) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH1Gradient w g →
      ∫ x, ‖mol.coulombEnergy x • w x‖ ^ 2 ≤ C * ∑ i, ∫ x, ‖g i x‖ ^ 2 := by
  let κ := (Fin n × Fin mol.numNuclei) ⊕ (Fin n × Fin n)
  let c : κ → ℝ := Sum.elim (fun p => mol.charge p.2 ^ 2 * 4) fun _ => 4
  refine ⟨Fintype.card κ * ∑ k, c k, mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => by
    cases k <;> simp [c]; positivity), fun w g h => ?_⟩
  let T : κ → Config n → ℂ := Sum.elim
    (fun p x => (-mol.charge p.2) • ‖pos x p.1 - mol.position p.2‖⁻¹ • w x)
    fun p x => (if p.1 < p.2 then ‖pos x p.1 - pos x p.2‖⁻¹ else 0) • w x
  have hS : 0 ≤ ∑ i, ∫ x, ‖g i x‖ ^ 2 := by positivity
  have h1 : ∀ k, MemLp (T k) 2 volume ∧ ∫ x, ‖T k x‖ ^ 2 ≤ c k * ∑ i, ∫ x, ‖g i x‖ ^ 2 := by
    rintro (⟨j, a⟩ | ⟨j, k⟩)
    · obtain ⟨h2, h3⟩ := h.hardy_nucleus j (mol.position a)
      refine ⟨h2.const_smul (-mol.charge a), ?_⟩
      simp only [T, Sum.elim_inl, c, norm_smul (-mol.charge a), mul_pow, norm_neg,
        Real.norm_eq_abs, sq_abs]
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    · by_cases hjk : j < k
      · obtain ⟨h2, h3⟩ := h.hardy (isRelative_sub hjk.ne) 0
        simp only [sub_zero, sub_apply, posL_apply] at h2 h3
        refine ⟨by simpa [T, hjk] using h2, ?_⟩
        simp only [T, Sum.elim_inr, c, hjk, ite_true]
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun j => ∑ a, ∫ x, ‖g (j, a) x‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ j)
      · refine ⟨by simp [T, hjk], ?_⟩
        simp only [T, Sum.elim_inr, c, hjk, ite_false, zero_smul, norm_zero]
        simpa using hS
  have h2 : ∀ x, mol.coulombEnergy x • w x = ∑ k, T k x := by
    intro x
    simp only [T, κ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
      Molecule.coulombEnergy, Molecule.potential, dist_eq_norm, add_smul, neg_smul,
      Finset.sum_smul, smul_smul, div_eq_mul_inv, one_mul,
      neg_mul, Finset.sum_neg_distrib]
  simp only [h2]
  refine (integral_sq_norm_sum_le fun k => (h1 k).1).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (h1 k).2) (Nat.cast_nonneg _)

private lemma laplacian_algebra (W E : ℝ) (w l s : ℂ)
    (hs : s = -(1 / 2 : ℝ) • l + (W - E) • w) :
    ‖l‖ ^ 2 ≤ 12 * ‖W • w‖ ^ 2 + 12 * E ^ 2 * ‖w‖ ^ 2 + 12 * ‖s‖ ^ 2 := by
  have h1 : l = (2 : ℝ) • W • w - (2 : ℝ) • E • w - (2 : ℝ) • s := by
    rw [hs]
    module
  have h2 : ‖l‖ ≤ 2 * ‖W • w‖ + 2 * (|E| * ‖w‖) + 2 * ‖s‖ := by
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
    · rw [norm_smul (2 : ℝ), norm_smul (2 : ℝ), norm_smul E, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_two]
    · rw [norm_smul (2 : ℝ), Real.norm_eq_abs, abs_two]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : (|E| * ‖w‖) ^ 2 = E ^ 2 * ‖w‖ ^ 2 := by rw [mul_pow, sq_abs]
  generalize ‖W • w‖ = a at *
  generalize |E| * ‖w‖ = b at *
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - ‖s‖), sq_nonneg (b - ‖s‖)]

/-- **The norm in `H²`.** It is bounded by the norms of `w` and `(H_n - E) w`. -/
lemma exists_H2_bound (mol : Molecule) (n : ℕ) (E : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH2Laplacian w g l →
      (∫ x, ‖w x‖ ^ 2) + (∑ i, ∫ x, ‖g i x‖ ^ 2) + ∫ x, ‖l x‖ ^ 2 ≤
        C * ((∫ x, ‖w x‖ ^ 2) + ∫ x, ‖mol.shifted E w l x‖ ^ 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_weighted_energy mol n E 0
  obtain ⟨C₂, hC₂, h2⟩ := exists_coulomb_bound mol n
  refine ⟨1 + C₁ + 12 * C₂ * C₁ + 12 * E ^ 2 + 12, by positivity, fun w l g h => ?_⟩
  have h0 : ∀ i x, partialDeriv i (fun _ : Config n => (0 : ℝ)) x = 0 := fun i x => by
    simp [partialDeriv]
  have h3 := (h1 w l g h (fun _ => 0) contDiff_const (fun x _ => by simp [h0])
    (by simpa using h.hasH1Gradient.memLp) (by simpa using h.memLp_shifted)).2
  simp only [weightedGradient, Real.exp_zero, one_smul, h0, zero_smul, add_zero] at h3
  have h4 := h2 w g h.hasH1Gradient
  have h5 := (h.hasH1Gradient.memLp_coulombEnergy_smul (mol := mol)).integrable_norm_pow
    two_ne_zero
  have h6 := h.hasH1Gradient.memLp.integrable_norm_pow two_ne_zero
  have h7 := (h.memLp_shifted (mol := mol) (E := E)).integrable_norm_pow two_ne_zero
  have h8 : ∫ x, ‖l x‖ ^ 2 ≤ 12 * (∫ x, ‖mol.coulombEnergy x • w x‖ ^ 2) +
      12 * E ^ 2 * (∫ x, ‖w x‖ ^ 2) + 12 * ∫ x, ‖mol.shifted E w l x‖ ^ 2 := by
    have h9 : Integrable fun x =>
        12 * ‖mol.coulombEnergy x • w x‖ ^ 2 + 12 * E ^ 2 * ‖w x‖ ^ 2 :=
      (h5.const_mul _).add (h6.const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h5.const_mul _) (h6.const_mul _), ← integral_add h9 (h7.const_mul _)]
    exact integral_mono (h.memLp_laplacian.integrable_norm_pow two_ne_zero)
      (h9.add (h7.const_mul _)) fun x => laplacian_algebra _ _ _ _ _ rfl
  have h9 : 0 ≤ ∫ x, ‖w x‖ ^ 2 := by positivity
  have h10 : 0 ≤ ∫ x, ‖mol.shifted E w l x‖ ^ 2 := by positivity
  generalize (∫ x, ‖w x‖ ^ 2) = a at *
  generalize (∫ x, ‖mol.shifted E w l x‖ ^ 2) = b at *
  generalize (∫ x, ‖mol.coulombEnergy x • w x‖ ^ 2) = c at *
  generalize (∑ i, ∫ x, ‖g i x‖ ^ 2) = d at *
  nlinarith [mul_le_mul_of_nonneg_left h3 hC₂, mul_nonneg (sq_nonneg E) h10]

/-- **Zeros survive limits in `H²`.** -/
lemma VanishesWhen.of_approx {j : Fin n} {p : R3} {w : Config n → ℂ} (hw : MemLp w 2 volume)
    (h : ∀ ε > 0, ∃ (v : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ) (l : Config n → ℂ),
      MemLp v 2 volume ∧ VanishesWhen j p v ∧ HasH2Laplacian (fun x => w x - v x) g l ∧
      (∫ x, ‖w x - v x‖ ^ 2) + (∑ i, ∫ x, ‖g i x‖ ^ 2) + ∫ x, ‖l x‖ ^ 2 ≤ ε) :
    VanishesWhen j p w := by
  obtain ⟨C, hC, hb⟩ := HasH2Laplacian.exists_integral_ball_le (Fin n × Fin 3) ℂ
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact ha.trans_le (div_nonneg (integral_nonneg fun x => sq_nonneg _) (by positivity))
  · obtain ⟨v, g, l, hv, hv0, hd, hε⟩ := h (a / (4 * (C + 1))) (by positivity)
    have h1 := (tendsto_order.1 hv0).2 (a / 4) (by positivity)
    filter_upwards [h1, self_mem_nhdsWithin] with r h2 (hr : 0 < r)
    have h3 := hb _ g l hd (posL j) (fun a => (j, a)) (isRelative_posL j)
      (fun a b h => (Prod.ext_iff.1 h).2) p r hr
    have hs : {x : Config n | ‖posL j x - p‖ < r} = {x | dist (pos x j) p < r} := by
      simp only [posL_apply, dist_eq_norm]
    rw [hs] at h3
    have h4 := (hv.integrable_norm_pow two_ne_zero).integrableOn
      (s := {x : Config n | dist (pos x j) p < r})
    have h5 := (hd.hasH1Gradient.memLp.integrable_norm_pow two_ne_zero).integrableOn
      (s := {x : Config n | dist (pos x j) p < r})
    have h6 : ∫ x in {x : Config n | dist (pos x j) p < r}, ‖w x‖ ^ 2 ≤
        2 * (∫ x in {x : Config n | dist (pos x j) p < r}, ‖v x‖ ^ 2) +
          2 * ∫ x in {x : Config n | dist (pos x j) p < r}, ‖w x - v x‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (h4.const_mul 2) (h5.const_mul 2)]
      refine integral_mono (hw.integrable_norm_pow two_ne_zero).integrableOn
        ((h4.const_mul 2).add (h5.const_mul 2)) fun x => ?_
      have h7 := norm_add_le (v x) (w x - v x)
      rw [add_sub_cancel] at h7
      change ‖w x‖ ^ 2 ≤ 2 * ‖v x‖ ^ 2 + 2 * ‖w x - v x‖ ^ 2
      nlinarith [norm_nonneg (w x), sq_nonneg (‖v x‖ - ‖w x - v x‖)]
    rw [div_lt_iff₀ (by positivity)] at h2 ⊢
    have h7 : C * r ^ 3 * ((∫ x, ‖w x - v x‖ ^ 2) + (∑ i, ∫ x, ‖g i x‖ ^ 2) + ∫ x, ‖l x‖ ^ 2) ≤
        a / 4 * r ^ 3 := by
      have h8 : C * (a / (4 * (C + 1))) ≤ a / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      calc _ ≤ C * r ^ 3 * (a / (4 * (C + 1))) := mul_le_mul_of_nonneg_left hε (by positivity)
        _ = C * (a / (4 * (C + 1))) * r ^ 3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h8 (by positivity)
    linarith [mul_pos ha (pow_pos hr 3)]

end Bounds

end MolecularGround
