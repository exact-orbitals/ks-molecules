module

public import MolecularGround.Analysis.Compactness
public import MolecularGround.Analysis.DecayScale
public import MolecularGround.Analysis.Series
public import MolecularGround.Proofs.IonAtInfinity

/-!
# The graph of `H_q - L` is closed

The pairs `(z, (H_q - L) z)` of functions that decay exponentially form a closed space, also with
zeros prescribed for `z` (`isClosedFamily_zeroGraph`). So the coefficients of a series of such pairs
are such pairs (`HasSeries.mem_zeroGraph`). If `z` and `(H_q - L) z` decay exponentially, then so
does the Laplacian of `z` (`isWeightedH2_of_mem_shiftedGraph`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

/-! ## Pairs of vectors -/

section Pairs

variable {H H' : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H']

/-- The norms of pairs. -/
def WeightScale.prod (S : WeightScale H) (S' : WeightScale H') : WeightScale (H × H') where
  norm w p := S.norm w p.1 + S'.norm w p.2
  add_le w p p' := (add_le_add (S.add_le _ _ _) (S'.add_le _ _ _)).trans_eq
    (add_add_add_comm _ _ _ _)
  smul_le w c p := (add_le_add (S.smul_le _ _ _) (S'.smul_le _ _ _)).trans_eq (mul_add _ _ _).symm
  mono p _ _ h := add_le_add (S.mono _ h) (S'.mono _ h)
  finite p := by
    obtain ⟨w, hw, h⟩ := S.finite p.1
    obtain ⟨w', hw', h'⟩ := S'.finite p.2
    exact ⟨min w w', lt_min hw hw', ENNReal.add_lt_top.2
      ⟨(S.mono _ (min_le_left _ _)).trans_lt h, (S'.mono _ (min_le_right _ _)).trans_lt h'⟩⟩
  definite w hw p h := by
    obtain ⟨h1, h2⟩ := add_eq_zero.1 h
    exact Prod.ext (S.definite w hw _ h1) (S'.definite w hw _ h2)

variable {S : WeightScale H} {S' : WeightScale H'} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {𝒞 : Set (EuclideanSpace ℝ ι)}

lemma isScaleMap_inl : IsScaleMap S (S.prod S') (LinearMap.inl ℂ H H') := fun w hw =>
  ⟨w, hw, 1, fun z => by simp [WeightScale.prod, S'.norm_zero]⟩

lemma isScaleMap_inr : IsScaleMap S' (S.prod S') (LinearMap.inr ℂ H H') := fun w hw =>
  ⟨w, hw, 1, fun z => by simp [WeightScale.prod, S.norm_zero]⟩

/-- The series of pairs. -/
lemma HasSeries.prodMk {Z : ℝ → OpenTest 𝒞 → H} {Z' : ℝ → OpenTest 𝒞 → H'}
    {Φ : ℤ → ℝ → OpenTest 𝒞 → H} {Φ' : ℤ → ℝ → OpenTest 𝒞 → H'} (h : HasSeries S Z Φ)
    (h' : HasSeries S' Z' Φ') :
    HasSeries (S.prod S') (fun l a => (Z l a, Z' l a)) fun t l a => (Φ t l a, Φ' t l a) := by
  have h1 := (h.map (isScaleMap_inl (S' := S'))).add (h'.map (isScaleMap_inr (S := S)))
  simpa using h1

end Pairs

variable {n q : ℕ}

/-! ## Zeros -/

section Zeros

variable {j : Fin n} {p : R3} {w v : Config n → ℂ}

lemma VanishesWhen.congr_ae (h : VanishesWhen j p w) (hvw : v =ᵐ[volume] w) :
    VanishesWhen j p v := by
  refine h.congr fun r => ?_
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (hvw.mono fun x hx => by simp only [hx]))

lemma VanishesWhen.add (h : VanishesWhen j p w) (h' : VanishesWhen j p v)
    (hw : MemLp w 2 volume) (hv : MemLp v 2 volume) : VanishesWhen j p (w + v) := by
  have h1 := (h.const_mul 2).add (h'.const_mul 2)
  rw [mul_zero, add_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have h2 := (hw.integrable_norm_pow two_ne_zero).integrableOn
      (s := {x | dist (pos x j) p < r}) |>.const_mul 2
    have h3 := (hv.integrable_norm_pow two_ne_zero).integrableOn
      (s := {x | dist (pos x j) p < r}) |>.const_mul 2
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← integral_const_mul, ← integral_const_mul,
      ← integral_add h2 h3]
    refine div_le_div_of_nonneg_right (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (h2.add h3) (ae_of_all _ fun x => ?_)) (by positivity)
    have h4 := norm_add_le (w x) (v x)
    simp only [Pi.add_apply]
    nlinarith [norm_nonneg (w x + v x), sq_nonneg (‖w x‖ - ‖v x‖)]

end Zeros

/-- Functions in `H²` that agree almost everywhere have the same Laplacian. -/
lemma HasH2Laplacian.congr_ae {f f' l : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}
    (h : HasH2Laplacian f g l) (hf : f' =ᵐ[volume] f) : HasH2Laplacian f' g l :=
  ⟨h.hasH1Gradient.congr_ae hf, h.memLp_laplacian, fun η hη => by
    rw [← h.weak η hη]
    exact integral_congr_ae (hf.mono fun x hx => by simp only [hx])⟩

variable {mol : Molecule} {L : ℝ}

/-- A pair in the graph, for the given representatives. -/
lemma mem_shiftedGraph_iff {p : Decaying q × Decaying q} : p ∈ shiftedGraph mol q L ↔
    ∃ dv lv, HasH2Laplacian p.1.toFun dv lv ∧ mol.shifted L p.1.toFun lv =ᵐ[volume] p.2.toFun := by
  constructor
  · rintro ⟨v, dv, lv, h, h1, h2⟩
    refine ⟨dv, lv, h.congr_ae h1.symm, ?_⟩
    filter_upwards [h1, h2] with y h3 h4
    rw [← h4, Molecule.shifted, Molecule.shifted, h3]
  · rintro ⟨dv, lv, h, h1⟩
    exact ⟨_, dv, lv, h, .rfl, h1⟩

/-- The pairs `(z, (H_q - L) z)` where `z` vanishes when the electron `a.1` is at `a.2`, for all `a`
in `P`. -/
def zeroGraph (mol : Molecule) (q : ℕ) (L : ℝ) (P : Set (Fin q × R3)) :
    Submodule ℂ (Decaying q × Decaying q) where
  carrier := {p | p ∈ shiftedGraph mol q L ∧ ∀ a ∈ P, VanishesWhen a.1 a.2 p.1.toFun}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, fun a _ => ?_⟩
    have h1 : VanishesWhen a.1 a.2 (0 : Config q → ℂ) := by simp [VanishesWhen]
    exact h1.congr_ae Decaying.zero_ae
  add_mem' := by
    rintro p p' ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact ⟨Submodule.add_mem _ h1 h1', fun a ha =>
      ((h2 a ha).add (h2' a ha) p.1.memLp p'.1.memLp).congr_ae (Decaying.add_ae _ _)⟩
  smul_mem' := by
    rintro c p ⟨h1, h2⟩
    exact ⟨Submodule.smul_mem _ c h1, fun a ha =>
      ((h2 a ha).of_norm_le p.1.memLp (v := c • p.1.toFun) (M := ‖c‖) fun x =>
        (norm_smul c _).le).congr_ae (Decaying.smul_ae _ _)⟩

/-- **The graph is closed.** -/
lemma isClosedFamily_zeroGraph (mol : Molecule) (q : ℕ) (L : ℝ) (P : Set (Fin q × R3)) :
    ((decayScale q).prod (decayScale q)).IsClosedFamily fun _ => zeroGraph mol q L P := by
  refine ⟨antitone_const, fun w hw p x hp h => ⟨w, hw, ?_⟩⟩
  choose hG hP using hp
  choose dv lv hv h2 using fun n => mem_shiftedGraph_iff.1 (hG n)
  have key : ∀ f : ℕ → Decaying q, (∀ n, expNorm w (f n).toFun ≤
      ((decayScale q).prod (decayScale q)).norm w (p n - x)) →
        Tendsto (fun n => eLpNorm (f n).toFun 2 volume) atTop (𝓝 0) := fun f hf =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => by
      refine le_trans ?_ (hf n)
      rw [← expNorm_zero]
      exact expNorm_mono hw.le (f n).memLp.aestronglyMeasurable
  have h4 : L2Limit Set.univ (fun n => (p n).1.toFun) x.1.toFun :=
    ⟨fun n => (p n).1.memLp, x.1.memLp, (key (fun n => (p n).1 - x.1) fun n => le_self_add).congr
      fun n => eLpNorm_congr_ae (Decaying.sub_ae _ _), by simp, by simp⟩
  have h5 : L2Limit Set.univ (fun n => mol.shifted L (p n).1.toFun (lv n)) x.2.toFun :=
    ⟨fun n => (hv n).memLp_shifted, x.2.memLp,
      (key (fun n => (p n).2 - x.2) fun n => le_add_self).congr fun n => eLpNorm_congr_ae
        ((Decaying.sub_ae _ _).trans ((h2 n).symm.sub .rfl)), by simp, by simp⟩
  obtain ⟨G, hG'⟩ := exists_shifted_limit hv h4 h5
  refine ⟨mem_shiftedGraph_iff.2 ⟨G, _, hG', ae_of_all _ fun y => ?_⟩, fun a ha => ?_⟩
  · simp only [Molecule.shifted]
    module
  · obtain ⟨C, hC, hb⟩ := exists_H2_bound mol q L
    refine VanishesWhen.of_approx x.1.memLp fun ε hε => ?_
    have h6 := ((h4.tendsto_integral_sq_sub).add h5.tendsto_integral_sq_sub).const_mul C
    simp only [add_zero, mul_zero] at h6
    obtain ⟨n, hn⟩ := (h6.eventually (gt_mem_nhds hε)).exists
    refine ⟨(p n).1.toFun, _, _, (p n).1.memLp, hP n a ha, hG'.sub (hv n), (hb _ _ _
      (hG'.sub (hv n))).trans (le_trans (le_of_eq ?_) hn.le)⟩
    congr 3
    · exact funext fun y => by rw [norm_sub_rev]
    · refine funext fun y => ?_
      rw [norm_sub_rev (mol.shifted L (p n).1.toFun (lv n) y)]
      congr 2
      simp only [Molecule.shifted]
      module

/-- **Decay of the Laplacian.** -/
lemma isWeightedH2_of_mem_shiftedGraph {p : Decaying q × Decaying q}
    (hp : p ∈ shiftedGraph mol q L) : ∃ w₀ > 0, ∀ w ≤ w₀, IsWeightedH2 w p.1.toFun := by
  obtain ⟨dv, lv, h, h1⟩ := mem_shiftedGraph_iff.1 hp
  obtain ⟨w₁, hw₁, h2⟩ := (decayScale q).finite p.1
  obtain ⟨w₂, hw₂, h3⟩ := (decayScale q).finite p.2
  set w := min w₁ w₂ with hw
  have hw0 : 0 < w := lt_min hw₁ hw₂
  set F : Config q → ℝ := fun y => w * quarticNorm y with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_const.mul contDiff_quarticNorm
  have h4 : MemLp (fun y => Real.exp (F y) • p.1.toFun y) 2 volume :=
    (expNorm_mono (min_le_left _ _) p.1.memLp.aestronglyMeasurable).trans_lt h2
  have h5 : MemLp (fun y => Real.exp (F y) • mol.shifted L p.1.toFun lv y) 2 volume := by
    have h6 : MemLp (fun y => Real.exp (F y) • p.2.toFun y) 2 volume :=
      (expNorm_mono (min_le_right _ _) p.2.memLp.aestronglyMeasurable).trans_lt h3
    exact h6.ae_eq (h1.mono fun y hy => by simp only [hy])
  obtain ⟨C, -, h6⟩ := exists_weighted_energy mol q L (w ^ 2)
  have h7 := (h6 _ _ _ h F hFs (fun y _ => ?_) h4 h5).1
  swap
  · have h8 : ∀ i, partialDeriv i F y = w * partialDeriv i quarticNorm y := fun i => by
      simp only [partialDeriv, hF]
      rw [fderiv_const_mul (contDiff_quarticNorm.differentiable (by simp) y)]
      rfl
    simp only [h8, mul_pow, ← Finset.mul_sum]
    rw [sum_partialDeriv_sq]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) (norm_gradient_quarticNorm_le y))
  have h8 : MemLp (fun y => Real.exp (F y) • lv y) 2 volume := by
    refine (((h7.memLp_coulombEnergy_smul (mol := mol)).sub (h4.const_smul L)).sub h5
      |>.const_smul (2 : ℝ)).ae_eq (ae_of_all _ fun y => ?_)
    simp only [Pi.smul_apply, Pi.sub_apply, Molecule.shifted]
    module
  have h9 : ∀ w' ≤ w / (q + 1), ∀ {f : Config q → ℂ}, AEStronglyMeasurable f volume →
      MemLp (fun y => Real.exp (F y) • f y) 2 volume →
        MemLp (fun y => Real.exp (w' * ‖y‖) • f y) 2 volume := fun w' hw' _ hf hf' => by
    refine hf'.mono ((Real.continuous_exp.comp
      (continuous_const.mul continuous_norm)).aestronglyMeasurable.smul hf)
      (ae_of_all _ fun y => ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have h10 : w' * ‖y‖ ≤ F y := by
      refine (mul_le_mul_of_nonneg_right hw' (norm_nonneg y)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), hF]
      have := norm_le_quarticNorm y
      nlinarith
    gcongr
  exact ⟨w / (q + 1), by positivity, fun w' hw' => ⟨h9 w' hw' p.1.memLp.aestronglyMeasurable h4,
    dv, lv, h, h9 w' hw' h.memLp_laplacian.aestronglyMeasurable h8⟩⟩

/-- The coefficients of a series of pairs in the graph are pairs in the graph. -/
lemma HasSeries.mem_zeroGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝒞 : Set (EuclideanSpace ℝ ι)} {Z Z' : ℝ → OpenTest 𝒞 → Decaying q}
    {Φ Φ' : ℤ → ℝ → OpenTest 𝒞 → Decaying q} (h : HasSeries (decayScale q) Z Φ)
    (h' : HasSeries (decayScale q) Z' Φ') {P : Set (Fin q × R3)}
    (hZ : ∀ l a, (Z l a, Z' l a) ∈ zeroGraph mol q L P) (t : ℤ) (l : ℝ) (a : OpenTest 𝒞) :
    (Φ t l a, Φ' t l a) ∈ zeroGraph mol q L P := by
  have h1 := (h.prodMk h').mem_of_forall (isClosedFamily_zeroGraph mol q L P) one_pos
    (fun l _ => hZ l a) t l
  exact (iSup_le fun _ => le_rfl : ⨆ _ : Set.Ioi (0 : ℝ), zeroGraph mol q L P ≤ _) h1

end MolecularGround
