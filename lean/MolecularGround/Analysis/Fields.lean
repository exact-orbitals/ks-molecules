module

public import MolecularGround.Analysis.SecondOrder
public import MolecularGround.Analysis.SolutionBounds

/-!
# Derivatives along a common shift of the electrons

Let `ξ` be a test function on `ℝ³`. The field `L_c = ∑_k ξ(x_k) ∂_(k,c)` shifts all electrons in the
direction `c`, each by the value of `ξ` at its position. `HasField ξ c f h` says that `h = L_c f` in
the sense of distributions, for `f` and `h` in `L²`.

`IsFieldRegular ξ j k f` says that up to `k` derivatives of `f` along these fields exist, each with
`j` weak derivatives in `L²`. This passes to sums, to products with functions of one position
(`IsFieldRegular.pos_mul`), and from `f` to its gradient, with `j` less by one
(`IsFieldRegular.exists_gradient`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ξ ψ : R3 → ℝ} {c : Fin 3} {f f' h h' : Config n → F} {η : Config n → ℝ}

/-- The derivative of a smooth function along the field. -/
def alongField (ξ : R3 → ℝ) (c : Fin 3) (a : Config n → ℝ) (x : Config n) : ℝ :=
  ∑ k, ξ (pos x k) * partialDeriv (k, c) a x

/-- The divergence of `η` times the field. -/
def fieldDiv (ξ : R3 → ℝ) (c : Fin 3) (η : Config n → ℝ) (x : Config n) : ℝ :=
  ∑ k, partialDeriv (k, c) (fun x => ξ (pos x k) * η x) x

/-- `h` is the derivative of `f` along the field, and both are in `L²`. -/
structure HasField (ξ : R3 → ℝ) (c : Fin 3) (f h : Config n → F) : Prop where
  memLp : MemLp f 2 volume
  memLp_field : MemLp h 2 volume
  weak : ∀ η : Config n → ℝ, IsTest η → ∫ x, fieldDiv ξ c η x • f x = -∫ x, η x • h x

/-! ## Test functions -/

lemma contDiff_comp_pos (hψ : ContDiff ℝ ∞ ψ) (l : Fin n) :
    ContDiff ℝ ∞ fun x : Config n => ψ (pos x l) := hψ.comp (posL l).contDiff

lemma IsTest.pos_mul (hη : IsTest η) (hψ : ContDiff ℝ ∞ ψ) (l : Fin n) :
    IsTest fun x => ψ (pos x l) * η x := hη.smul (contDiff_comp_pos hψ l)

lemma isTest_finsetSum {κ : Type*} (s : Finset κ) {f : κ → Config n → ℝ}
    (hf : ∀ k ∈ s, IsTest (f k)) : IsTest fun x => ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using contDiff_const,
    HasCompactSupport.intro isCompact_empty fun x _ => by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
    exact ⟨h1.smooth.add h2.smooth, h1.compact.add h2.compact⟩

lemma IsTest.fieldDiv (hη : IsTest η) (hξ : IsTest ξ) (c : Fin 3) :
    IsTest (MolecularGround.fieldDiv ξ c η) :=
  isTest_finsetSum _ fun k _ => (hη.pos_mul hξ.smooth k).partialDeriv (k, c)

lemma alongField_comp_pos (hψ : ContDiff ℝ ∞ ψ) (l : Fin n) (x : Config n) :
    alongField ξ c (fun x => ψ (pos x l)) x = ξ (pos x l) * partialDeriv c ψ (pos x l) := by
  simp only [alongField, partialDeriv_comp_pos hψ, mul_ite, mul_zero]
  rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- The product rule for the divergence. -/
lemma fieldDiv_mul (hξ : IsTest ξ) (hη : IsTest η) {a : Config n → ℝ} (ha : ContDiff ℝ ∞ a)
    (x : Config n) :
    fieldDiv ξ c (fun x => a x * η x) x = a x * fieldDiv ξ c η x + alongField ξ c a x * η x := by
  simp only [fieldDiv, alongField, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := partialDeriv_mul (ha.differentiable (by simp) x)
    ((hη.pos_mul hξ.smooth k).smooth.differentiable (by simp) x) (k, c)
  have h2 : (fun x => ξ (pos x k) * (a x * η x)) = fun x => a x * (ξ (pos x k) * η x) :=
    funext fun x => by ring
  rw [h2, h1]
  ring

/-- A partial derivative of the divergence. -/
lemma partialDeriv_fieldDiv (hξ : IsTest ξ) (hη : IsTest η) (p : Fin n × Fin 3) (x : Config n) :
    partialDeriv p (fieldDiv ξ c η) x = fieldDiv ξ c (partialDeriv p η) x +
      partialDeriv (p.1, c) (fun x => partialDeriv p.2 ξ (pos x p.1) * η x) x := by
  have h1 := fun k => hη.pos_mul hξ.smooth k
  have h2 := fun k => (hη.partialDeriv p).pos_mul hξ.smooth k
  have h3 := hη.pos_mul (hξ.partialDeriv p.2).smooth p.1
  have h4 : ∀ k, partialDeriv p (fun x => ξ (pos x k) * η x) = fun x =>
      ξ (pos x k) * partialDeriv p η x +
        if p.1 = k then partialDeriv p.2 ξ (pos x p.1) * η x else 0 := fun k => funext fun x => by
    rw [partialDeriv_mul ((contDiff_comp_pos hξ.smooth k).differentiable (by simp) x)
      (hη.smooth.differentiable (by simp) x), partialDeriv_comp_pos hξ.smooth]
    split_ifs with hk
    · rw [hk]
    · rw [zero_mul]
  have h5 : fieldDiv ξ c η = fun x => ∑ k, partialDeriv (k, c) (fun x => ξ (pos x k) * η x) x := rfl
  rw [h5, partialDeriv_sum fun k _ =>
    ((h1 k).partialDeriv (k, c)).smooth.differentiable (by simp) x]
  have h6 : ∀ k, partialDeriv p (partialDeriv (k, c) fun x => ξ (pos x k) * η x) x =
      partialDeriv (k, c) (fun x => ξ (pos x k) * partialDeriv p η x) x +
        if p.1 = k then
          partialDeriv (p.1, c) (fun x => partialDeriv p.2 ξ (pos x p.1) * η x) x else 0 := by
    intro k
    rw [partialDeriv_comm (h1 k).smooth, h4]
    by_cases hk : p.1 = k
    · simp only [hk, ite_true] at h3 ⊢
      exact partialDeriv_add ((h2 k).smooth.differentiable (by simp) x)
        (h3.smooth.differentiable (by simp) x) _
    · simp only [hk, ite_false, add_zero]
  simp only [h6, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-! ## Rules for the derivative along the field -/

lemma HasH1Gradient.hasField [CompleteSpace F] {g : Fin n × Fin 3 → Config n → F}
    (hf : HasH1Gradient f g) (hξ : IsTest ξ) (c : Fin 3) :
    HasField ξ c f fun x => ∑ k, ξ (pos x k) • g (k, c) x := by
  have h1 : ∀ k, MemLp (fun x => ξ (pos x k) • g (k, c) x) 2 volume := fun k =>
    (hξ.isBoundedSmooth_comp_pos k).memLp (hf.memLp_gradient (k, c))
  refine ⟨hf.memLp, memLp_finsetSum _ fun k _ => h1 k, fun η hη => ?_⟩
  simp only [fieldDiv, Finset.sum_smul, Finset.smul_sum]
  rw [integral_finsetSum _ fun k _ =>
      ((hη.pos_mul hξ.smooth k).partialDeriv (k, c)).integrable_smul hf.memLp,
    integral_finsetSum _ fun k _ => hη.integrable_smul (h1 k), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hf.weak _ (hη.pos_mul hξ.smooth k)]
  simp only [smul_smul, mul_comm]

namespace HasField

lemma add (hξ : IsTest ξ) (hf : HasField ξ c f h) (hf' : HasField ξ c f' h') :
    HasField ξ c (fun x => f x + f' x) fun x => h x + h' x := by
  refine ⟨hf.memLp.add hf'.memLp, hf.memLp_field.add hf'.memLp_field, fun η hη => ?_⟩
  have h1 := hη.fieldDiv hξ c
  simp only [smul_add]
  rw [integral_add (h1.integrable_smul hf.memLp) (h1.integrable_smul hf'.memLp),
    integral_add (hη.integrable_smul hf.memLp_field) (hη.integrable_smul hf'.memLp_field),
    hf.weak η hη, hf'.weak η hη, neg_add]

lemma const_smul (hf : HasField ξ c f h) (t : ℝ) :
    HasField ξ c (fun x => t • f x) fun x => t • h x := by
  refine ⟨hf.memLp.const_smul t, hf.memLp_field.const_smul t, fun η hη => ?_⟩
  simp only [smul_comm _ t, integral_smul]
  rw [hf.weak η hη, smul_neg]

lemma zero : HasField ξ c (fun _ : Config n => (0 : F)) fun _ => 0 :=
  ⟨MemLp.zero', MemLp.zero', fun η _ => by simp⟩

lemma sum (hξ : IsTest ξ) {κ : Type*} (s : Finset κ) {f h : κ → Config n → F}
    (hf : ∀ k ∈ s, HasField ξ c (f k) (h k)) :
    HasField ξ c (fun x => ∑ k ∈ s, f k x) fun x => ∑ k ∈ s, h k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add hξ
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- The product rule. -/
lemma smooth_mul (hξ : IsTest ξ) (hf : HasField ξ c f h) {a : Config n → ℝ}
    (ha : ContDiff ℝ ∞ a) {C : ℝ} (hC : ∀ x, |a x| ≤ C) (hC' : ∀ x, |alongField ξ c a x| ≤ C) :
    HasField ξ c (fun x => a x • f x) fun x => alongField ξ c a x • f x + a x • h x := by
  have hc : Continuous (alongField ξ c a) := continuous_finsetSum _ fun k _ =>
    (contDiff_comp_pos hξ.smooth k).continuous.mul (contDiff_partialDeriv ha _).continuous
  have m1 : MemLp (fun x => a x • f x) 2 volume := hf.memLp.of_le_mul (c := C)
    (ha.continuous.aestronglyMeasurable.smul hf.memLp.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have m2 : MemLp (fun x => alongField ξ c a x • f x) 2 volume := hf.memLp.of_le_mul (c := C)
    (hc.aestronglyMeasurable.smul hf.memLp.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC' x) (norm_nonneg _))
  have m3 : MemLp (fun x => a x • h x) 2 volume := hf.memLp_field.of_le_mul (c := C)
    (ha.continuous.aestronglyMeasurable.smul hf.memLp_field.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  refine ⟨m1, m2.add m3, fun η hη => ?_⟩
  have h1 : IsTest fun x => a x * η x := hη.smul ha
  have h2 := hf.weak _ h1
  have h3 : ∀ x, fieldDiv ξ c η x • a x • f x =
      fieldDiv ξ c (fun x => a x * η x) x • f x - η x • alongField ξ c a x • f x := fun x => by
    rw [fieldDiv_mul hξ hη ha]
    module
  simp only [h3, smul_add]
  rw [integral_sub ((h1.fieldDiv hξ c).integrable_smul hf.memLp) (hη.integrable_smul m2), h2,
    integral_add (hη.integrable_smul m2) (hη.integrable_smul m3)]
  simp only [smul_smul, mul_comm (a _)]
  abel

/-- The product with a function of one position. -/
lemma pos_mul (hξ : IsTest ξ) (hf : HasField ξ c f h) (hψ : IsTest ψ) (l : Fin n) :
    HasField ξ c (fun x => ψ (pos x l) • f x) fun x =>
      (ξ (pos x l) * partialDeriv c ψ (pos x l)) • f x + ψ (pos x l) • h x := by
  obtain ⟨C, hC⟩ := hψ.compact.exists_bound_of_continuous hψ.smooth.continuous
  have h1 : IsTest fun y => ξ y * partialDeriv c ψ y := (hψ.partialDeriv c).smul hξ.smooth
  obtain ⟨C', hC'⟩ := h1.compact.exists_bound_of_continuous h1.smooth.continuous
  have h2 := hf.smooth_mul hξ (contDiff_comp_pos hψ.smooth l) (C := max C C')
    (fun x => (hC _).trans (le_max_left _ _)) fun x => by
      rw [alongField_comp_pos hψ.smooth]
      exact (hC' _).trans (le_max_right _ _)
  simpa only [alongField_comp_pos hψ.smooth] using h2

end HasField

/-- The field and a partial derivative. -/
lemma HasH1Gradient.integral_fieldDiv {g : Fin n × Fin 3 → Config n → F} (hf : HasH1Gradient f g)
    (hξ : IsTest ξ) (hw : HasField ξ c f h) (hη : IsTest η) (p : Fin n × Fin 3) :
    ∫ x, fieldDiv ξ c η x • g p x = (∫ x, partialDeriv p η x • h x) +
      ∫ x, (partialDeriv p.2 ξ (pos x p.1) * η x) • g (p.1, c) x := by
  have h1 := hη.pos_mul (hξ.partialDeriv p.2).smooth p.1
  have h2 := hf.weak _ (hη.fieldDiv hξ c) p
  have h3 := hf.weak _ h1 (p.1, c)
  have h4 := hw.weak _ (hη.partialDeriv p)
  simp only [partialDeriv_fieldDiv hξ hη, add_smul] at h2
  rw [integral_add (((hη.partialDeriv p).fieldDiv hξ c).integrable_smul hf.memLp)
    ((h1.partialDeriv _).integrable_smul hf.memLp), h3, h4] at h2
  rw [← neg_inj, ← h2]
  abel

/-- **The derivative of the gradient along the field.** -/
lemma HasH1Gradient.hasField_gradient [CompleteSpace F] {g gh : Fin n × Fin 3 → Config n → F}
    (hf : HasH1Gradient f g) (hξ : IsTest ξ) (hw : HasField ξ c f h) (hh : HasH1Gradient h gh)
    (p : Fin n × Fin 3) :
    HasField ξ c (g p) fun x =>
      gh p x + (-1 : ℝ) • partialDeriv p.2 ξ (pos x p.1) • g (p.1, c) x := by
  have m1 : MemLp (fun x => partialDeriv p.2 ξ (pos x p.1) • g (p.1, c) x) 2 volume :=
    ((hξ.partialDeriv p.2).isBoundedSmooth_comp_pos p.1).memLp (hf.memLp_gradient _)
  refine ⟨hf.memLp_gradient p, (hh.memLp_gradient p).add (m1.const_smul _), fun η hη => ?_⟩
  rw [hf.integral_fieldDiv hξ hw hη, hh.weak η hη p]
  simp only [smul_add, smul_comm _ (-1 : ℝ)]
  have i1 : Integrable fun x => (-1 : ℝ) • η x • partialDeriv p.2 ξ (pos x p.1) • g (p.1, c) x :=
    (hη.integrable_smul m1).smul (-1 : ℝ)
  rw [integral_add (hη.integrable_smul (hh.memLp_gradient p)) i1, integral_smul]
  simp only [smul_smul, mul_comm (η _)]
  module

/-- **The Laplacian of the derivative along the field.** -/
lemma HasH2Laplacian.field [CompleteSpace F] {g gh : Fin n × Fin 3 → Config n → F}
    {H : Fin n × Fin 3 → Fin n × Fin 3 → Config n → F} {l l' : Config n → F}
    (hf : HasH2Laplacian f g l) (hg : ∀ p, HasH1Gradient (g p) (H p)) (hξ : IsTest ξ)
    (hw : HasField ξ c f h) (hh : HasH1Gradient h gh) (hl : HasField ξ c l l') :
    HasH2Laplacian h gh fun x => l' x + ∑ p : Fin n × Fin 3,
      (partialDeriv p.2 ξ (pos x p.1) • (H p (p.1, c) x + H (p.1, c) p x) +
        partialDeriv p.2 (partialDeriv p.2 ξ) (pos x p.1) • g (p.1, c) x) := by
  have hb := fun p : Fin n × Fin 3 => (hξ.partialDeriv p.2).isBoundedSmooth_comp_pos p.1
  have hb' := fun p : Fin n × Fin 3 =>
    ((hξ.partialDeriv p.2).partialDeriv p.2).isBoundedSmooth_comp_pos p.1
  have m1 := fun p => (hb p).memLp (((hg p).memLp_gradient (p.1, c)).add
    ((hg (p.1, c)).memLp_gradient p))
  have m2 := fun p => (hb' p).memLp (hf.hasH1Gradient.memLp_gradient (p.1, c))
  have m3 := memLp_finsetSum Finset.univ fun p _ => (m1 p).add (m2 p)
  refine ⟨hh, hl.memLp_field.add m3, fun η hη => ?_⟩
  -- one second derivative
  have h1 : ∀ p, ∫ x, partialDeriv p (partialDeriv p η) x • h x =
      (∫ x, partialDeriv p (fieldDiv ξ c η) x • g p x) +
        ∫ x, η x • (partialDeriv p.2 ξ (pos x p.1) • (H p (p.1, c) x + H (p.1, c) p x) +
          partialDeriv p.2 (partialDeriv p.2 ξ) (pos x p.1) • g (p.1, c) x) := fun p => by
    have t1 := hη.pos_mul (hξ.partialDeriv p.2).smooth p.1
    have t2 := (hη.partialDeriv p).pos_mul (hξ.partialDeriv p.2).smooth p.1
    have t3 := hη.pos_mul ((hξ.partialDeriv p.2).partialDeriv p.2).smooth p.1
    have e1 := hf.hasH1Gradient.integral_fieldDiv hξ hw (hη.partialDeriv p) p
    have e2 := (hg p).weak _ t1 (p.1, c)
    have e3 := (hg (p.1, c)).weak _ t1 p
    have e4 : ∀ x, partialDeriv p (fun x => partialDeriv p.2 ξ (pos x p.1) * η x) x =
        partialDeriv p.2 ξ (pos x p.1) * partialDeriv p η x +
          partialDeriv p.2 (partialDeriv p.2 ξ) (pos x p.1) * η x := fun x => by
      rw [partialDeriv_mul ((contDiff_comp_pos (hξ.partialDeriv p.2).smooth _).differentiable
        (by simp) x) (hη.smooth.differentiable (by simp) x),
        partialDeriv_comp_pos (hξ.partialDeriv p.2).smooth]
      simp
    have g1 := hf.hasH1Gradient.memLp_gradient (p.1, c)
    simp only [e4, add_smul] at e3
    rw [integral_add (t2.integrable_smul g1) (t3.integrable_smul g1)] at e3
    have e5 : ∫ x, partialDeriv p (fieldDiv ξ c η) x • g p x =
        (∫ x, fieldDiv ξ c (partialDeriv p η) x • g p x) +
          ∫ x, partialDeriv (p.1, c) (fun x => partialDeriv p.2 ξ (pos x p.1) * η x) x • g p x := by
      simp only [partialDeriv_fieldDiv hξ hη, add_smul]
      exact integral_add (((hη.partialDeriv p).fieldDiv hξ c).integrable_smul
        (hf.hasH1Gradient.memLp_gradient p)) ((t1.partialDeriv _).integrable_smul
        (hf.hasH1Gradient.memLp_gradient p))
    have e6 : ∀ x, η x • (partialDeriv p.2 ξ (pos x p.1) • (H p (p.1, c) x + H (p.1, c) p x) +
        partialDeriv p.2 (partialDeriv p.2 ξ) (pos x p.1) • g (p.1, c) x) =
        (partialDeriv p.2 ξ (pos x p.1) * η x) • H p (p.1, c) x +
          ((partialDeriv p.2 ξ (pos x p.1) * η x) • H (p.1, c) p x +
            (partialDeriv p.2 (partialDeriv p.2 ξ) (pos x p.1) * η x) • g (p.1, c) x) :=
      fun x => by module
    simp only [e6]
    have i1 := t1.integrable_smul ((hg p).memLp_gradient (p.1, c))
    have i2 := t1.integrable_smul ((hg (p.1, c)).memLp_gradient p)
    have i3 := t3.integrable_smul g1
    have i4 : Integrable fun x => (partialDeriv p.2 ξ (pos x p.1) * η x) • H (p.1, c) p x +
      (partialDeriv p.2 (partialDeriv p.2 ξ) (pos x p.1) * η x) • g (p.1, c) x := i2.add i3
    rw [integral_add i1 i4, integral_add i2 i3, e5, e2, e1]
    rw [← sub_eq_zero] at e3 ⊢
    rw [← neg_eq_zero, ← e3]
    abel
  -- the sum of the second derivatives
  have h2 : ∀ {v : Config n → F} {η : Config n → ℝ}, IsTest η → MemLp v 2 volume →
      ∫ x, Δ η x • v x = ∑ p, ∫ x, partialDeriv p (partialDeriv p η) x • v x := fun hη hv => by
    simp only [laplacian_eq_sum_partialDeriv hη.smooth, Finset.sum_smul]
    exact integral_finsetSum _ fun p _ => ((hη.partialDeriv p).partialDeriv p).integrable_smul hv
  have hD := hη.fieldDiv hξ c
  have h3 : ∑ p, ∫ x, partialDeriv p (fieldDiv ξ c η) x • g p x = ∫ x, η x • l' x := by
    have e1 := (h2 hD hf.hasH1Gradient.memLp).symm.trans (hf.weak _ hD)
    rw [hl.weak η hη] at e1
    simp only [hf.hasH1Gradient.weak _ (hD.partialDeriv _), Finset.sum_neg_distrib, neg_inj] at e1
    exact e1
  have i1 := fun p (_ : p ∈ Finset.univ) => hη.integrable_smul ((m1 p).add (m2 p))
  rw [h2 hη hh.memLp, Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, h3]
  refine (congrArg _ (integral_finsetSum _ i1).symm).trans ((integral_add
    (hη.integrable_smul hl.memLp_field) (integrable_finsetSum _ i1)).symm.trans
    (integral_congr_ae (ae_of_all _ fun x => ?_)))
  change _ = η x • (_ + _)
  rw [smul_add, Finset.smul_sum]
  rfl

/-! ## Functions with many derivatives along the fields -/

/-- `f` and its weak derivatives up to the order `j` are in `L²`. -/
def IsSobolev : ℕ → (Config n → F) → Prop
  | 0, f => MemLp f 2 volume
  | j + 1, f => ∃ g, HasH1Gradient f g ∧ ∀ q, IsSobolev j (g q)

/-- The derivatives of `f` along the fields up to the order `k` exist, and they have weak
derivatives up to the order `j` in `L²`. -/
def IsFieldRegular (ξ : R3 → ℝ) (j : ℕ) : ℕ → (Config n → F) → Prop
  | 0, f => IsSobolev j f
  | k + 1, f => IsSobolev j f ∧ ∀ c, ∃ h, HasField ξ c f h ∧ IsFieldRegular ξ j k h

namespace IsSobolev

variable {j : ℕ}

lemma memLp (hf : IsSobolev j f) : MemLp f 2 volume := by
  cases j with
  | zero => exact hf
  | succ j => exact hf.choose_spec.1.memLp

lemma zero : ∀ {j : ℕ}, IsSobolev j fun _ : Config n => (0 : F)
  | 0 => MemLp.zero'
  | _ + 1 =>
    ⟨fun _ _ => 0, ⟨MemLp.zero', fun _ => MemLp.zero', fun η _ i => by simp⟩, fun _ => zero⟩

lemma of_succ : ∀ {j : ℕ} {f : Config n → F}, IsSobolev (j + 1) f → IsSobolev j f
  | 0, _, h => h.memLp
  | _ + 1, _, ⟨g, hg, h⟩ => ⟨g, hg, fun q => (h q).of_succ⟩

lemma add : ∀ {j : ℕ} {f f' : Config n → F}, IsSobolev j f → IsSobolev j f' →
    IsSobolev j fun x => f x + f' x
  | 0, _, _, h, h' => MemLp.add h h'
  | _ + 1, _, _, ⟨_, hg, h⟩, ⟨_, hg', h'⟩ => ⟨_, hg.add hg', fun q => (h q).add (h' q)⟩

lemma const_smul (t : ℝ) : ∀ {j : ℕ} {f : Config n → F}, IsSobolev j f →
    IsSobolev j fun x => t • f x
  | 0, _, h => MemLp.const_smul h t
  | _ + 1, _, ⟨_, hg, h⟩ => ⟨_, hg.const_smul t, fun q => (h q).const_smul t⟩

lemma pos_mul : ∀ {j : ℕ} {f : Config n → F}, IsSobolev j f → ∀ {ψ : R3 → ℝ}, IsTest ψ →
    ∀ l, IsSobolev j fun x => ψ (pos x l) • f x
  | 0, _, h, _, hψ, l => (hψ.isBoundedSmooth_comp_pos l).memLp h
  | j + 1, f, ⟨g, hg, h⟩, ψ, hψ, l => by
    refine ⟨_, hg.mul (hψ.isBoundedSmooth_comp_pos l), fun q => ?_⟩
    have h1 := (h q).pos_mul hψ l
    have h2 := (of_succ ⟨g, hg, h⟩).pos_mul (hψ.partialDeriv q.2) l
    unfold mulGradient
    simp only [partialDeriv_comp_pos hψ.smooth]
    split_ifs
    · exact h1.add h2
    · simpa using h1

end IsSobolev

namespace IsFieldRegular

variable {j k : ℕ}

lemma isSobolev (hf : IsFieldRegular ξ j k f) : IsSobolev j f := by
  cases k with
  | zero => exact hf
  | succ k => exact hf.1

lemma of_succ : ∀ {k : ℕ} {f : Config n → F}, IsFieldRegular ξ j (k + 1) f → IsFieldRegular ξ j k f
  | 0, _, h => h.1
  | _ + 1, _, h => ⟨h.1, fun c => by
    obtain ⟨h1, h2, h3⟩ := h.2 c
    exact ⟨h1, h2, h3.of_succ⟩⟩

lemma of_succ_left : ∀ {k : ℕ} {f : Config n → F}, IsFieldRegular ξ (j + 1) k f →
    IsFieldRegular ξ j k f
  | 0, _, h => IsSobolev.of_succ h
  | _ + 1, _, h => ⟨h.1.of_succ, fun c => by
    obtain ⟨h1, h2, h3⟩ := h.2 c
    exact ⟨h1, h2, h3.of_succ_left⟩⟩

lemma zero : ∀ {k : ℕ}, IsFieldRegular ξ j k fun _ : Config n => (0 : F)
  | 0 => IsSobolev.zero
  | _ + 1 => ⟨IsSobolev.zero, fun _ => ⟨_, HasField.zero, zero⟩⟩

lemma add (hξ : IsTest ξ) : ∀ {k : ℕ} {f f' : Config n → F}, IsFieldRegular ξ j k f →
    IsFieldRegular ξ j k f' → IsFieldRegular ξ j k fun x => f x + f' x
  | 0, _, _, h, h' => IsSobolev.add h h'
  | _ + 1, _, _, h, h' => ⟨h.1.add h'.1, fun c => by
    obtain ⟨h1, h2, h3⟩ := h.2 c
    obtain ⟨h1', h2', h3'⟩ := h'.2 c
    exact ⟨_, h2.add hξ h2', h3.add hξ h3'⟩⟩

lemma const_smul (t : ℝ) : ∀ {k : ℕ} {f : Config n → F}, IsFieldRegular ξ j k f →
    IsFieldRegular ξ j k fun x => t • f x
  | 0, _, h => IsSobolev.const_smul t h
  | _ + 1, _, h => ⟨h.1.const_smul t, fun c => by
    obtain ⟨h1, h2, h3⟩ := h.2 c
    exact ⟨_, h2.const_smul t, h3.const_smul t⟩⟩

/-- The product with a function of one position. -/
lemma pos_mul (hξ : IsTest ξ) : ∀ {k : ℕ} {f : Config n → F}, IsFieldRegular ξ j k f →
    ∀ {ψ : R3 → ℝ}, IsTest ψ → ∀ l, IsFieldRegular ξ j k fun x => ψ (pos x l) • f x
  | 0, _, h, _, hψ, l => IsSobolev.pos_mul h hψ l
  | _ + 1, _, h, ψ, hψ, l => ⟨h.1.pos_mul hψ l, fun c => by
    obtain ⟨h1, h2, h3⟩ := h.2 c
    exact ⟨_, h2.pos_mul hξ hψ l, (h.of_succ.pos_mul hξ ((hψ.partialDeriv c).smul hξ.smooth) l).add
      hξ (h3.pos_mul hξ hψ l)⟩⟩

lemma sum (hξ : IsTest ξ) {κ : Type*} (s : Finset κ) {f : κ → Config n → F}
    (hf : ∀ i ∈ s, IsFieldRegular ξ j k (f i)) :
    IsFieldRegular ξ j k fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add hξ
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- **From a function to its gradient.** -/
lemma exists_gradient [CompleteSpace F] (hξ : IsTest ξ) : ∀ {k : ℕ} {f : Config n → F},
    IsFieldRegular ξ (j + 1) k f →
      ∃ g, HasH1Gradient f g ∧ ∀ q, IsFieldRegular ξ j k (g q)
  | 0, _, h => h
  | k + 1, f, h => by
    obtain ⟨g, hg, hg'⟩ := h.of_succ.exists_gradient hξ
    refine ⟨g, hg, fun q => ⟨(hg' q).isSobolev, fun c => ?_⟩⟩
    obtain ⟨w, h2, h3⟩ := h.2 c
    obtain ⟨gw, hgw, hgw'⟩ := h3.exists_gradient hξ
    exact ⟨_, hg.hasField_gradient hξ h2 hgw q, (hgw' q).add hξ
      (((hg' (q.1, c)).pos_mul hξ (hξ.partialDeriv q.2) q.1).const_smul (-1))⟩

end IsFieldRegular

end MolecularGround
