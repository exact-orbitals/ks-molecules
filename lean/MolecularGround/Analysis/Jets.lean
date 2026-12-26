module

public import MolecularGround.Analysis.BoundedMultipliers
public import MolecularGround.Analysis.CoerciveProblem
public import MolecularGround.Analysis.Energy
public import MolecularGround.Analysis.Factors
public import MolecularGround.Analysis.BoundedGradient
public import MolecularGround.Analysis.Translations

/-!
# Functions together with their gradients

A function `u` in `H¹`, its product `q u` with a weight, and its weak gradient form one vector in
`L²` (`jetPoint`). If `q` satisfies Hardy's inequality (`IsHardyWeight`), then these vectors form a
closed subspace (`jetSpace`). On this subspace a differential operator of second order with the
potential `q` is multiplication by a bounded matrix. A form is coercive on it if the gradient
controls the function (`isCoerciveOn_jetSpace`). Test functions are enough for an equation
(`inner_eq_zero_of_isTest`).
-/

open MeasureTheory Filter Topology InnerProductSpace
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

section Limits

variable {X F : Type*} [MeasureSpace X] [NormedAddCommGroup F]

/-- Convergence in the space `L²`. -/
lemma L2Limit.of_tendsto {v : ℕ → Lp F 2 (volume : Measure X)} {w : Lp F 2 (volume : Measure X)}
    (h : Tendsto v atTop (𝓝 w)) : L2Limit Set.univ (fun k => v k) w :=
  ⟨fun _ => Lp.memLp _, Lp.memLp _, (Lp.tendsto_Lp_iff_tendsto_eLpNorm' v w).1 h,
    fun _ x hx => (hx (Set.mem_univ x)).elim, ae_of_all _ fun x hx => (hx (Set.mem_univ x)).elim⟩

lemma L2Limit.congr_ae {v v' : ℕ → X → F} {w w' : X → F} (h : L2Limit Set.univ v w)
    (hv : ∀ k, v' k =ᵐ[volume] v k) (hw : w' =ᵐ[volume] w) : L2Limit Set.univ v' w' :=
  ⟨fun k => (h.memLp k).ae_eq (hv k).symm, h.memLp_limit.ae_eq hw.symm,
    h.tendsto.congr fun k => eLpNorm_congr_ae ((hv k).symm.sub hw.symm),
    fun _ x hx => (hx (Set.mem_univ x)).elim, ae_of_all _ fun x hx => (hx (Set.mem_univ x)).elim⟩

end Limits

variable {ι : Type*} [Fintype ι]

/-- Fields with one component for `q u`, one for `u` and one for each derivative `∂_p u`. -/
abbrev JetField (ι : Type*) [Fintype ι] :=
  Lp (EuclideanSpace ℂ (Option (Option ι))) 2 (volume : Measure (EuclideanSpace ℝ ι))

/-- The vector `(a, b, c)`. -/
def jetPoint (a b : ℂ) (c : ι → ℂ) : EuclideanSpace ℂ (Option (Option ι)) :=
  WithLp.toLp 2 fun
    | none => a
    | some none => b
    | some (some p) => c p

omit [Fintype ι] in
@[simp] lemma jetPoint_none (a b : ℂ) (c : ι → ℂ) : jetPoint a b c none = a := rfl

omit [Fintype ι] in
@[simp] lemma jetPoint_some_none (a b : ℂ) (c : ι → ℂ) : jetPoint a b c (some none) = b := rfl

omit [Fintype ι] in
@[simp] lemma jetPoint_some_some (a b : ℂ) (c : ι → ℂ) (p : ι) :
    jetPoint a b c (some (some p)) = c p := rfl

lemma norm_sq_jet (v : EuclideanSpace ℂ (Option (Option ι))) :
    ‖v‖ ^ 2 = ‖v none‖ ^ 2 + (‖v (some none)‖ ^ 2 + ∑ p, ‖v (some (some p))‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option, Fintype.sum_option]

/-- The component `i` of a field. -/
def component (i : Option (Option ι)) :
    JetField ι →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) :=
  (EuclideanSpace.proj i).compLpL 2 volume

lemma component_ae (i : Option (Option ι)) (v : JetField ι) :
    component i v =ᵐ[volume] fun x => v x i :=
  ContinuousLinearMap.coeFn_compLp _ v

lemma memLp_component (i : Option (Option ι)) (v : JetField ι) : MemLp (fun x => v x i) 2 volume :=
  (Lp.memLp (component i v)).ae_eq (component_ae i v)

lemma norm_sq_jetField (v : JetField ι) :
    ‖v‖ ^ 2 = (∫ x, ‖v x none‖ ^ 2) + ((∫ x, ‖v x (some none)‖ ^ 2) +
      ∑ p, ∫ x, ‖v x (some (some p))‖ ^ 2) := by
  have h : ∀ i, Integrable fun x => ‖v x i‖ ^ 2 := fun i =>
    (memLp_component i v).integrable_norm_pow two_ne_zero
  have h' : Integrable fun x => ∑ p, ‖v x (some (some p))‖ ^ 2 :=
    integrable_finsetSum _ fun p _ => h _
  have h'' : Integrable fun x => ‖v x (some none)‖ ^ 2 + ∑ p, ‖v x (some (some p))‖ ^ 2 :=
    (h _).add h'
  rw [Lp.norm_def, toReal_eLpNorm_sq (Lp.memLp v), ← integral_finsetSum _ fun p _ => h _,
    ← integral_add (h _) h', ← integral_add (h _) h'']
  exact integral_congr_ae (ae_of_all _ fun x => norm_sq_jet _)

variable [DecidableEq ι]

/-- Hardy's inequality for the weight `q`. -/
structure IsHardyWeight (q : EuclideanSpace ℝ ι → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  hardy : ∀ (u : EuclideanSpace ℝ ι → ℂ) (g : ι → EuclideanSpace ℝ ι → ℂ), HasH1Gradient u g →
    MemLp (fun x => q x • u x) 2 volume ∧ ∫ x, ‖q x • u x‖ ^ 2 ≤ C * ∑ p, ∫ x, ‖g p x‖ ^ 2

/-- The fields `(q u, u, ∇u)` for `u` in `H¹` that vanish on `S`. -/
def jetSpace (q : EuclideanSpace ℝ ι → ℝ) (S : Set (EuclideanSpace ℝ ι)) :
    Submodule ℂ (JetField ι) where
  carrier := {v | HasH1Gradient (fun x => v x (some none)) (fun p x => v x (some (some p))) ∧
    (∀ᵐ x, v x none = q x • v x (some none)) ∧ ∀ᵐ x, x ∈ S → v x (some none) = 0}
  add_mem' {v w} hv hw := by
    have h := Lp.coeFn_add v w
    have h' : ∀ i, (fun x => (v + w) x i) =ᵐ[volume] fun x => v x i + w x i := fun i =>
      h.mono fun x hx => by simp only [hx, Pi.add_apply, PiLp.add_apply]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (hv.1.add hw.1).congr_ae (h' _)
      exact ⟨h1.memLp, fun p => memLp_component _ _, fun η hη p => (h1.weak η hη p).trans
        (congrArg Neg.neg (integral_congr_ae ((h' (some (some p))).mono fun x hx => by
          simp only [hx])))⟩
    · filter_upwards [h' none, h' (some none), hv.2.1, hw.2.1] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4, smul_add]
    · filter_upwards [h' (some none), hv.2.2, hw.2.2] with x h2 h3 h4 hx
      rw [h2, h3 hx, h4 hx, add_zero]
  zero_mem' := by
    have h' : ∀ i, (fun x => (0 : JetField ι) x i) =ᵐ[volume] fun _ => (0 : ℂ) := fun i =>
      (Lp.coeFn_zero (EuclideanSpace ℂ (Option (Option ι))) 2 volume).mono fun x hx =>
        congrArg (fun y : EuclideanSpace ℂ (Option (Option ι)) => y i) hx
    refine ⟨⟨memLp_component _ _, fun p => memLp_component _ _, fun η hη p => ?_⟩, ?_, ?_⟩
    · have h1 : ∀ (a : EuclideanSpace ℝ ι → ℝ) (i : Option (Option ι)),
          ∫ x, a x • (0 : JetField ι) x i = 0 := fun a i =>
        integral_eq_zero_of_ae ((h' i).mono fun x hx => by
          dsimp only at hx ⊢
          rw [hx, smul_zero, Pi.zero_apply])
      rw [h1, h1, neg_zero]
    · filter_upwards [h' none, h' (some none)] with x h1 h2
      rw [h1, h2, smul_zero]
    · filter_upwards [h' (some none)] with x h2 _
      exact h2
  smul_mem' c v hv := by
    have h := Lp.coeFn_smul c v
    have h' : ∀ i, (fun x => (c • v) x i) =ᵐ[volume] fun x => c * v x i := fun i =>
      h.mono fun x hx => by simp only [hx, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (hv.1.clm ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ)).congr_ae (h' _)
      exact ⟨h1.memLp, fun p => memLp_component _ _, fun η hη p => (h1.weak η hη p).trans
        (congrArg Neg.neg (integral_congr_ae ((h' (some (some p))).mono fun x hx => by
          simp only [hx]
          rfl)))⟩
    · filter_upwards [h' none, h' (some none), hv.2.1] with x h1 h2 h3
      rw [h1, h2, h3, mul_smul_comm]
    · filter_upwards [h' (some none), hv.2.2] with x h2 h3 hx
      rw [h2, h3 hx, mul_zero]

variable {q : EuclideanSpace ℝ ι → ℝ} {S : Set (EuclideanSpace ℝ ι)}

lemma jetSpace_mono {S' : Set (EuclideanSpace ℝ ι)} (h : S ⊆ S') : jetSpace q S' ≤ jetSpace q S :=
  fun _ hv => ⟨hv.1, hv.2.1, hv.2.2.mono fun _ h' hx => h' (h hx)⟩

lemma isClosed_jetSpace : IsClosed (jetSpace q S : Set (JetField ι)) := by
  refine IsSeqClosed.isClosed fun v w hv hw => ?_
  have h1 : ∀ i, L2Limit Set.univ (fun k x => v k x i) fun x => w x i := fun i =>
    (L2Limit.of_tendsto ((component i).continuous.continuousAt.tendsto.comp hw)).congr_ae
      (fun k => (component_ae i (v k)).symm) (component_ae i w).symm
  obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have h2 : ∀ᵐ x, ∀ i, Tendsto (fun k => v (s k) x i) atTop (𝓝 (w x i)) := by
    filter_upwards [hs] with x hx i
    exact ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.tendsto _).comp hx
  refine ⟨.of_limit (fun k => (hv k).1) (h1 _) fun p => h1 _, ?_, ?_⟩
  · filter_upwards [h2, ae_all_iff.2 fun k => (hv k).2.1] with x h3 h4
    refine tendsto_nhds_unique (h3 none) ?_
    simp only [h4]
    exact (h3 (some none)).const_smul (q x)
  · filter_upwards [h2, ae_all_iff.2 fun k => (hv k).2.2] with x h3 h4 hx
    refine tendsto_nhds_unique (h3 (some none)) ?_
    simp only [h4 _ hx]
    exact tendsto_const_nhds

/-- The field `(q u, u, ∇u)`. -/
lemma IsHardyWeight.exists_jet {C : ℝ} (hq : IsHardyWeight q C) {u : EuclideanSpace ℝ ι → ℂ}
    {g : ι → EuclideanSpace ℝ ι → ℂ} (h : HasH1Gradient u g) : ∃ v : JetField ι,
      v =ᵐ[volume] fun x => jetPoint (q x • u x) (u x) fun p => g p x := by
  have h1 : MemLp (fun x => jetPoint (q x • u x) (u x) fun p => g p x) 2 volume := by
    refine MemLp.of_eval_piLp fun i => ?_
    rcases i with _ | _ | p
    · exact (hq.hardy u g h).1
    · exact h.memLp
    · exact h.memLp_gradient p
  exact ⟨h1.toLp, h1.coeFn_toLp⟩

lemma mem_jetSpace_of_ae {u : EuclideanSpace ℝ ι → ℂ} {g : ι → EuclideanSpace ℝ ι → ℂ}
    (h : HasH1Gradient u g) (h0 : ∀ᵐ x, x ∈ S → u x = 0) {v : JetField ι}
    (hv : v =ᵐ[volume] fun x => jetPoint (q x • u x) (u x) fun p => g p x) : v ∈ jetSpace q S := by
  have h1 : (fun x => v x (some none)) =ᵐ[volume] u := hv.mono fun x hx => by simp only [hx,
    jetPoint_some_none]
  refine ⟨⟨memLp_component _ _, fun p => memLp_component _ _, fun η hη p =>
    ((h.congr_ae h1).weak η hη p).trans (congrArg Neg.neg (integral_congr_ae (hv.mono fun x hx => by
      simp only [hx, jetPoint_some_some])))⟩, ?_, ?_⟩
  · filter_upwards [hv] with x hx
    simp only [hx, jetPoint_none, jetPoint_some_none]
  · filter_upwards [h1, h0] with x hx h2 hxS
    rw [hx, h2 hxS]

/-- **Hardy's inequality** on the fields. -/
lemma IsHardyWeight.integral_sq_le {C : ℝ} (hq : IsHardyWeight q C) {v : JetField ι}
    (hv : v ∈ jetSpace q S) :
    ∫ x, ‖v x none‖ ^ 2 ≤ C * ∑ p, ∫ x, ‖v x (some (some p))‖ ^ 2 := by
  refine le_trans (le_of_eq ?_) (hq.hardy _ _ hv.1).2
  exact integral_congr_ae (hv.2.1.mono fun x hx => by simp only [hx])

/-- **A coercive form.** The gradient controls `q u` by Hardy's inequality. If `u` is small compared
to the gradient, the terms of lower order do no harm. -/
lemma isCoerciveOn_jetSpace {C : ℝ} (hq : IsHardyWeight q C) {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ v ∈ jetSpace q S, ∫ x, ‖v x (some none)‖ ^ 2 ≤
      δ * ∑ p, ∫ x, ‖v x (some (some p))‖ ^ 2)
    {B : Lp (Option (Option ι) → Option (Option ι) → ℂ) ∞ (volume : Measure (EuclideanSpace ℝ ι))}
    {ω : ℂ} {a b c : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * C + b * δ ≤ c / 2)
    (hB : ∀ᵐ x, ∀ v : EuclideanSpace ℂ (Option (Option ι)),
      c * ∑ p, ‖v (some (some p))‖ ^ 2 - (a * ‖v none‖ ^ 2 + b * ‖v (some none)‖ ^ 2) ≤
        (ω * ∑ i, star (v i) * ∑ j, B x i j * v j).re) :
    IsCoerciveOn (jetSpace q S) ω (matrixOperator B) := by
  refine ⟨c / 2 / (1 + C + δ), div_pos (half_pos hc) (by linarith [hq.nonneg]), fun v hv => ?_⟩
  have h1 := hq.integral_sq_le hv
  have h2 := hS v hv
  set G := ∑ p, ∫ x, ‖v x (some (some p))‖ ^ 2 with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun p _ => integral_nonneg fun x => sq_nonneg _
  have h3 : ‖v‖ ^ 2 ≤ (1 + C + δ) * G := by
    rw [norm_sq_jetField]
    linarith
  have hi : ∀ i, Integrable fun x => ‖v x i‖ ^ 2 := fun i =>
    (memLp_component i v).integrable_norm_pow two_ne_zero
  have h4 : c * G - (a * ∫ x, ‖v x none‖ ^ 2) - (b * ∫ x, ‖v x (some none)‖ ^ 2) ≤
      (ω * ⟪v, matrixOperator B v⟫_ℂ).re := by
    have i1 : Integrable fun x => c * ∑ p, ‖v x (some (some p))‖ ^ 2 :=
      (integrable_finsetSum _ fun p _ => hi _).const_mul c
    have i2 : Integrable fun x => a * ‖v x none‖ ^ 2 + b * ‖v x (some none)‖ ^ 2 :=
      ((hi _).const_mul a).add ((hi _).const_mul b)
    have h5 : ∫ x, (c * ∑ p, ‖v x (some (some p))‖ ^ 2 -
        (a * ‖v x none‖ ^ 2 + b * ‖v x (some none)‖ ^ 2)) =
        c * G - (a * ∫ x, ‖v x none‖ ^ 2) - (b * ∫ x, ‖v x (some none)‖ ^ 2) := by
      rw [integral_sub i1 i2, integral_add ((hi _).const_mul a) ((hi _).const_mul b),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun p _ => hi _]
      ring
    have i3 : Integrable fun x => ω * ⟪v x, matrixOperator B v x⟫_ℂ :=
      (L2.integrable_inner v (matrixOperator B v)).const_mul ω
    rw [← h5, L2.inner_def, ← integral_const_mul]
    refine le_trans ?_ (le_of_eq (integral_re i3))
    refine integral_mono_ae (i1.sub i2) i3.re ?_
    filter_upwards [hB, matrixOperator_ae B v] with x hx hy
    refine (hx (v x)).trans (le_of_eq ?_)
    rw [hy, PiLp.inner_apply]
    refine congrArg (fun z => (ω * z).re) (Finset.sum_congr rfl fun i _ => ?_)
    rw [matrixAction_apply, RCLike.inner_apply, mul_comm]
    rfl
  refine le_trans ?_ h4
  have h6 : c / 2 / (1 + C + δ) * ‖v‖ ^ 2 ≤ c / 2 * G := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hq.nonneg])]
    nlinarith
  refine h6.trans ?_
  have h7 := mul_le_mul_of_nonneg_left h1 ha
  have h8 := mul_le_mul_of_nonneg_left h2 hb
  have h9 := mul_le_mul_of_nonneg_right h hG0
  nlinarith

/-- Limits in `H¹` are limits of the fields. -/
lemma IsHardyWeight.tendsto_jet {C : ℝ} (hq : IsHardyWeight q C)
    {u : ℕ → EuclideanSpace ℝ ι → ℂ} {g : ℕ → ι → EuclideanSpace ℝ ι → ℂ}
    {f : EuclideanSpace ℝ ι → ℂ} {df : ι → EuclideanSpace ℝ ι → ℂ}
    (h : ∀ k, HasH1Gradient (u k) (g k)) (hf : HasH1Gradient f df)
    (hu : Tendsto (fun k => ∫ x, ‖u k x - f x‖ ^ 2) atTop (𝓝 0))
    (hg : ∀ p, Tendsto (fun k => ∫ x, ‖g k p x - df p x‖ ^ 2) atTop (𝓝 0))
    {v : ℕ → JetField ι} {w : JetField ι}
    (hv : ∀ k, v k =ᵐ[volume] fun x => jetPoint (q x • u k x) (u k x) fun p => g k p x)
    (hw : w =ᵐ[volume] fun x => jetPoint (q x • f x) (f x) fun p => df p x) :
    Tendsto v atTop (𝓝 w) := by
  have h1 : Tendsto (fun k => (∫ x, ‖u k x - f x‖ ^ 2) +
      (C + 1) * ∑ p, ∫ x, ‖g k p x - df p x‖ ^ 2) atTop (𝓝 0) := by
    simpa using hu.add ((tendsto_finsetSum Finset.univ fun p _ => hg p).const_mul (C + 1))
  have h2 : ∀ k, ‖v k - w‖ ^ 2 ≤ (∫ x, ‖u k x - f x‖ ^ 2) +
      (C + 1) * ∑ p, ∫ x, ‖g k p x - df p x‖ ^ 2 := by
    intro k
    have h3 : (v k - w : JetField ι) =ᵐ[volume] fun x => jetPoint (q x • (u k x - f x))
        (u k x - f x) fun p => g k p x - df p x := by
      filter_upwards [Lp.coeFn_sub (v k) w, hv k, hw] with x h4 h5 h6
      rw [h4, Pi.sub_apply, h5, h6]
      ext i
      rcases i with _ | _ | p
      · exact (smul_sub _ _ _).symm
      · rfl
      · rfl
    have h4 := hq.integral_sq_le (mem_jetSpace_of_ae (S := ∅) (q := q) ((h k).sub hf)
      (ae_of_all _ fun x hx => hx.elim) h3)
    have h5 : ∀ (i : Option (Option ι)) (F : EuclideanSpace ℝ ι → ℂ),
        (∀ x, jetPoint (q x • (u k x - f x)) (u k x - f x) (fun p => g k p x - df p x) i = F x) →
        ∫ x, ‖(v k - w : JetField ι) x i‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := fun i F hF =>
      integral_congr_ae (h3.mono fun x hx => by simp only [hx, hF])
    have h6 : ∑ p, ∫ x, ‖(v k - w : JetField ι) x (some (some p))‖ ^ 2 =
        ∑ p, ∫ x, ‖g k p x - df p x‖ ^ 2 := Finset.sum_congr rfl fun p _ => h5 _ _ fun x => rfl
    have h7 : ∫ x, ‖(v k - w : JetField ι) x (some none)‖ ^ 2 = ∫ x, ‖u k x - f x‖ ^ 2 :=
      h5 _ _ fun x => rfl
    rw [norm_sq_jetField, h7, h6]
    rw [h6] at h4
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (squeeze_zero (fun k => sq_nonneg _) h2 h1).sqrt
  simpa using h3

/-- An equation against test functions holds against all functions in `H¹`. -/
lemma inner_eq_zero_of_isTest {C : ℝ} (hq : IsHardyWeight q C) {w : JetField ι}
    (h : ∀ η : EuclideanSpace ℝ ι → ℝ, IsTest η → ∫ x, (η x * (q x * w x none + w x (some none)) +
      ∑ p, partialDeriv p η x * w x (some (some p))) = 0) {φ : JetField ι}
    (hφ : φ ∈ jetSpace q S) : ⟪φ, w⟫_ℂ = 0 := by
  -- Test functions.
  have h1 : ∀ η : EuclideanSpace ℝ ι → ℝ, IsTest η → ∀ v : JetField ι,
      (v =ᵐ[volume] fun x => jetPoint (q x • (η x : ℂ)) (η x)
        fun p => ((partialDeriv p η x : ℝ) : ℂ)) →
      ⟪v, w⟫_ℂ = 0 := by
    intro η hη v hv
    rw [L2.inner_def, ← h η hη]
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    rw [hx, PiLp.inner_apply, Fintype.sum_option, Fintype.sum_option]
    simp only [jetPoint_none, jetPoint_some_none, jetPoint_some_some, RCLike.inner_apply,
      Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [← add_assoc]
    refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun p _ => mul_comm _ _)
  -- Real functions with compact support.
  have h2 : ∀ (r : EuclideanSpace ℝ ι → ℝ) (dr : ι → EuclideanSpace ℝ ι → ℝ),
      HasH1Gradient r dr → HasCompactSupport r → ∀ v : JetField ι,
      (v =ᵐ[volume] fun x => jetPoint (q x • (r x : ℂ)) (r x) fun p => (dr p x : ℂ)) →
      ⟪v, w⟫_ℂ = 0 := by
    intro r dr hr hrc v hv
    obtain ⟨K, -, u, hu, h3, h4, -⟩ := hr.exists_smoothing_compact hrc
    have h5 := fun k => (hu k).hasH1Gradient.clm Complex.ofRealCLM
    choose vk hvk using fun k => hq.exists_jet (h5 k)
    have h6 := hq.tendsto_jet h5 (hr.clm Complex.ofRealCLM)
      (h3.tendsto_integral_sq_sub.congr fun k => by
        simp only [Complex.ofRealCLM_apply, ← Complex.ofReal_sub, Complex.norm_real])
      (fun p => (h4 p).tendsto_integral_sq_sub.congr fun k => by
        simp only [Complex.ofRealCLM_apply, ← Complex.ofReal_sub, Complex.norm_real]) hvk hv
    exact tendsto_nhds_unique (h6.inner tendsto_const_nhds)
      (tendsto_const_nhds.congr fun k => (h1 _ (hu k) _ (hvk k)).symm)
  -- Real functions.
  have h3 : ∀ (r : EuclideanSpace ℝ ι → ℝ) (dr : ι → EuclideanSpace ℝ ι → ℝ),
      HasH1Gradient r dr → ∀ v : JetField ι,
      (v =ᵐ[volume] fun x => jetPoint (q x • (r x : ℂ)) (r x) fun p => (dr p x : ℂ)) →
      ⟪v, w⟫_ℂ = 0 := by
    intro r dr hr v hv
    obtain ⟨χ, A, hA, hχ, hχ1, hχ2, hχ3, -⟩ := exists_cutoff ι
    have h4 : ∀ k, HasH1Gradient (fun x => χ k x • r x)
        fun p x => χ k x • dr p x + partialDeriv p (χ k) x • r x := fun k =>
      ⟨memLp_smul_of_bounded (hχ k).smooth.continuous.aestronglyMeasurable (hχ1 k) hr.memLp,
        fun p => (memLp_smul_of_bounded (hχ k).smooth.continuous.aestronglyMeasurable (hχ1 k)
          (hr.memLp_gradient p)).add (memLp_smul_of_bounded
          ((hχ k).partialDeriv p).smooth.continuous.aestronglyMeasurable (hχ3 k p) hr.memLp),
        hr.weak_smul (hχ k).smooth⟩
    have h5 := fun k => (h4 k).clm Complex.ofRealCLM
    choose vk hvk using fun k => hq.exists_jet (h5 k)
    have h7 : ∀ k : ℕ, A / (k + 1) ≤ A := fun k =>
      div_le_self hA (by linarith [k.cast_nonneg (α := ℝ)])
    have i0 := hr.memLp.integrable_sq
    have h8 : Tendsto (fun k => ∫ x, ‖((χ k x • r x : ℝ) : ℂ) - (r x : ℂ)‖ ^ 2) atTop (𝓝 0) := by
      rw [← integral_zero (EuclideanSpace ℝ ι) ℝ]
      refine tendsto_integral_of_dominated_convergence (fun x => 4 * r x ^ 2)
        (fun k => (((h5 k).memLp.sub (hr.clm Complex.ofRealCLM).memLp).integrable_norm_pow
          two_ne_zero).aestronglyMeasurable) (i0.const_mul 4) (fun k => ae_of_all _ fun x => ?_)
        (ae_of_all _ fun x => ?_)
      · rw [← Complex.ofReal_sub, Complex.norm_real, norm_pow, norm_norm, Real.norm_eq_abs,
          sq_abs, smul_eq_mul]
        have h9 := abs_le.1 (hχ1 k x)
        nlinarith [sq_nonneg (r x), mul_nonneg (sq_nonneg (r x)) (by nlinarith :
          (0 : ℝ) ≤ 4 - (χ k x - 1) ^ 2)]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hχ2 x] with k hk
        simp [hk]
    have h9 : ∀ p, Tendsto (fun k => ∫ x, ‖((χ k x • dr p x + partialDeriv p (χ k) x • r x : ℝ) :
        ℂ) - (dr p x : ℂ)‖ ^ 2) atTop (𝓝 0) := by
      intro p
      rw [← integral_zero (EuclideanSpace ℝ ι) ℝ]
      refine tendsto_integral_of_dominated_convergence
        (fun x => 8 * dr p x ^ 2 + 2 * A ^ 2 * r x ^ 2)
        (fun k => ((((h5 k).memLp_gradient p).sub
          ((hr.clm Complex.ofRealCLM).memLp_gradient p)).integrable_norm_pow
          two_ne_zero).aestronglyMeasurable)
        (((hr.memLp_gradient p).integrable_sq.const_mul 8).add (i0.const_mul (2 * A ^ 2)))
        (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · rw [← Complex.ofReal_sub, Complex.norm_real, norm_pow, norm_norm, Real.norm_eq_abs,
          sq_abs, smul_eq_mul, smul_eq_mul]
        have h9 := abs_le.1 (hχ1 k x)
        have h10 := sq_le_sq' (by linarith [(abs_le.1 ((hχ3 k p x).trans (h7 k))).1])
          (abs_le.1 ((hχ3 k p x).trans (h7 k))).2
        have h11 := mul_le_mul_of_nonneg_right h10 (sq_nonneg (r x))
        have h12 := mul_nonneg (sq_nonneg (dr p x)) (by nlinarith :
          (0 : ℝ) ≤ 4 - (χ k x - 1) ^ 2)
        nlinarith [sq_nonneg ((χ k x - 1) * dr p x - partialDeriv p (χ k) x * r x)]
      · have h10 : Tendsto (fun k => partialDeriv p (χ k) x) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun k => hχ3 k p x) ?_
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A
          simpa only [mul_one_div, mul_zero] using this
        have h11 : Tendsto (fun k => ‖((1 * dr p x + partialDeriv p (χ k) x * r x : ℝ) : ℂ) -
            (dr p x : ℂ)‖ ^ 2) atTop (𝓝 0) := by
          have h12 : Continuous fun a : ℝ => ‖((1 * dr p x + a * r x : ℝ) : ℂ) -
            (dr p x : ℂ)‖ ^ 2 := by fun_prop
          exact (h12.tendsto' 0 0 (by simp)).comp h10
        refine h11.congr' ?_
        filter_upwards [hχ2 x] with k hk
        rw [hk, smul_eq_mul, smul_eq_mul]
    have h6 := hq.tendsto_jet h5 (hr.clm Complex.ofRealCLM) h8 h9 hvk hv
    exact tendsto_nhds_unique (h6.inner tendsto_const_nhds)
      (tendsto_const_nhds.congr fun k => (h2 _ _ (h4 k)
        ((hχ k).compact.smul_right) _ (hvk k)).symm)
  have h4 := hφ.1.clm Complex.reCLM
  have h5 := hφ.1.clm Complex.imCLM
  obtain ⟨a, ha⟩ := hq.exists_jet (h4.clm Complex.ofRealCLM)
  obtain ⟨b, hb⟩ := hq.exists_jet (h5.clm Complex.ofRealCLM)
  have h6 : φ = a + Complex.I • b := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add a (Complex.I • b), Lp.coeFn_smul Complex.I b, ha, hb, hφ.2.1]
      with x h7 h8 h9 h10 h11
    rw [h7, Pi.add_apply, h8, Pi.smul_apply, h9, h10]
    have h12 : ∀ z : ℂ, z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := fun z => by
      rw [mul_comm, Complex.re_add_im]
    ext i
    rcases i with _ | _ | p
    · simp only [PiLp.add_apply, PiLp.smul_apply, jetPoint_none, h11, smul_eq_mul,
        Complex.real_smul, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply]
      linear_combination (q x : ℂ) * h12 (φ x (some none))
    · exact h12 _
    · exact h12 _
  rw [h6, inner_add_left, inner_smul_left, h3 _ _ h4 a ha, h3 _ _ h5 b hb, mul_zero, add_zero]

end MolecularGround
