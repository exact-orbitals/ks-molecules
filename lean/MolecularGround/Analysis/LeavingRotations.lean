module

public import MolecularGround.Analysis.ConeGeometry
public import MolecularGround.Analysis.Rotation
public import MolecularGround.Analysis.Slices

/-!
# Differences along rotations of the electrons that leave

`e.turn h t` rotates two coordinates of the electrons that leave by the angle `t`. For a family of
functions `W s` let `e.turned h W` be the family `W s (e.turn h s x)`, and let `e.turnDiff h W` be
the family of the differences `(W s (e.turn h s x) - W s x) / s`. The rotations map the region
`e.patch ν t`, where `|x| ≥ 1/t` and `x` is almost parallel to `ν`, into `e.patch ν (2 t)` for
angles up to `t`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace NNReal ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

namespace Division

variable (e : Division n m q) {a b : Fin m × Fin 3}

/-- The coordinate of the configuration that belongs to a coordinate of the electrons that leave. -/
def leavingIndex (a : Fin m × Fin 3) : Fin n × Fin 3 := (e (Sum.inl a.1), a.2)

lemma leavingIndex_injective : Function.Injective e.leavingIndex := fun a b h => by
  have h1 := e.injective (congrArg Prod.fst h)
  have h2 : (e.leavingIndex a).2 = (e.leavingIndex b).2 := congrArg Prod.snd h
  exact Prod.ext (Sum.inl_injective h1) h2

/-- A rotation of two coordinates of the electrons that leave. -/
def turn (h : a ≠ b) (t : ℝ) : Config n ≃ₗᵢ[ℝ] Config n :=
  rotation (e.leavingIndex_injective.ne h) t

variable (h : a ≠ b)

lemma leaving_turn (t : ℝ) (x : Config n) :
    e.leaving (e.turn h t x) = rotation h t (e.leaving x) := by
  ext c
  change rotation (e.leavingIndex_injective.ne h) t x (e.leavingIndex c) = _
  by_cases ha : c = a
  · rw [ha, rotation_apply_left, rotation_apply_left]
    rfl
  by_cases hb : c = b
  · rw [hb, rotation_apply_right, rotation_apply_right]
    rfl
  · rw [rotation_apply_of_ne _ _ _ (e.leavingIndex_injective.ne ha)
      (e.leavingIndex_injective.ne hb), rotation_apply_of_ne _ _ _ ha hb]
    rfl

lemma staying_turn (t : ℝ) (x : Config n) : e.staying (e.turn h t x) = e.staying x := by
  ext c
  have h1 : ∀ d, ((e (Sum.inr c.1), c.2) : Fin n × Fin 3) ≠ e.leavingIndex d := fun d hd =>
    Sum.inr_ne_inl (e.injective (congrArg Prod.fst hd))
  exact rotation_apply_of_ne (e.leavingIndex_injective.ne h) t x (h1 a) (h1 b)

lemma norm_leaving_turn (t : ℝ) (x : Config n) : ‖e.leaving (e.turn h t x)‖ = ‖e.leaving x‖ := by
  rw [leaving_turn, LinearIsometryEquiv.norm_map]

lemma turn_turn (s t : ℝ) (x : Config n) : e.turn h s (e.turn h t x) = e.turn h (s + t) x :=
  rotation_rotation _ s t x

lemma turn_zero (x : Config n) : e.turn h 0 x = x := rotation_zero _ x

lemma norm_turn_sub_le (t : ℝ) (x : Config n) : ‖e.turn h t x - x‖ ≤ |t| * ‖x‖ :=
  norm_rotation_sub_le _ t x

lemma continuous_turn (t : ℝ) : Continuous (e.turn h t) := (e.turn h t).continuous

lemma measurePreserving_turn (t : ℝ) : MeasurePreserving (e.turn h t) volume volume :=
  (e.turn h t).measurePreserving

/-! ## The regions -/

/-- The configurations with `|x| ≥ 1/t` that are almost parallel to `ν`. -/
def patch (ν : Config m) (t : ℝ) : Set (Config n) := coneRegion e ν t t⁻¹

variable {ν : Config m} {t s : ℝ}

lemma measurableSet_patch : MeasurableSet (e.patch ν t) :=
  (isClosed_coneRegion e ν t t⁻¹).measurableSet

lemma patch_mono (hs : 0 < s) (hst : s ≤ t) : e.patch ν s ⊆ e.patch ν t := fun x hx =>
  ⟨(inv_anti₀ hs hst).trans hx.1,
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)).trans hx.2⟩

/-- The cutoff to a region is one on a smaller region. -/
lemma patch_subset_coneInterior (ht : 0 < t) :
    e.patch ν (t / 4) ⊆ coneInterior e ν t t⁻¹ := fun x hx => by
  obtain ⟨h1, h2⟩ := hx
  have h3 : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) h1
  refine ⟨lt_of_lt_of_le ?_ h1, lt_of_lt_of_le ?_ h2⟩
  · rw [inv_div, inv_eq_one_div, mul_one_div]
    exact div_lt_div_of_pos_right (by norm_num) ht
  · nlinarith

lemma turn_mem_patch (hν : ‖ν‖ = 1) (ht : 0 < t) {x : Config n} (hx : x ∈ e.patch ν (t / 2))
    (hs : |s| ≤ t / 2) : e.turn h s x ∈ e.patch ν t := by
  obtain ⟨h1, h2⟩ := hx
  have h3 : ‖e.turn h s x‖ = ‖x‖ := LinearIsometryEquiv.norm_map _ _
  refine ⟨?_, ?_⟩
  · rw [h3]
    exact (inv_anti₀ (by positivity) (by linarith)).trans h1
  · rw [h3, leaving_turn]
    have h4 : ⟪ν, e.leaving x - rotation h s (e.leaving x)⟫_ℝ ≤ t / 2 * ‖x‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [hν, one_mul, norm_sub_rev]
      exact (norm_rotation_sub_le h s _).trans
        (mul_le_mul hs (norm_leaving_le e x) (norm_nonneg _) (by positivity))
    rw [inner_sub_right] at h4
    linarith

lemma patch_geometry (hν : ‖ν‖ = 1) (ht : 0 < t) (ht' : t ≤ 1 / 2) {x : Config n}
    (hx : x ∈ e.patch ν t) : 1 ≤ ‖e.leaving x‖ ∧ ‖x‖ ≤ 2 * ‖e.leaving x‖ ∧
      (1 - t) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ ∧
        ‖e.staying x‖ ^ 2 ≤ 8 * t * ‖e.leaving x‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := coneRegion_geometry hν ht ht' hx
  have h4 : ⟪ν, e.leaving x⟫_ℝ ≤ ‖e.leaving x‖ := by
    simpa [hν] using real_inner_le_norm ν (e.leaving x)
  have h5 : (2 : ℝ) ≤ t⁻¹ := by
    rw [le_inv_comm₀ two_pos ht]
    linarith
  exact ⟨by linarith, by nlinarith [hx.2, norm_nonneg x], h1, h3⟩

/-! ## Families of functions -/

section Families

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The family at the rotated configuration. -/
def turned (W : ℝ → Config n → F) (s : ℝ) (x : Config n) : F := W s (e.turn h s x)

/-- The family of the difference quotients. -/
def turnDiff (W : ℝ → Config n → F) (s : ℝ) (x : Config n) : F :=
  s⁻¹ • (W s (e.turn h s x) - W s x)

lemma turnDiff_smul (σ : ℝ → Config n → ℝ) (W : ℝ → Config n → F) :
    e.turnDiff h (fun s x => σ s x • W s x) =
      fun s x => e.turnDiff h σ s x • e.turned h W s x + σ s x • e.turnDiff h W s x := by
  funext s x
  simp only [turnDiff, turned, smul_eq_mul]
  module

lemma turnDiff_add (V W : ℝ → Config n → F) : e.turnDiff h (fun s x => V s x + W s x) =
    fun s x => e.turnDiff h V s x + e.turnDiff h W s x := by
  funext s x
  simp only [turnDiff]
  module

lemma turnDiff_sub (V W : ℝ → Config n → F) : e.turnDiff h (fun s x => V s x - W s x) =
    fun s x => e.turnDiff h V s x - e.turnDiff h W s x := by
  funext s x
  simp only [turnDiff]
  module

/-- Repeated difference quotients of one function are difference quotients of a function of the
angle. -/
lemma turnDiff_iterate (f : Config n → F) (k : ℕ) (s θ : ℝ) (x : Config n) :
    (e.turnDiff h)^[k] (fun _ => f) s (e.turn h θ x) =
      (s⁻¹) ^ k • (fwdDiff s)^[k] (fun θ => f (e.turn h θ x)) θ := by
  induction k generalizing θ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', turnDiff, turn_turn, ih, ih,
      fwdDiff, ← smul_sub, smul_smul, pow_succ', add_comm s θ]

end Families

end Division

end MolecularGround
