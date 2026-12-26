module

public import MolecularGround.Analysis.Division
public import MolecularGround.Analysis.WeightedInequality

/-!
# The region where some electrons are far away

In the region `farRegion e c a δ R f` the electrons that leave are at a distance comparable to `|X|`
from each other, from the nuclei and from the electrons that stay, and the derivatives of `f` are
small. The support of a function with `IsWeightedPatch` lies in such a region
(`exists_support_subset_farRegion`), and the Coulomb force on the electrons that leave is
`O(|X|⁻²)` there (`farForce_le`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- The map to the electrons that leave, as a linear map. -/
def Division.leavingL (e : Division n m q) : Config n →L[ℝ] Config m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => e.leaving x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The map to the electrons that stay, as a linear map. -/
def Division.stayingL (e : Division n m q) : Config n →L[ℝ] Config q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => e.staying x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] lemma Division.leavingL_apply (e : Division n m q) (x : Config n) :
    e.leavingL x = e.leaving x := rfl

@[simp] lemma Division.stayingL_apply (e : Division n m q) (x : Config n) :
    e.stayingL x = e.staying x := rfl

/-- The electrons that leave are at a distance of order `|X|` from each other and from zero, those
that stay are close to zero, and the derivatives of `f` are small. -/
def farRegion (e : Division n m q) (c a δ R : ℝ) (f : Config m → ℝ) : Set (Config n) :=
  {x | R ≤ ‖e.leaving x‖ ∧ ‖e.staying x‖ ≤ a * ‖e.leaving x‖ ∧
    (∀ j, c * ‖e.leaving x‖ ≤ ‖pos (e.leaving x) j‖) ∧
    (∀ j k, j ≠ k → c * ‖e.leaving x‖ ≤ ‖pos (e.leaving x) j - pos (e.leaving x) k‖) ∧
    ∀ j ∈ Finset.Icc 1 4, ‖iteratedFDeriv ℝ j f (e.leaving x)‖ ≤
      δ * ‖e.leaving x‖ ^ (1 - j : ℤ)}

lemma exists_pos_forall_le {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ c > 0, ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

/-- On the cone over a compact set of separated directions the distances are of order `|X|`. -/
lemma exists_separation {𝒞 K : Set (Config m)} (h𝒞 : IsDirectionCone 𝒞) (hK : IsCompact K)
    (hK𝒞 : K ⊆ 𝒞) : ∃ c > 0, ∀ X ∈ coneOver K, (∀ j, c * ‖X‖ ≤ ‖pos X j‖) ∧
      ∀ j k, j ≠ k → c * ‖X‖ ≤ ‖pos X j - pos X k‖ := by
  have key : ∀ φ : Config m → ℝ, Continuous φ → (∀ X ∈ K, 0 < φ X) →
      (∀ t > 0, ∀ X, φ (t • X) = t * φ X) → ∃ c > 0, ∀ X ∈ coneOver K, c * ‖X‖ ≤ φ X := by
    intro φ hφ h0 h1
    rcases K.eq_empty_or_nonempty with hK0 | hK0
    · refine ⟨1, one_pos, fun X hX => ?_⟩
      obtain ⟨t, -, Y, hY, -⟩ := hX
      simp [hK0] at hY
    obtain ⟨Y₀, hY₀, h2⟩ := hK.exists_isMinOn hK0 hφ.continuousOn
    obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
    have hB' : 0 < |B| + 1 := by positivity
    refine ⟨φ Y₀ / (|B| + 1), div_pos (h0 _ hY₀) hB', ?_⟩
    rintro X ⟨t, ht, Y, hY, rfl⟩
    rw [h1 t ht, norm_smul, Real.norm_of_nonneg ht.le, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hB']
    exact mul_le_mul (h2 hY) ((hB Y hY).trans ((le_abs_self B).trans (by linarith)))
      (norm_nonneg _) (h0 Y hY).le
  have h1 : ∀ j, ∃ c > 0, ∀ X ∈ coneOver K, c * ‖X‖ ≤ ‖pos X j‖ := fun j =>
    key _ (continuous_pos j).norm (fun X hX => norm_pos_iff.2 ((h𝒞.separated X (hK𝒞 hX)).1 j))
      fun t ht X => by rw [pos_smul, norm_smul, Real.norm_of_nonneg ht.le]
  have h2 : ∀ p : Fin m × Fin m, ∃ c > 0, p.1 ≠ p.2 → ∀ X ∈ coneOver K,
      c * ‖X‖ ≤ ‖pos X p.1 - pos X p.2‖ := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, fun h => absurd hp h⟩
    obtain ⟨c, hc, h⟩ := key (fun X => ‖pos X p.1 - pos X p.2‖)
      ((continuous_pos _).sub (continuous_pos _)).norm
      (fun X hX => norm_pos_iff.2 (sub_ne_zero.2 ((h𝒞.separated X (hK𝒞 hX)).2 hp)))
      fun t ht X => by rw [pos_smul, pos_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
    exact ⟨c, hc, fun _ => h⟩
  choose c₁ hc₁ h1 using h1
  choose c₂ hc₂ h2 using h2
  obtain ⟨c, hc, h3⟩ : ∃ c > 0, (∀ j, c ≤ c₁ j) ∧ ∀ p, c ≤ c₂ p := by
    obtain ⟨c, hc, h⟩ := exists_pos_forall_le (f := Sum.elim c₁ c₂) (by
      rintro (j | p)
      exacts [hc₁ j, hc₂ p])
    exact ⟨c, hc, fun j => h (Sum.inl j), fun p => h (Sum.inr p)⟩
  exact ⟨c, hc, fun X hX => ⟨fun j =>
    (mul_le_mul_of_nonneg_right (h3.1 j) (norm_nonneg _)).trans (h1 j X hX), fun j k hjk =>
    (mul_le_mul_of_nonneg_right (h3.2 (j, k)) (norm_nonneg _)).trans (h2 (j, k) hjk X hX)⟩⟩

lemma exists_support_subset_farRegion (e : Division n m q) {𝒞 K : Set (Config m)}
    (h𝒞 : IsDirectionCone 𝒞) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) :
    ∃ c > 0, ∀ a δ R f v lv dv, IsWeightedPatch e K a δ R f v lv dv →
      ∀ x ∉ farRegion e c a δ R f, v x = 0 := by
  obtain ⟨c, hc, h⟩ := exists_separation h𝒞 hK hK𝒞
  refine ⟨c, hc, fun a δ R f v lv dv hv x hx => by_contra fun h0 => hx ?_⟩
  obtain ⟨h1, h2, h3⟩ := hv.support x h0
  exact ⟨h2, h3, (h _ h1).1, (h _ h1).2, fun j hj => hv.deriv_le j hj _ h1 h2⟩

lemma isClosed_farRegion (e : Division n m q) (c a δ : ℝ) {R : ℝ} (hR : 0 < R)
    {f : Config m → ℝ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) : IsClosed (farRegion e c a δ R f) := by
  have hL := e.continuous_leaving
  have hr : Continuous fun x => ‖e.leaving x‖ := hL.norm
  have hs : IsClosed {x : Config n | R ≤ ‖e.leaving x‖} := isClosed_le continuous_const hr
  have ho : IsOpen ({0}ᶜ : Set (Config m)) := isOpen_compl_singleton
  have h0 : ∀ x ∈ {x : Config n | R ≤ ‖e.leaving x‖}, e.leaving x ∈ ({0}ᶜ : Set (Config m)) :=
    fun x hx h => by
      have h1 : R ≤ ‖e.leaving x‖ := hx
      rw [Set.mem_singleton_iff.1 h, norm_zero] at h1
      linarith
  have h5 : ∀ j : ℕ, IsClosed {x | x ∈ {x : Config n | R ≤ ‖e.leaving x‖} ∧
      ‖iteratedFDeriv ℝ j f (e.leaving x)‖ ≤ δ * ‖e.leaving x‖ ^ (1 - j : ℤ)} := by
    intro j
    have h1 : ContinuousOn (iteratedFDeriv ℝ j f) {0}ᶜ :=
      (hf.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
        ho.uniqueDiffOn).congr fun x hx => (iteratedFDerivWithin_of_isOpen j ho hx).symm
    refine hs.isClosed_le (h1.comp hL.continuousOn h0).norm
      (continuousOn_const.mul (hr.continuousOn.zpow₀ _ fun x hx => Or.inl ?_))
    exact norm_ne_zero_iff.2 (h0 x hx)
  have h6 : farRegion e c a δ R f = {x | ‖e.staying x‖ ≤ a * ‖e.leaving x‖} ∩
      (⋂ j, {x | c * ‖e.leaving x‖ ≤ ‖pos (e.leaving x) j‖}) ∩
      (⋂ j, ⋂ k, ⋂ _ : j ≠ k,
        {x | c * ‖e.leaving x‖ ≤ ‖pos (e.leaving x) j - pos (e.leaving x) k‖}) ∩
      {x | R ≤ ‖e.leaving x‖} ∩
      ⋂ j ∈ Finset.Icc 1 4, {x | x ∈ {x : Config n | R ≤ ‖e.leaving x‖} ∧
        ‖iteratedFDeriv ℝ j f (e.leaving x)‖ ≤ δ * ‖e.leaving x‖ ^ (1 - j : ℤ)} := by
    ext x
    simp only [farRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2, h3, h4, h7⟩
      exact ⟨⟨⟨⟨h2, h3⟩, h4⟩, h1⟩, fun j hj => ⟨h1, h7 j hj⟩⟩
    · rintro ⟨⟨⟨⟨h2, h3⟩, h4⟩, h1⟩, h7⟩
      exact ⟨h1, h2, h3, h4, fun j hj => (h7 j hj).2⟩
  rw [h6]
  refine (((((isClosed_le e.continuous_staying.norm (continuous_const.mul hr)).inter
    (isClosed_iInter fun j => ?_)).inter (isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_iInter fun _ => ?_)).inter hs)).inter
      (isClosed_iInter fun j => isClosed_iInter fun _ => h5 j)
  · exact isClosed_le (continuous_const.mul hr) ((continuous_pos j).comp hL).norm
  · exact isClosed_le (continuous_const.mul hr)
      (((continuous_pos j).comp hL).sub ((continuous_pos k).comp hL)).norm

/-! ## The force -/

lemma abs_inverse_square_le {p V : R3} {d B : ℝ} (hd : 0 < d) (hp : d ≤ ‖p‖) (hV : ‖V‖ ≤ B) :
    |(‖p‖ ^ 3)⁻¹ * ⟪p, V⟫_ℝ| ≤ B / d ^ 2 := by
  have hp0 : 0 < ‖p‖ := hd.trans_le hp
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖p‖ ^ 3)⁻¹)]
  calc (‖p‖ ^ 3)⁻¹ * |⟪p, V⟫_ℝ| ≤ (‖p‖ ^ 3)⁻¹ * (‖p‖ * ‖V‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ = ‖V‖ / ‖p‖ ^ 2 := by field_simp
    _ ≤ B / d ^ 2 := div_le_div₀ ((norm_nonneg _).trans hV) hV (by positivity)
        (pow_le_pow_left₀ hd.le hp 2)

/-- The nuclear force on the electrons that stay. -/
def stayingForce (mol : Molecule) (e : Division n m q) (F : Config n → ℝ) (x : Config n) : ℝ :=
  ∑ i, ∑ a, mol.charge a * ((‖pos (e.staying x) i - mol.position a‖ ^ 3)⁻¹ *
    ⟪pos (e.staying x) i - mol.position a, pos (e.staying (∇ F x)) i⟫_ℝ)

/-- **The force on the electrons that leave is small.** The repulsion among the electrons that stay
is assumed to have the good sign. -/
lemma farForce_le (mol : Molecule) (e : Division n m q) {c a : ℝ} (hc : 0 < c) (ha : 2 * a ≤ c) :
    ∃ R₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, ∀ R ≥ R₀, ∀ f, ∀ x ∈ farRegion e c a δ R f,
      ∀ (F : Config n → ℝ) (B : ℝ), ‖∇ F x‖ ≤ B →
      (∀ i k : Fin q, i ≠ k → 0 ≤ pairForce F (e (.inr i)) (e (.inr k)) x) →
      nuclearForce mol F x - ∑ j, ∑ k, (if j < k then pairForce F j k x else 0) ≤
        C * B / ‖e.leaving x‖ ^ 2 + stayingForce mol e F x := by
  obtain ⟨P, hP0, hP⟩ : ∃ P > 0, ∀ b, ‖mol.position b‖ ≤ P := by
    refine ⟨∑ b, ‖mol.position b‖ + 1, by positivity, fun b => ?_⟩
    have := Finset.single_le_sum (f := fun b => ‖mol.position b‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
    linarith
  refine ⟨2 * P / c, by positivity, (4 / c ^ 2) * ∑ _j : Fin m, ∑ b, mol.charge b +
    ∑ _j : Fin n, ∑ _k : Fin n, 8 / c ^ 2, ?_, fun δ R hR f x hx F B hB hstay => ?_⟩
  · have : 0 ≤ ∑ _j : Fin m, ∑ b, mol.charge b :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun b _ => (mol.charge_pos b).le
    positivity
  obtain ⟨h1, h2, h3, h4, -⟩ := hx
  set r := ‖e.leaving x‖ with hr
  have hr0 : 0 < r := (by positivity : 0 < 2 * P / c).trans_le (hR.trans h1)
  have hcr : P ≤ c * r / 2 := by
    have : 2 * P / c ≤ r := hR.trans h1
    rw [div_le_iff₀ hc] at this
    linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hpos : ∀ j, ‖pos (∇ F x) j‖ ≤ B := fun j => (norm_pos_le _ j).trans hB
  have hd : 0 < c * r / 2 := by positivity
  have hstay' : ∀ i, ‖pos (e.staying x) i‖ ≤ c * r / 2 := fun i => by
    refine (norm_pos_le _ i).trans (h2.trans ?_)
    nlinarith
  -- The nuclei.
  have b1 : ∀ i b, mol.charge b * ((‖pos x (e (.inl i)) - mol.position b‖ ^ 3)⁻¹ *
      ⟪pos x (e (.inl i)) - mol.position b, pos (∇ F x) (e (.inl i))⟫_ℝ) ≤
      mol.charge b * (4 / c ^ 2 * (B / r ^ 2)) := by
    intro i b
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((abs_inverse_square_le hd ?_ (hpos _)).trans (le_of_eq ?_))) (mol.charge_pos b).le
    · have h5 := h3 i
      have h6 := norm_sub_norm_le (pos x (e (.inl i))) (mol.position b)
      have h7 := hP b
      rw [e.pos_leaving] at h5
      linarith
    · field_simp
      ring
  -- The other electrons.
  have b2 : ∀ j k, j ≠ k → -pairForce F j k x ≤ 8 / c ^ 2 * (B / r ^ 2) := by
    intro j k hjk
    have h5 : c * r / 2 ≤ ‖pos x j - pos x k‖ → -pairForce F j k x ≤ 8 / c ^ 2 * (B / r ^ 2) := by
      intro h6
      refine (neg_le_abs _).trans ((abs_inverse_square_le (B := 2 * B) hd h6 ?_).trans
        (le_of_eq ?_))
      · exact (norm_sub_le _ _).trans (by linarith [hpos j, hpos k])
      · field_simp
        ring
    obtain ⟨j | j, rfl⟩ := e.surjective j <;> obtain ⟨k | k, rfl⟩ := e.surjective k
    · refine h5 (le_trans ?_ (h4 j k fun h => hjk (by rw [h])))
      linarith [mul_pos hc hr0]
    · refine h5 ?_
      have h6 := h3 j
      have h7 := hstay' k
      have h8 := norm_sub_norm_le (pos x (e (.inl j))) (pos x (e (.inr k)))
      rw [e.pos_leaving] at h6
      rw [e.pos_staying] at h7
      linarith
    · refine h5 ?_
      have h6 := h3 k
      have h7 := hstay' j
      have h8 := norm_sub_norm_le (pos x (e (.inl k))) (pos x (e (.inr j)))
      rw [norm_sub_rev] at h8
      rw [e.pos_leaving] at h6
      rw [e.pos_staying] at h7
      linarith
    · have := hstay j k fun h => hjk (by rw [h])
      have : 0 ≤ 8 / c ^ 2 * (B / r ^ 2) := by positivity
      linarith
  have b3 : -∑ j, ∑ k, (if j < k then pairForce F j k x else 0) ≤
      ∑ _j : Fin n, ∑ _k : Fin n, 8 / c ^ 2 * (B / r ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h
    · exact b2 j k h.ne
    · rw [neg_zero]
      positivity
  have b4 : nuclearForce mol F x ≤ (∑ _j : Fin m, ∑ b, mol.charge b * (4 / c ^ 2 * (B / r ^ 2))) +
      stayingForce mol e F x := by
    rw [nuclearForce, ← e.sum_comp, Fintype.sum_sum_type]
    exact add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => b1 i b) le_rfl
  simp only [← Finset.sum_mul] at b3 b4
  rw [sub_eq_add_neg]
  refine (add_le_add b4 b3).trans (le_of_eq ?_)
  ring

end MolecularGround
