module

public import MolecularGround.Analysis.PairTagClass
public import MolecularGround.Analysis.PairPathSeries

/-!
# The tag on a slice acts on the series term by term

At a point of norm one the operator `normalizedHigherTag` of the physical coefficient along a slice
is the sum of the operators of the terms. A factor `‖Y‖ ^ i` in a term shifts its power.
-/

open Filter Topology Set
open scoped ContDiff

public section

namespace MolecularGround

variable {m k : ℕ} {D d : ℝ} {V : Set (Config m × Config 1)}
  {f : (Config m × Config 1) × ℝ → ℝ → ℂ} {r : ℤ}
  {c : ℕ → Config m × Config 1 → PairLogPolynomial}

theorem HasPairExpansion.sliceTag (hc : HasPairExpansion V D d f c)
    (hf : IsPairAdmissiblePolynomial V (d / D) f r) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hD : 0 < D) (hd : 0 < d) {C : Set (Config k)} (hC : IsOpenCone C) {γ : Config k → ℝ}
    (hγ : ContDiffOn ℝ ∞ γ C) {w : Config k → Config m × Config 1}
    {T : Config k →L[ℝ] Config m × Config 1} (hw : ∀ Y, HasFDerivAt w T Y) (hw' : ContDiff ℝ ∞ w)
    (hwC : ∀ Y, w Y ∈ V → Y ∈ C) {X : Config k} (hX : w X ∈ V) (hX' : ‖X‖ = 1) (mol : Molecule)
    (h : ℕ) (j : ℤ) (i : ℕ → ℤ) (l₀ : ℝ → ℝ → ℝ) (b : ℕ → ℝ → ℝ → ℝ → Config k → ℂ)
    (hb : ∀ n t τ, 0 < t → ∀ Y, w Y ∈ V →
      (t ^ n : ℝ) • (‖Y‖ ^ i n : ℝ) • b n t τ (l₀ t τ + Real.log ‖Y‖) Y =
        ((t * (‖(w X).1‖ / ‖(w X).2‖)) ^ n : ℝ) •
          pairPathTerm c n (t * (‖(w X).1‖ / ‖(w X).2‖))
            (pairCharacteristicOuterLog D d τ t - Real.log ‖(w X).1‖) (w Y)) :
    ∃ R > 0, ∀ t, 0 < t → t < R → ∀ τ {q : ℕ} (y : Fin q → R3),
      HasSum (fun n => (t ^ n : ℝ) • normalizedHigherTag mol h y γ (j + i n) (l₀ t τ) (b n t τ) X)
        (normalizedHigherTag mol h y γ j (l₀ t τ) (fun _ Y => pairPath D d f
          (t * (‖(w X).1‖ / ‖(w X).2‖)) (pairCharacteristicOuterLog D d τ t -
            Real.log ‖(w X).1‖) (w Y)) X) := by
  have hx := norm_pos_iff.2 (hV' hX).1
  have hu := norm_pos_iff.2 (hV' hX).2.1
  have hρ : 0 < ‖(w X).1‖ / ‖(w X).2‖ := div_pos hx hu
  obtain ⟨h1, h2⟩ := hc.exists_hasSum_fderiv hf hV hV' hD hd
  obtain ⟨R, hR, h3⟩ := h2 _ hX fun e : Fin k × Fin 3 => T (EuclideanSpace.single e 1)
  refine ⟨min (R / (‖(w X).1‖ / ‖(w X).2‖)) (d / D), lt_min (div_pos hR hρ) (div_pos hd hD),
    fun t ht htR τ q y => ?_⟩
  rw [lt_min_iff, lt_div_iff₀ hρ] at htR
  replace hb := fun n => hb n t τ ht
  generalize hl : pairCharacteristicOuterLog D d τ t - Real.log ‖(w X).1‖ = l at *
  generalize hs : t * (‖(w X).1‖ / ‖(w X).2‖) = s at *
  have hs0 : 0 < s := hs ▸ mul_pos ht hρ
  have h4 := (hf.fderiv_pairPath hV hV' hD hd (l := l) hX (s := s) (by
    rw [← hs, show t * (‖(w X).1‖ / ‖(w X).2‖) * (‖(w X).2‖ / ‖(w X).1‖) = t by field_simp]
    exact ⟨ht, htR.2⟩)).1
  rw [normalizedHigherTag_slice hw hw' h4]
  obtain ⟨h6, h5⟩ := h3 s hs0 htR.1 l
  refine (congrArg (HasSum · _) (funext fun n => ?_)).mpr
    (hasSum_tagForm mol h y γ j (l₀ t τ) X h6 (fun e => (h5 e).1) fun e => (h5 e).2)
  have ht0 : t ^ n ≠ 0 := (pow_pos ht n).ne'
  have h7 : ContDiffAt ℝ ∞ (fun b => (s ^ n / t ^ n) • pairPathTerm c n s l b) (w X) :=
    (h1 n s l _ hX).const_smul _
  rw [normalizedHigherTag_zpow_shift hC (hV.preimage hw'.continuous) hwC hγ hX hX'
    (φ := fun Y => (s ^ n / t ^ n) • pairPathTerm c n s l (w Y))
    (fun Y hY => ((h1 n s l _ hY).comp Y hw'.contDiffAt |>.const_smul _).contDiffWithinAt)
    (i n) j (fun Y hY => ?_) mol h y]
  · have h8 (φ : Config m × Config 1 → ℂ) (a v : Config m × Config 1) :
        fderiv ℝ (fun b => (s ^ n / t ^ n) • φ b) a v = (s ^ n / t ^ n) • fderiv ℝ φ a v := by
      rw [show (fun b => (s ^ n / t ^ n) • φ b) = (s ^ n / t ^ n) • φ from rfl,
        fderiv_const_smul_field]
      rfl
    rw [normalizedHigherTag_slice hw hw' h7]
    simp only [h8, tagForm_smul]
    rw [smul_smul, mul_div_cancel₀ _ ht0]
  · rw [div_eq_inv_mul, ← smul_smul, ← hb n Y hY, smul_smul _ (t ^ n), inv_mul_cancel₀ ht0,
      one_smul]

end MolecularGround
