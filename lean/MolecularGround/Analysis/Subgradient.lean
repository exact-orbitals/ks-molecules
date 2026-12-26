module

public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# A linear function below a convex function

`F u` is the set of the values that are reached at `u`. It may be empty. If the values are convex,
if `0` is the least value at `0`, and if every direction has a value near `0`, then a linear
function is below all values. This is the extension theorem of M. Riesz for the cone of all `(u, r)`
such that a value at `t u` is at most `t r` for some `t > 0`.
-/

public section

namespace MolecularGround

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

theorem exists_linearMap_le (F : Y → Set ℝ) (h0 : 0 ∈ F 0) (hF : ∀ r ∈ F 0, 0 ≤ r)
    (hc : ∀ u v, ∀ r ∈ F u, ∀ s ∈ F v, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      ∃ q ∈ F (a • u + b • v), q ≤ a * r + b * s)
    (hn : ∀ u, ∃ t : ℝ, 0 < t ∧ (F (t • u)).Nonempty) :
    ∃ ℓ : Y →ₗ[ℝ] ℝ, ∀ u, ∀ r ∈ F u, ℓ u ≤ r := by
  have hz : ∃ t : ℝ, 0 < t ∧ ∃ q ∈ F (t • (0 : Y)), q ≤ t * 0 :=
    ⟨1, one_pos, 0, by simpa using h0, by simp⟩
  let S : PointedCone ℝ (Y × ℝ) :=
    { carrier := {p | ∃ t : ℝ, 0 < t ∧ ∃ q ∈ F (t • p.1), q ≤ t * p.2}
      zero_mem' := hz
      add_mem' := by
        rintro ⟨u, r⟩ ⟨v, s⟩ ⟨t, ht, q, hq, hqr⟩ ⟨t', ht', q', hq', hqs⟩
        have h1 : 0 < t + t' := add_pos ht ht'
        obtain ⟨p, hp, hpq⟩ := hc _ _ q hq q' hq' (t' / (t + t')) (t / (t + t')) (div_pos ht' h1)
          (div_pos ht h1) (by field_simp; ring)
        refine ⟨t * t' / (t + t'), by positivity, p, ?_, hpq.trans ?_⟩
        · convert hp using 2
          simp only [Prod.mk_add_mk, smul_add, smul_smul]
          congr 2 <;> ring
        · calc _ ≤ t' / (t + t') * (t * r) + t / (t + t') * (t' * s) :=
                add_le_add (mul_le_mul_of_nonneg_left hqr (by positivity))
                  (mul_le_mul_of_nonneg_left hqs (by positivity))
            _ = _ := by
                simp only [Prod.mk_add_mk]
                ring
      smul_mem' := by
        rintro ⟨c, hc0⟩ ⟨u, r⟩ ⟨t, ht, q, hq, hqr⟩
        rcases eq_or_lt_of_le hc0 with rfl | hc1
        · simpa using hz
        · refine ⟨t / c, div_pos ht hc1, q, ?_, ?_⟩
          · change q ∈ F ((t / c) • c • u)
            rwa [smul_smul, div_mul_cancel₀ _ hc1.ne']
          · change q ≤ t / c * (c * r)
            rwa [← mul_assoc, div_mul_cancel₀ _ hc1.ne'] }
  have hS : ∀ u r, (u, r) ∈ S ↔ ∃ t : ℝ, 0 < t ∧ ∃ q ∈ F (t • u), q ≤ t * r := fun _ _ => Iff.rfl
  let f : Y × ℝ →ₗ.[ℝ] ℝ := (⊥ : Y →ₗ.[ℝ] ℝ).coprod (LinearMap.id.toPMap ⊤)
  have hf : ∀ x : f.domain, x.1.1 = 0 ∧ f x = x.1.2 := fun x => by
    have h1 : x.1.1 = 0 := x.2.1
    refine ⟨h1, ?_⟩
    have h2 : (⊥ : Y →ₗ.[ℝ] ℝ) ⟨x.1.1, x.2.1⟩ = 0 := rfl
    simp only [f, LinearPMap.coprod_apply, h2, zero_add]
    rfl
  obtain ⟨g, hg, hgS⟩ := riesz_extension S f (fun ⟨⟨u, r⟩, hx⟩ hxS => by
      obtain ⟨h1, h2⟩ := hf ⟨⟨u, r⟩, hx⟩
      rw [h2]
      obtain ⟨t, ht, q, hq, hqr⟩ := hxS
      simp only at h1 hq hqr
      rw [h1, smul_zero] at hq
      exact (mul_nonneg_iff_of_pos_left ht).1 ((hF q hq).trans hqr)) fun ⟨u, r⟩ => by
    obtain ⟨t, ht, q, hq⟩ := hn u
    refine ⟨⟨(0, q / t - r), ⟨Submodule.zero_mem _, trivial⟩⟩, (hS _ _).2 ⟨t, ht, q, ?_, ?_⟩⟩
    · simpa using hq
    · simp only
      rw [sub_add_cancel, mul_div_cancel₀ _ ht.ne']
  have hg0 : ∀ r : ℝ, g (0, r) = r := fun r => by
    have h1 := hg ⟨(0, r), ⟨Submodule.zero_mem _, trivial⟩⟩
    rwa [(hf _).2] at h1
  refine ⟨-(g ∘ₗ LinearMap.inl ℝ Y ℝ), fun u r hr => ?_⟩
  have h1 := hgS (u, r) ((hS _ _).2 ⟨1, one_pos, r, by rwa [one_smul], by rw [one_mul]⟩)
  have h2 : g (u, r) = g (u, 0) + r := by
    rw [← hg0 r, ← map_add, hg0]
    simp
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.inl_apply]
  linarith

end MolecularGround
