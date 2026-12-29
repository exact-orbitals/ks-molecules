module

public import MolecularGround.Fractional.OneBody
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Limits in the common-density comparison

The potential integrals cancel at each compact cutoff. Passing to lower
and upper limits still permits infinite traces on the left.
-/

open Filter MeasureTheory

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- The equal-density cutoff identity gives a bound on the sum of the two
unknown uncut traces. Neither unknown is assumed finite. -/
theorem trace_le_of_cutoff_identity
    {a b : EReal} {c d : ℝ} {aCut bCut cCut dCut : ℕ → EReal}
    (hidentity : ∀ k, aCut k + bCut k = cCut k + dCut k)
    (ha : a ≤ liminf aCut atTop) (hb : b ≤ liminf bCut atTop)
    (hc : limsup cCut atTop ≤ (c : EReal)) (hd : limsup dCut atTop ≤ (d : EReal)) :
    a + b ≤ (c : EReal) + (d : EReal) := by
  have hfun : aCut + bCut = cCut + dCut := funext hidentity
  calc
    a + b ≤ liminf aCut atTop + liminf bCut atTop := add_le_add ha hb
    _ ≤ liminf (aCut + bCut) atTop := EReal.le_liminf_add
    _ ≤ limsup (cCut + dCut) atTop := by
      rw [hfun]
      exact liminf_le_limsup
    _ ≤ limsup cCut atTop + limsup dCut atTop :=
      EReal.limsup_add_le
        (.inr (hd.trans_lt (EReal.coe_lt_top d)).ne)
        (.inl (hc.trans_lt (EReal.coe_lt_top c)).ne)
    _ ≤ (c : EReal) + (d : EReal) := add_le_add hc hd

/-- A finite upper bound on their sum makes both semibounded traces finite. -/
theorem traces_ne_top_of_add_le {a b : EReal} {c d : ℝ}
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) (h : a + b ≤ (c : EReal) + (d : EReal)) :
    a ≠ ⊤ ∧ b ≠ ⊤ := by
  have hfin : (c : EReal) + (d : EReal) < ⊤ := by
    rw [← EReal.coe_add]
    exact EReal.coe_lt_top (c + d)
  constructor
  · intro hab
    rw [hab, EReal.top_add_of_ne_bot hb] at h
    exact (not_le_of_gt hfin) h
  · intro hbb
    rw [hbb, EReal.add_top_of_ne_bot ha] at h
    exact (not_le_of_gt hfin) h

/-- The extended trace of a form represented by finite values, with infinity
when there is no finite value. -/
def extendedTrace (hasValue : ℝ → Prop) : EReal :=
  ⨅ E : {E : ℝ // hasValue E}, (E.1 : EReal)

private theorem exists_of_extendedTrace_ne_top {hasValue : ℝ → Prop}
    (h : extendedTrace hasValue ≠ ⊤) : ∃ E, hasValue E := by
  by_contra hn
  apply h
  change (⨅ E : {E : ℝ // hasValue E}, (E.1 : EReal)) = ⊤
  refine iInf_eq_top.2 fun E => ?_
  exact (hn ⟨E.1, E.2⟩).elim

namespace DensityMatrix

variable {𝕜 : Type} [RCLike 𝕜] {N : ℝ} (γ : DensityMatrix 𝕜 N)

/-- Kinetic trace of the localized orbitals, with the original occupations.
The localized orbitals need not be orthonormal. -/
def localizedKineticTrace (χ : R3 → ℝ) : EReal :=
  extendedTrace fun T =>
    ∃ g : ℕ → Fin 3 → R3 → 𝕜,
      (∀ i, γ.occupation i ≠ 0 → HasH1Gradient (fun x => χ x • γ.orbital i x) (g i)) ∧
      HasSum (fun i => γ.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T

/-- Trace of the chosen representing form on the localized orbitals. -/
def localizedFormTrace (v χ : R3 → ℝ) : EReal :=
  extendedTrace fun E =>
    ∃ e : ℕ → ℝ,
      (∀ i, γ.occupation i ≠ 0 → HasClosedFormValue v (fun x => χ x • γ.orbital i x) (e i)) ∧
      HasSum (fun i => γ.occupation i * e i) E

end DensityMatrix

/-- Data to be proved by equal-density localization and passage to the
limits. The transported energies are kept as extended traces. -/
structure CommonDensityCutoffs {N : ℝ} (X : DensityMatrix ℝ N) (Y : DensityMatrix ℂ N)
    (w : R3 → ℝ) (T E : ℝ) (χ : ℕ → R3 → ℝ) : Prop where
  cancels : ∀ k, Y.localizedKineticTrace (χ k) + X.localizedFormTrace w (χ k) =
    X.localizedKineticTrace (χ k) + Y.localizedFormTrace w (χ k)
  kinetic_lower : extendedTrace Y.HasKineticEnergy ≤
    liminf (fun k => Y.localizedKineticTrace (χ k)) atTop
  form_lower : extendedTrace (X.HasEnergy w) ≤
    liminf (fun k => X.localizedFormTrace w (χ k)) atTop
  kinetic_upper : limsup (fun k => X.localizedKineticTrace (χ k)) atTop ≤ (T : EReal)
  form_upper : limsup (fun k => Y.localizedFormTrace w (χ k)) atTop ≤ (E : EReal)
  kinetic_not_bot : extendedTrace Y.HasKineticEnergy ≠ ⊥
  form_not_bot : extendedTrace (X.HasEnergy w) ≠ ⊥

/-- Recover a finite kinetic witness for the original complex competitor and a
finite representing-form witness for the real least-kinetic matrix. -/
theorem finite_traces_of_commonDensityCutoffs {N T E : ℝ} {w : R3 → ℝ}
    {X : DensityMatrix ℝ N} {Y : DensityMatrix ℂ N} {χ : ℕ → R3 → ℝ}
    (h : CommonDensityCutoffs X Y w T E χ) :
    (∃ U, Y.HasKineticEnergy U) ∧ (∃ F, X.HasEnergy w F) ∧
      extendedTrace Y.HasKineticEnergy + extendedTrace (X.HasEnergy w) ≤
        (T : EReal) + (E : EReal) := by
  have hle := trace_le_of_cutoff_identity h.cancels h.kinetic_lower h.form_lower
    h.kinetic_upper h.form_upper
  obtain ⟨hY, hX⟩ := traces_ne_top_of_add_le h.kinetic_not_bot h.form_not_bot hle
  exact ⟨exists_of_extendedTrace_ne_top hY, exists_of_extendedTrace_ne_top hX, hle⟩

end MolecularGround.Fractional
