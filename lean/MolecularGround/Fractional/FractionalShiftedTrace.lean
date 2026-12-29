module

public import MolecularGround.Fractional.OneBody
public import MolecularGround.Analysis.RealFormSpace

/-!
# The extended shifted one-body trace

A shift is valid when it makes the core form nonnegative. For a closable
form this inequality passes to every finite closed-form value. The extended
trace then records both missing orbital values and a divergent sum.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

theorem exists_validFormShift {𝕜 : Type} [RCLike 𝕜] {v : R3 → ℝ}
    (hv : InClosableClass 𝕜 v) : ∃ s, ValidFormShift 𝕜 v s := by
  obtain ⟨s, hs⟩ := hv.bddBelow
  exact ⟨s, fun f hf => by linarith [hs f hf]⟩

/-- The lower-bound shift extends to the closure through the defining
approximating sequence. -/
theorem ValidFormShift.nonneg_value {𝕜 : Type} [RCLike 𝕜] {v : R3 → ℝ} {s E : ℝ}
    {f : R3 → 𝕜} (hs : ValidFormShift 𝕜 v s) (hf : MemLp f 2 volume)
    (hE : HasClosedFormValue v f E) : 0 ≤ E + s * ∫ x, ‖f x‖ ^ 2 := by
  obtain ⟨u, hu, hL, hlim⟩ := hE
  have h₂ : L2Limit Set.univ u f := ⟨fun k => (hu.1 k).memLp, hf, hL, by simp, by simp⟩
  exact ge_of_tendsto (hlim.add (h₂.tendsto_integral_sq.const_mul s))
    (Eventually.of_forall fun k => hs (u k) (hu.1 k))

/-- A finite real closed-form value is unique by injectivity of the embedded
form completion. -/
theorem closedFormValue_unique_real {v : R3 → ℝ} {f : R3 → ℝ} {a b : ℝ}
    (hv : InClosableClass ℝ v) (hf : MemLp f 2 volume)
    (ha : HasClosedFormValue v f a) (hb : HasClosedFormValue v f b) : a = b := by
  let d := formDataOfInC2 v hv
  obtain ⟨y, hy, _⟩ := d.domain_of_closureValue hf ha
  have h₁ := d.norm_sq_of_closureValue hf ha hy
  have h₂ := d.norm_sq_of_closureValue hf hb hy
  linarith

/-- The unique values on the two real components determine the complex
closed-form value. -/
theorem closedFormValue_unique_complex {v : R3 → ℝ} {f : R3 → ℂ} {a b : ℝ}
    (hv : InClosableClass ℂ v) (hf : MemLp f 2 volume)
    (ha : HasClosedFormValue v f a) (hb : HasClosedFormValue v f b) : a = b := by
  have hr := (inClosableClass_complex_iff_real v).1 hv
  obtain ⟨ar, ai, har, hai, h₁⟩ := ha.re_im hr hf
  obtain ⟨br, bi, hbr, hbi, h₂⟩ := hb.re_im hr hf
  rw [← h₁, ← h₂, closedFormValue_unique_real hr (Complex.reCLM.comp_memLp' hf) har hbr,
    closedFormValue_unique_real hr (Complex.imCLM.comp_memLp' hf) hai hbi]

namespace DensityMatrix

variable {𝕜 : Type} [RCLike 𝕜] {N : ℝ} (γ : DensityMatrix 𝕜 N) {v : R3 → ℝ} {s : ℝ}

private theorem norm_sq_orbital (i : ℕ) (hi : γ.occupation i ≠ 0) :
    ∫ x, ‖γ.orbital i x‖ ^ 2 = 1 := by
  have h := γ.orthonormal i i hi hi
  simp only [inner_self_eq_norm_sq_to_K, ite_true, ← RCLike.ofReal_pow] at h
  rw [integral_ofReal] at h
  exact_mod_cast h

/-- Finite shifted trace forces every positively occupied orbital into the
closed-form domain. -/
theorem exists_orbital_energy_of_shiftedEnergy_ne_top (hT : γ.shiftedEnergy v s ≠ ∞)
    (i : ℕ) (hi : γ.occupation i ≠ 0) : ∃ E, HasClosedFormValue v (γ.orbital i) E := by
  by_contra! h
  have : IsEmpty {E : ℝ // HasClosedFormValue v (γ.orbital i) E} := ⟨fun e => h e.1 e.2⟩
  apply hT
  apply top_unique
  unfold shiftedEnergy
  refine le_trans ?_ (le_tsum _ i)
  simp [iInf_of_isEmpty, ENNReal.mul_top, (γ.occupation_nonneg i).lt_of_ne' hi]

/-- Once all occupied orbital values are supplied, each extended summand is
the nonnegative shifted real summand. Zero occupations contribute zero even
when their orbitals have no closed-form value. -/
theorem shiftedEnergy_eq_sum_of_values (hs : ValidFormShift 𝕜 v s)
    (huniq : ∀ (f : R3 → 𝕜), MemLp f 2 volume → ∀ {a b : ℝ},
      HasClosedFormValue v f a → HasClosedFormValue v f b → a = b)
    {e : ℕ → ℝ} (he : ∀ i, γ.occupation i ≠ 0 → HasClosedFormValue v (γ.orbital i) (e i)) :
    (∀ i, 0 ≤ γ.occupation i * (e i + s)) ∧
    γ.shiftedEnergy v s = ∑' i, ENNReal.ofReal (γ.occupation i * (e i + s)) := by
  have hnonneg (i : ℕ) (hi : γ.occupation i ≠ 0) : 0 ≤ e i + s := by
    have h := hs.nonneg_value (γ.memLp i hi) (he i hi)
    rwa [γ.norm_sq_orbital i hi, mul_one] at h
  constructor
  · intro i
    by_cases hi : γ.occupation i = 0
    · simp [hi]
    · exact mul_nonneg (γ.occupation_nonneg i) (hnonneg i hi)
  · unfold shiftedEnergy
    refine tsum_congr fun i => ?_
    by_cases hi : γ.occupation i = 0
    · simp [hi]
    · have heq : (⨅ a : {a : ℝ // HasClosedFormValue v (γ.orbital i) a},
          ENNReal.ofReal (a.1 + s * ∫ x, ‖γ.orbital i x‖ ^ 2)) = ENNReal.ofReal (e i + s) := by
        rw [γ.norm_sq_orbital i hi, mul_one]
        apply le_antisymm
        · exact iInf_le _ (⟨e i, he i hi⟩ : {a : ℝ // HasClosedFormValue v (γ.orbital i) a})
        · exact le_iInf fun a => by rw [huniq _ (γ.memLp i hi) a.2 (he i hi)]
      rw [heq, ENNReal.ofReal_mul (γ.occupation_nonneg i)]

/-- The extended shifted trace is finite exactly when the original form
trace has a finite value. Its value recovers the original energy by
subtracting `s*N`. -/
theorem hasEnergy_of_shiftedEnergy_ne_top (hs : ValidFormShift 𝕜 v s)
    (huniq : ∀ (f : R3 → 𝕜), MemLp f 2 volume → ∀ {a b : ℝ},
      HasClosedFormValue v f a → HasClosedFormValue v f b → a = b)
    (hT : γ.shiftedEnergy v s ≠ ∞) :
    γ.HasEnergy v ((γ.shiftedEnergy v s).toReal - s * N) := by
  classical
  choose! e he using γ.exists_orbital_energy_of_shiftedEnergy_ne_top hT
  obtain ⟨hn, heq⟩ := γ.shiftedEnergy_eq_sum_of_values hs huniq he
  have hsum : (∑' i, ENNReal.ofReal (γ.occupation i * (e i + s))) ≠ ∞ := heq ▸ hT
  have ha := ENNReal.hasSum_toReal hsum
  simp only [ENNReal.toReal_ofReal (hn _)] at ha
  have hE : HasSum (fun i => γ.occupation i * (e i + s)) (γ.shiftedEnergy v s).toReal := by
    rw [heq, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simpa only [ENNReal.toReal_ofReal (hn _)] using ha
  refine ⟨e, he, ?_⟩
  refine (hE.sub (γ.trace.mul_left s)).congr_fun fun i => ?_
  ring

/-- A finite form energy equals the extended trace shifted by `s*N`.
The nonnegative side condition makes the `ofReal` equality injective even
when the shifted energy is zero. -/
theorem hasEnergy_iff_shiftedEnergy (hs : ValidFormShift 𝕜 v s)
    (huniq : ∀ (f : R3 → 𝕜), MemLp f 2 volume → ∀ {a b : ℝ},
      HasClosedFormValue v f a → HasClosedFormValue v f b → a = b) (E : ℝ) :
    γ.HasEnergy v E ↔ 0 ≤ E + s * N ∧ γ.shiftedEnergy v s = ENNReal.ofReal (E + s * N) := by
  constructor
  · rintro ⟨e, he, hE⟩
    obtain ⟨hn, heq⟩ := γ.shiftedEnergy_eq_sum_of_values hs huniq he
    have hsum : HasSum (fun i => γ.occupation i * (e i + s)) (E + s * N) :=
      (hE.add (γ.trace.mul_left s)).congr_fun fun _ => by ring
    refine ⟨?_, ?_⟩
    · rw [← hsum.tsum_eq]
      exact tsum_nonneg hn
    · rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hn hsum.summable, hsum.tsum_eq]
  · rintro ⟨hn, he⟩
    have htop : γ.shiftedEnergy v s ≠ ∞ := by rw [he]; exact ENNReal.ofReal_ne_top
    have h := γ.hasEnergy_of_shiftedEnergy_ne_top hs huniq htop
    rw [he, ENNReal.toReal_ofReal hn, add_sub_cancel_right] at h
    exact h

/-- The top value is equivalent to failure of a finite form trace, whether
caused by a missing orbital form value or by a divergent series. -/
theorem shiftedEnergy_eq_top_iff (hs : ValidFormShift 𝕜 v s)
    (huniq : ∀ (f : R3 → 𝕜), MemLp f 2 volume → ∀ {a b : ℝ},
      HasClosedFormValue v f a → HasClosedFormValue v f b → a = b) :
    γ.shiftedEnergy v s = ∞ ↔ ¬ ∃ E, γ.HasEnergy v E := by
  constructor
  · intro ht hE
    obtain ⟨E, hE⟩ := hE
    have he := ((γ.hasEnergy_iff_shiftedEnergy hs huniq E).1 hE).2
    exact ENNReal.ofReal_ne_top (he.symm.trans ht)
  · intro h
    by_contra hfinite
    exact h ⟨_, γ.hasEnergy_of_shiftedEnergy_ne_top hs huniq hfinite⟩

/-- If a positively occupied orbital has no form value, the extended trace
is infinite. No lower-bound assumption is needed for this case. -/
theorem shiftedEnergy_eq_top_of_missing_orbital {i : ℕ} (hi : γ.occupation i ≠ 0)
    (h : ¬ ∃ E, HasClosedFormValue v (γ.orbital i) E) : γ.shiftedEnergy v s = ∞ := by
  by_contra hfinite
  exact h (γ.exists_orbital_energy_of_shiftedEnergy_ne_top hfinite i hi)

/-- When the orbital values exist, divergence of the shifted nonnegative
series is equivalent to the extended trace being infinite. -/
theorem shiftedEnergy_eq_top_iff_not_summable (hs : ValidFormShift 𝕜 v s)
    (huniq : ∀ (f : R3 → 𝕜), MemLp f 2 volume → ∀ {a b : ℝ},
      HasClosedFormValue v f a → HasClosedFormValue v f b → a = b)
    {e : ℕ → ℝ} (he : ∀ i, γ.occupation i ≠ 0 → HasClosedFormValue v (γ.orbital i) (e i)) :
    γ.shiftedEnergy v s = ∞ ↔ ¬ Summable (fun i => γ.occupation i * (e i + s)) := by
  obtain ⟨hn, heq⟩ := γ.shiftedEnergy_eq_sum_of_values hs huniq he
  rw [heq]
  constructor
  · intro ht hsum
    exact hsum.tsum_ofReal_ne_top ht
  · intro hsum
    by_contra ht
    apply hsum
    simpa only [ENNReal.toReal_ofReal (hn _)] using ENNReal.summable_toReal ht

end DensityMatrix

/-- Real form trace equivalence with the uniqueness premise discharged by
the real form completion. -/
theorem hasEnergy_iff_shiftedEnergy_real {N : ℝ} (γ : DensityMatrix ℝ N) {v : R3 → ℝ}
    {s E : ℝ} (hv : InClosableClass ℝ v) (hs : ValidFormShift ℝ v s) :
    γ.HasEnergy v E ↔ 0 ≤ E + s * N ∧ γ.shiftedEnergy v s = ENNReal.ofReal (E + s * N) :=
  γ.hasEnergy_iff_shiftedEnergy hs (fun _ hf => closedFormValue_unique_real hv hf) E

/-- Complex form trace equivalence with the uniqueness premise discharged by
the two real form components. -/
theorem hasEnergy_iff_shiftedEnergy_complex {N : ℝ} (γ : DensityMatrix ℂ N) {v : R3 → ℝ}
    {s E : ℝ} (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s) :
    γ.HasEnergy v E ↔ 0 ≤ E + s * N ∧ γ.shiftedEnergy v s = ENNReal.ofReal (E + s * N) :=
  γ.hasEnergy_iff_shiftedEnergy hs (fun _ hf => closedFormValue_unique_complex hv hf) E

end MolecularGround.Fractional
