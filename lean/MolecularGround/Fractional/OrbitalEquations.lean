module

public import MolecularGround.Fractional.FiniteRankChanges
public import MolecularGround.Fractional.ZeroGauge

/-!
# Occupied orbitals of the supported form

The Hilbert-space occupation tests act on the square-root-dominated
Sobolev domain. The filled-block rotation preserves the density and
kinetic energy of the actual least-kinetic matrix.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

public section

namespace MolecularGround.Fractional

/-- A rotation of the orbitals with occupation two. -/
def DensityMatrix.IsRotation {N : ℝ} (γ γ' : DensityMatrix ℝ N) (F : Finset ℕ) : Prop :=
  (∀ i, i ∈ F ↔ γ.occupation i = 2) ∧ γ'.occupation = γ.occupation ∧
    (∀ i ∉ F, γ'.orbital i = γ.orbital i) ∧
    ∃ U : Matrix F F ℝ, U * U.transpose = 1 ∧
      ∀ i : F, γ'.orbital i = ∑ j : F, U i j • γ.orbital j

variable {N : ℝ} {ρ : R3 → ℝ} {γ γ' : DensityMatrix ℝ N} {F : Finset ℕ}

namespace DensityMatrix.IsRotation

lemma orbital_eq (h : γ.IsRotation γ' F) :
    ∃ U : Matrix F F ℝ, U * U.transpose = 1 ∧ γ'.orbital = rotate F U γ.orbital := by
  obtain ⟨-, -, h1, U, hU, h2⟩ := h
  refine ⟨U, hU, funext fun i => ?_⟩
  by_cases hi : i ∈ F
  · rw [h2 ⟨i, hi⟩, rotate_mem ⟨i, hi⟩]
  · rw [h1 i hi, rotate_notMem hi]

/-- A rotation keeps the density. -/
lemma hasDensity (h : γ.IsRotation γ' F) (hρ : γ.HasDensity ρ) : γ'.HasDensity ρ := by
  obtain ⟨U, hU, hφ⟩ := h.orbital_eq
  filter_upwards [hρ] with x hx
  rw [h.2.1, hφ]
  refine hasSum_congr_of_eq_two (F := F) (fun i hi => (h.1 i).1 hi) ?_
    (fun i hi => by rw [rotate_notMem hi]) hx
  have h1 := sum_sq_rotate (φ := γ.orbital) hU (LinearMap.proj x)
  simpa only [Real.norm_eq_abs, sq_abs, LinearMap.proj_apply] using h1

/-- A rotation keeps the kinetic energy. -/
lemma exists_gradient (h : γ.IsRotation γ' F) {T : ℝ} (hT : γ.HasKineticEnergy T) :
    ∃ g : ℕ → Fin 3 → R3 → ℝ,
      (∀ i, γ'.occupation i ≠ 0 → HasH1Gradient (γ'.orbital i) (g i)) ∧
      HasSum (fun i => γ'.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T := by
  obtain ⟨U, hU, hφ⟩ := h.orbital_eq
  obtain ⟨g, hg, hT⟩ := hT
  have hF : ∀ i ∈ F, γ.occupation i ≠ 0 := fun i hi => by rw [(h.1 i).1 hi]; exact two_ne_zero
  have hg' : ∀ i, γ.occupation i ≠ 0 →
      HasH1Gradient (rotate F U γ.orbital i) (rotate F U g i) := fun i hi => by
    by_cases hiF : i ∈ F
    · have h1 := HasH1Gradient.sum (Finset.univ (α := F)) fun j _ =>
        (hg j (hF j j.2)).const_smul (U ⟨i, hiF⟩ j)
      rw [rotate_mem ⟨i, hiF⟩, rotate_mem ⟨i, hiF⟩]
      convert h1 using 1
      · ext x
        simp
      · ext a x
        simp
    · rw [rotate_notMem hiF, rotate_notMem hiF]
      exact hg i hi
  refine ⟨rotate F U g, fun i hi => ?_, ?_⟩
  · rw [hφ]
    exact hg' i (h.2.1 ▸ hi)
  rw [h.2.1]
  refine hasSum_congr_of_eq_two (F := F) (fun i hi => (h.1 i).1 hi) ?_
    (fun i hi => by rw [rotate_notMem hi]) hT
  have hi : ∀ {φ : R3 → ℝ} {dφ : Fin 3 → R3 → ℝ}, HasH1Gradient φ dφ →
      Integrable fun x => ∑ a, ‖dφ a x‖ ^ 2 := fun hd =>
    integrable_finsetSum _ fun a _ => (hd.memLp_gradient a).integrable_norm_pow two_ne_zero
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← integral_finsetSum _ fun i hiF => hi (hg' i (hF i hiF)),
    ← integral_finsetSum _ fun i hiF => hi (hg i (hF i hiF))]
  congr 2
  ext x
  rw [Finset.sum_comm, Finset.sum_comm (s := F)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := sum_sq_rotate (φ := g) hU
    ((LinearMap.proj x : (R3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ (LinearMap.proj a : (Fin 3 → R3 → ℝ) →ₗ[ℝ] _))
  simpa only [Real.norm_eq_abs, sq_abs, LinearMap.comp_apply, LinearMap.proj_apply] using h1

end DensityMatrix.IsRotation

/-- The occupied orbitals solve the diagonalized supporting form at zero gauge. -/
structure SolvesZeroGaugeEquations {N : ℝ} (ρ : R3 → ℝ) (γ : DensityMatrix ℝ N)
    (T : ℝ) (q : (R3 → ℝ) →ₗ[ℝ] (R3 → ℝ) →ₗ[ℝ] ℝ)
    (F : Finset ℕ) (ε : ℕ → ℝ) : Prop where
  least : γ.IsLeastKinetic ρ T
  filled : ∀ i, i ∈ F ↔ γ.occupation i = 2
  domain : ∀ i, γ.occupation i ≠ 0 → γ.orbital i ∈ rootDomain ρ
  energy : ∀ i, γ.occupation i ≠ 0 → ε i ≤ 0 ∧ (i ∉ F → ε i = 0)
  equation : ∀ i, γ.occupation i ≠ 0 → ∀ a ∈ rootDomain ρ,
    q a (γ.orbital i) = ε i * ∫ x, a x * γ.orbital i x
  lower : ∀ a ∈ rootDomain ρ, ∑ i ∈ F, ε i * (∫ x, a x * γ.orbital i x) ^ 2 ≤ q a a

/-- Rotate the common filled space and derive the zero-gauge equations for the
original least-kinetic problem. -/
theorem exists_zeroGaugeOrbitals {N T : ℝ} {ρ : R3 → ℝ} {γ : DensityMatrix ℝ N}
    {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ} {q : (R3 → ℝ) →ₗ[ℝ] (R3 → ℝ) →ₗ[ℝ] ℝ}
    (hN : 0 < N) (support : SupportsKineticEnergy ρ γ T ℓ)
    (hq : IsSupportedEnergyForm ρ γ ℓ q) :
    ∃ (X : DensityMatrix ℝ N) (F : Finset ℕ) (ε : ℕ → ℝ),
      SolvesZeroGaugeEquations ρ X T q F ε := by
  classical
  let D := rootDomain ρ
  have hL (a : D) : MemLp (a : R3 → ℝ) 2 volume := a.2.1.elim fun _ h => h.memLp
  have hφ (i : ℕ) (hi : γ.occupation i ≠ 0) : γ.orbital i ∈ D := by
    obtain ⟨g, hg, _⟩ := support.least.2.1
    refine ⟨⟨g i, hg i hi⟩, (γ.occupation i)⁻¹, ?_⟩
    have h0 : 0 < γ.occupation i := (γ.occupation_nonneg i).lt_of_ne' hi
    filter_upwards [support.least.1] with x hx
    rw [le_inv_mul_iff₀ h0]
    have h1 := le_hasSum hx i fun j _ => mul_nonneg (γ.occupation_nonneg j) (sq_nonneg _)
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  have hfin : {i | γ.occupation i = 2}.Finite :=
    (γ.trace.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds two_pos)).subset
      fun i (hi : _ = _) => by simp [hi]
  let F := hfin.toFinset
  have hF : ∀ i, i ∈ F ↔ γ.occupation i = 2 := fun i => hfin.mem_toFinset
  let J : D →ₗ[ℝ] Lp ℝ 2 (volume : Measure R3) :=
    { toFun a := (hL a).toLp
      map_add' a b := MemLp.toLp_add (hL a) (hL b)
      map_smul' c a := MemLp.toLp_const_smul c (hL a) }
  have hJ (a : D) {f : R3 → ℝ} (hf : MemLp f 2 volume) :
      ⟪J a, hf.toLp f⟫_ℝ = ∫ x, (a : R3 → ℝ) x * f x :=
    (inner_eq_integral_of_ae (hL a).coeFn_toLp hf.coeFn_toLp).trans
      (by simp only [Real.inner_apply])
  have hJJ (a b : D) : ⟪J a, J b⟫_ℝ = ∫ x, (a : R3 → ℝ) x * (b : R3 → ℝ) x :=
    hJ a (hL b)
  let φ : ℕ → D := fun i => if hi : γ.occupation i ≠ 0 then ⟨γ.orbital i, hφ i hi⟩ else 0
  have hφγ (i : ℕ) (hi : γ.occupation i ≠ 0) : (φ i : R3 → ℝ) = γ.orbital i := by
    simp only [φ, dite_eq_left hi]
  let qD := q.domRestrict₁₂ D D
  have hfree : MinimizesFiniteRank J φ γ.occupation qD := by
    intro m a b hcap
    refine hq.minimal m (fun k => a k) (fun k => b k) (fun k => ⟨(a k).2, (b k).2⟩)
      fun f hf => ?_
    have h1 := hcap (hf.toLp f)
    rw [← real_inner_self_eq_norm_sq,
      inner_eq_integral_of_ae (𝕜 := ℝ) hf.coeFn_toLp hf.coeFn_toLp] at h1
    simp only [hJ, Real.inner_apply, ← sq] at h1
    convert h1 using 4 with i
    by_cases hi : γ.occupation i = 0
    · simp [hi]
    · rw [hφγ i hi]
  have h : IsFiniteRankMinimizer J φ γ.occupation F qD :=
    { nonneg := γ.occupation_nonneg
      le_two := γ.occupation_le_two
      summable := γ.trace.summable
      mem_iff := hF
      orthonormal i j hi hj := by
        rw [hJJ, hφγ i hi, hφγ j hj, ← γ.orthonormal i j hi hj]
        simp only [Real.inner_apply]
      symm a b := hq.symmetric a a.2 b b.2
      minimal m a b _ hadm := hfree m a b hadm }
  obtain ⟨U, hU, hd⟩ := h.exists_diagonal
  have h' := h.rotated hU
  have hne : ∃ i, γ.occupation i ≠ 0 := by
    by_contra! hz
    have hzero := γ.trace.unique (hasSum_zero.congr_fun hz)
    exact hN.ne' hzero
  obtain ⟨hε, heq, hle⟩ := zeroGauge_equations h' (hfree.rotate h hU) hne hd
  let φ' := rotate F U φ
  have hval (i : ℕ) (hi : γ.occupation i ≠ 0) :
      (φ' i : R3 → ℝ) = rotate F U γ.orbital i := by
    simp only [φ']
    by_cases hiF : i ∈ F
    · rw [rotate_mem ⟨i, hiF⟩, rotate_mem ⟨i, hiF⟩]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hφγ j (h.ne_zero j.2)]
    · rw [rotate_notMem hiF, rotate_notMem hiF, hφγ i hi]
  let X : DensityMatrix ℝ N :=
    { orbital := rotate F U γ.orbital
      occupation := γ.occupation
      memLp i hi := hval i hi ▸ hL (φ' i)
      orthonormal i j hi hj := by
        rw [← h'.orthonormal i j hi hj, hJJ, hval i hi, hval j hj]
        simp only [Real.inner_apply]
      occupation_nonneg := γ.occupation_nonneg
      occupation_le_two := γ.occupation_le_two
      trace := γ.trace }
  have hrot : γ.IsRotation X F :=
    ⟨hF, rfl, fun i hi => rotate_notMem hi, U, hU, fun i => rotate_mem i⟩
  obtain ⟨g, hg, hT⟩ := hrot.exists_gradient support.least.2.1
  refine ⟨X, F, fun i => qD (φ' i) (φ' i),
    ⟨hrot.hasDensity support.least.1, ⟨g, hg, hT⟩, support.least.2.2⟩,
    hF, ?_, hε, ?_, ?_⟩
  · intro i hi
    change rotate F U γ.orbital i ∈ D
    rw [← hval i hi]
    exact (φ' i).2
  · intro i hi a ha
    change q a (rotate F U γ.orbital i) = _ * ∫ x, a x * rotate F U γ.orbital i x
    rw [← hval i hi]
    exact (heq i hi ⟨a, ha⟩).trans (by rw [hJJ])
  · intro a ha
    have h1 := hle ⟨a, ha⟩
    rw [Finset.sum_congr rfl fun i hi => by rw [hJJ, hval i (h.ne_zero hi)]] at h1
    exact h1

end MolecularGround.Fractional
