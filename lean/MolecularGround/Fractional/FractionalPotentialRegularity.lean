module

public import MolecularGround.Fractional.LowestOrbitalSign
public import MolecularGround.Fractional.InverseStatements
public import MolecularGround.Fractional.UnfilledFunctional
public import MolecularGround.Statements.Potential
public import MolecularGround.Analysis.OrbitalSeries
public import MolecularGround.Analysis.LocalRepresentatives
public import MolecularGround.Analysis.SecondDerivatives
public import MolecularGround.Analysis.SmoothSolutions
public import MolecularGround.Analysis.UnitRegular

/-! Real-trace inputs and potential recovery for the regularity argument. -/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- In the zero Fermi gauge only the finitely many completely filled
directions can carry a nonzero energy. -/
def occupiedEnergyOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : Finset ℕ) (ε : ℕ → ℝ) (e : ℕ → H) : H →L[ℝ] H :=
  ∑ i ∈ F, ε i • (innerSL ℝ (e i)).smulRight (e i)

theorem inner_occupiedEnergyOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : Finset ℕ) (ε : ℕ → ℝ) (e : ℕ → H) (y z : H) :
    ⟪occupiedEnergyOperator F ε e y, z⟫_ℝ =
      ∑ i ∈ F, ε i * (⟪e i, y⟫_ℝ * ⟪e i, z⟫_ℝ) := by
  simp [occupiedEnergyOperator, sum_inner, smul_smul, real_inner_smul_left, mul_assoc]

namespace SolvesLocalPotentialEquations

variable {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
  {F : Finset ℕ} {ε : ℕ → ℝ} {g : ℕ → Fin 3 → R3 → ℝ}

/-- A nonzero occupied coordinate of the normalized factor is bounded away
from zero almost everywhere on each ball. This uses the actual lowest
orbital of the real-trace equations. -/
theorem exists_normalized_coordinate_lower
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x) (hN : 0 < N)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C)
    {e : ℕ → H} {U : R3 → H}
    (hcoord : ∀ᵐ x, ∀ i, ⟪e i, U x⟫_ℝ = √(X.occupation i) * X.orbital i x) :
    ∃ i, X.occupation i ≠ 0 ∧
      ∀ R, ∃ m > 0, ∀ᵐ x, ‖x‖ < R →
        m ≤ |⟪e i, (√(ρ x))⁻¹ • U x⟫_ℝ| := by
  obtain ⟨i, c, hi, _, _, hc, hsign, hlo⟩ := h.exists_positive_signed_lowest hρ hN hvb
  refine ⟨i, hi, fun R => ?_⟩
  obtain ⟨m, hm, hball⟩ := hlo R
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    hρ.sqrt.continuousOn
  have hn : 0 < √(X.occupation i) :=
    Real.sqrt_pos.2 ((X.occupation_nonneg i).lt_of_ne' hi)
  refine ⟨√(X.occupation i) * m / (|C| + 1), by positivity, ?_⟩
  filter_upwards [hball, hcoord, hsign] with x hx hcx hs hxR
  have hroot : 0 < √(ρ x) := Real.sqrt_pos.2 (hp x)
  have hbound := hC x (by simpa [mem_closedBall, dist_zero_right] using hxR.le)
  rw [Real.norm_of_nonneg hroot.le] at hbound
  have heq : √(ρ x) * |⟪e i, (√(ρ x))⁻¹ • U x⟫_ℝ| =
      √(X.occupation i) * |X.orbital i x| := by
    rw [real_inner_smul_right, hcx i, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hroot),
      abs_of_pos hn, mul_inv_cancel_left₀ hroot.ne']
  rw [div_le_iff₀ (by positivity : 0 < |C| + 1)]
  calc
    √(X.occupation i) * m ≤ √(X.occupation i) * |X.orbital i x| :=
      mul_le_mul_of_nonneg_left (by simpa only [hs, Real.norm_eq_abs] using hx hxR) hn.le
    _ = _ := heq.symm
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) (abs_nonneg _)

end SolvesLocalPotentialEquations


private theorem occupiedEnergyOperator_symm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : Finset ℕ) (ε : ℕ → ℝ) (e : ℕ → H) (y z : H) :
    ⟪occupiedEnergyOperator F ε e y, z⟫_ℝ = ⟪y, occupiedEnergyOperator F ε e z⟫_ℝ := by
  rw [real_inner_comm (occupiedEnergyOperator F ε e z) y, inner_occupiedEnergyOperator, inner_occupiedEnergyOperator]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem inner_occupiedEnergyOperator_coordinate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : ℕ → Prop} [DecidablePred P] {F : Finset ℕ} {ε : ℕ → ℝ} {e : ℕ → H}
    (he : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j ∧ P i then 1 else 0)
    {i : ℕ} (hi : P i) (hF : i ∉ F → ε i = 0) (y : H) :
    ⟪e i, occupiedEnergyOperator F ε e y⟫_ℝ = ε i * ⟪e i, y⟫_ℝ := by
  rw [real_inner_comm (occupiedEnergyOperator F ε e y) (e i), inner_occupiedEnergyOperator]
  simp only [he]
  by_cases hii : i ∈ F
  · rw [Finset.sum_eq_single_of_mem i hii]
    · simp [hi]
    · intro j hj hji
      simp [hji]
  · rw [Finset.sum_eq_zero (fun j hj => by simp [show j ≠ i from fun h => hii (h ▸ hj)]), hF hii,
      zero_mul]

/-- The orbital factor and its weak derivatives with their spectral coordinates
at a real trace. -/
structure RealTraceOrbitalFactor {N T : ℝ} {ρ : R3 → ℝ} {X : DensityMatrix ℝ N}
    (g : ℕ → Fin 3 → R3 → ℝ) (e : ℕ → OrbitalFactorSpace) (U : R3 → OrbitalFactorSpace)
    (G : Fin 3 → R3 → OrbitalFactorSpace) : Prop where
  factor : IsFactor U G ρ T
  orthonormal : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j ∧ X.occupation i ≠ 0 then 1 else 0
  coordinates : ∀ᵐ x, ∀ i, ⟪e i, U x⟫_ℝ = √(X.occupation i) * X.orbital i x ∧
    ∀ a, ⟪e i, G a x⟫_ℝ = √(X.occupation i) * g i a x
  valueSeries : IsSeries e U
  gradientSeries : ∀ a, IsSeries e (G a)

namespace SolvesLocalPotentialEquations

variable {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
  {F : Finset ℕ} {ε : ℕ → ℝ} {g : ℕ → Fin 3 → R3 → ℝ}

theorem exists_realTraceOrbitalFactor (h : SolvesLocalPotentialEquations ρ v X T g F ε) :
    ∃ (e : ℕ → OrbitalFactorSpace) (U : R3 → OrbitalFactorSpace)
      (G : Fin 3 → R3 → OrbitalFactorSpace), RealTraceOrbitalFactor (T := T) (ρ := ρ) (X := X) g e U G := by
  classical
  obtain ⟨e, U, G, hf, he, hc, _, _⟩ :=
    X.exists_factor_of_gradient h.least.1 h.gradient h.kinetic
  have hn := fun i => Real.sq_sqrt (X.occupation_nonneg i)
  refine ⟨e, U, G, hf, he, hc, ?_, fun a => hf.isSeries_gradient
    (P := fun i => X.occupation i ≠ 0) he ?_ a⟩
  · filter_upwards [hc, h.least.1, hf.density] with x h1 h2 h3
    simpa only [(h1 _).1, h3, mul_pow, hn, Real.norm_eq_abs, sq_abs] using h2
  · refine h.kinetic.congr_fun fun i => ?_
    rw [mul_left_comm, ← integral_const_mul (X.occupation i)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hc] with x h1
    simp only [(h1 i).2, mul_pow, hn, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

private theorem locallyBounded_factor {U : R3 → OrbitalFactorSpace}
    {G : Fin 3 → R3 → OrbitalFactorSpace} (hU : HasH1Gradient U G)
    (hUρ : ∀ᵐ x, ‖U x‖ ^ 2 = ρ x) (hρ : Continuous ρ) :
    LocallyMemLp univ U ∞ := by
  intro K _ hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hρ.continuousOn
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  refine MemLp.of_bound hU.memLp.aestronglyMeasurable.restrict √C
    ((ae_restrict_iff' hK.measurableSet).2 (hUρ.mono fun x hx hxK => ?_))
  exact Real.le_sqrt_of_sq_le (hx.trans_le ((le_abs_self _).trans (hC x hxK)))

/-- Summing the occupied weak equations yields the Hilbert-valued weak
equation with the finite-rank zero-gauge operator. -/
theorem vectorEquation (h : SolvesLocalPotentialEquations ρ v X T g F ε) (hρ : Continuous ρ)
    {e : ℕ → OrbitalFactorSpace} {U w : R3 → OrbitalFactorSpace}
    {G dw : Fin 3 → R3 → OrbitalFactorSpace}
    (hU : RealTraceOrbitalFactor (T := T) (ρ := ρ) (X := X) g e U G)
    (hw : IsLocalH1 univ w dw) (hc : HasCompactSupport w) :
    1 / 2 * (∫ x, ∑ a, ⟪dw a x, G a x⟫_ℝ) + ∫ x, v x * ⟪w x, U x⟫_ℝ =
      ∫ x, ⟪w x, occupiedEnergyOperator F ε e (U x)⟫_ℝ := by
  classical
  set D := occupiedEnergyOperator F ε e
  have hG := hU.factor.gradient
  have hwH := hw.hasH1Gradient hc
  have hv0 := hU.orthonormal
  have hUb := locallyBounded_factor hG hU.factor.density hρ
  have h2 : ∀ {f g : R3 → OrbitalFactorSpace}, MemLp f 2 volume → MemLp g 2 volume →
      Integrable fun x => (1 : ℝ) * (‖f x‖ * ‖g x‖) := fun hf hg => by
    simp only [one_mul]
    exact hf.norm.integrable_mul hg.norm
  have s1 : ∀ a, HasSum (fun i => ∫ x, ⟪e i, dw a x⟫_ℝ * ⟪e i, G a x⟫_ℝ)
      (∫ x, ⟪dw a x, G a x⟫_ℝ) := fun a => by
    simpa only [one_mul] using hasSum_integral_mul_inner hv0 (hU.gradientSeries a)
      (k := fun _ => 1) aestronglyMeasurable_const (hG.memLp_gradient a).aestronglyMeasurable
      (hwH.memLp_gradient a).aestronglyMeasurable (h2 (hwH.memLp_gradient a) (hG.memLp_gradient a))
  have s2 : HasSum (fun i => ∫ x, v x * (⟪e i, w x⟫_ℝ * ⟪e i, U x⟫_ℝ))
      (∫ x, v x * ⟪w x, U x⟫_ℝ) := by
    refine hasSum_integral_mul_inner hv0 hU.valueSeries h.locallyIntegrable.aestronglyMeasurable
      hG.memLp.aestronglyMeasurable hwH.memLp.aestronglyMeasurable ?_
    refine ((LocallyMemLp.of_locallyIntegrable h.locallyIntegrable).bilin (r := 1)
      (ContinuousLinearMap.mul ℝ ℝ) (hw.bounded.norm.bilin (r := ∞) (ContinuousLinearMap.mul ℝ ℝ)
        hUb.norm)).integrable_of_eq_zero hc.isCompact (ae_of_all _ fun x hx => ?_)
    simp [image_eq_zero_of_notMem_tsupport hx]
  have s3 : HasSum (fun i => ∫ x, ⟪e i, D (w x)⟫_ℝ * ⟪e i, U x⟫_ℝ) (∫ x, ⟪w x, D (U x)⟫_ℝ) := by
    have := hasSum_integral_mul_inner hv0 hU.valueSeries (Z := fun x => D (w x))
      (k := fun _ => 1) aestronglyMeasurable_const hG.memLp.aestronglyMeasurable
      (D.comp_memLp' hwH.memLp).aestronglyMeasurable (h2 (D.comp_memLp' hwH.memLp) hG.memLp)
    simpa only [one_mul, D, occupiedEnergyOperator_symm] using this
  have hi : ∀ i a, Integrable fun x => ⟪e i, dw a x⟫_ℝ * ⟪e i, G a x⟫_ℝ := fun i a =>
    ((hwH.memLp_gradient a).const_inner (e i)).integrable_mul ((hG.memLp_gradient a).const_inner (e i))
  rw [integral_finsetSum _ fun a _ => integrable_inner_of_memLp (hwH.memLp_gradient a)
    (hG.memLp_gradient a)]
  refine HasSum.unique (((hasSum_sum fun a (_ : a ∈ Finset.univ) => s1 a).mul_left (1 / 2)).add s2)
    (s3.congr_fun fun i => ?_)
  by_cases h0 : X.occupation i = 0
  · have : e i = 0 := by
      have := hv0 i i
      rwa [ite_eq_right (by simp [h0]), inner_self_eq_zero] at this
    simp [this]
  · have hc' := hc.comp_left (map_zero (innerSL ℝ (e i)))
    have ht := hw.clm (innerSL ℝ (e i))
    have h3 := h.equation i h0 _ _ (ht.memLp_top hc') hc' (ht.hasH1Gradient hc')
    have h4 := congrArg (√(X.occupation i) * ·) h3
    simp only [mul_add, innerSL_apply_apply] at h4
    rw [← integral_finsetSum _ fun a _ => hi i a, eq_comm]
    simp only [D, inner_occupiedEnergyOperator_coordinate hv0 h0 (h.energy i h0).2]
    have t1 : ∫ x, ∑ a, ⟪e i, dw a x⟫_ℝ * ⟪e i, G a x⟫_ℝ =
        √(X.occupation i) * ∫ x, ∑ a, ⟪e i, dw a x⟫_ℝ * g i a x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hU.coordinates.mono fun x hx => ?_)
      simp only [(hx i).2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have t2 : ∫ x, v x * (⟪e i, w x⟫_ℝ * ⟪e i, U x⟫_ℝ) =
        √(X.occupation i) * ∫ x, v x * (⟪e i, w x⟫_ℝ * X.orbital i x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hU.coordinates.mono fun x hx => ?_)
      simp only [(hx i).1]
      ring
    have t3 : ∫ x, ε i * ⟪e i, w x⟫_ℝ * ⟪e i, U x⟫_ℝ =
        √(X.occupation i) * (ε i * ∫ x, ⟪e i, w x⟫_ℝ * X.orbital i x) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (hU.coordinates.mono fun x hx => ?_)
      simp only [(hx i).1]
      ring
    rw [t1, t2, t3, ← h4]
    ring


/-- The scalar potential formula follows from radial tests of the weak
Hilbert equation, using only local integrability of the density Laplacian. -/
theorem formula_vector (h : SolvesLocalPotentialEquations ρ v X T g F ε) (hρ : Continuous ρ)
    {l : R3 → ℝ} (hl : IsWeakLaplacian ρ l)
    {e : ℕ → OrbitalFactorSpace} {U : R3 → OrbitalFactorSpace}
    {G : Fin 3 → R3 → OrbitalFactorSpace}
    (hU : RealTraceOrbitalFactor (T := T) (ρ := ρ) (X := X) g e U G) :
    ∀ᵐ x, v x * ρ x = l x / 4 - (1 / 2) * ∑ a, ‖G a x‖ ^ 2 +
      ⟪occupiedEnergyOperator F ε e (U x), U x⟫_ℝ := by
  let D := occupiedEnergyOperator F ε e
  let K : R3 → ℝ := fun x => (1 / 2) * ∑ a, ‖G a x‖ ^ 2
  let W : R3 → ℝ := fun x => ⟪D (U x), U x⟫_ℝ
  have hG := hU.factor.gradient
  have hUL : IsLocalH1 univ U G :=
    .of_hasH1Gradient hG (locallyBounded_factor hG hU.factor.density hρ)
  have iK : Integrable K :=
    (integrable_finsetSum Finset.univ
      (fun a _ => (hG.memLp_gradient a).integrable_norm_pow two_ne_zero)).const_mul _
  have iW : Integrable W := integrable_inner_of_memLp (D.comp_memLp' hG.memLp) hG.memLp
  have hL : LocallyIntegrable (fun x => l x / 4) volume := by
    have h : (fun x => l x / 4) = (4 : ℝ)⁻¹ • l := by
      funext x
      exact div_eq_inv_mul _ _
    rw [h]
    exact hl.locallyIntegrable.smul _
  have hB : LocallyIntegrable (fun x => l x / 4 - K x + W x) volume :=
    (hL.sub iK.locallyIntegrable).add iW.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq (h.locallyIntegrable.mul_continuous hρ) hB
    fun η hη₁ hη₂ => ?_
  let hη : IsTest η := ⟨hη₁, hη₂⟩
  have hηtop := hη₁.continuous.memLp_top_of_hasCompactSupport hη₂ volume
  have hw := (IsLocalH1.of_contDiff (Ω := univ) hη₁).smul isOpen_univ hUL
  have hwc : HasCompactSupport (fun x => η x • U x) := hη₂.smul_right
  have hvec := h.vectorEquation hρ hU hw hwc
  have hweak := hl.integral_gradient_eq_of_bounded hρ hG hU.factor.density hη.hasH1Gradient hηtop hη₂
  have htest (f : R3 → ℝ) (hf : LocallyIntegrable f volume) :
      Integrable (fun x => η x * f x) := by
    simpa only [mul_comm] using integrable_mul_of_bounded hf hηtop hη₂
  have hi (a : Fin 3) : Integrable (fun x => η x * ‖G a x‖ ^ 2) :=
    htest _ ((hG.memLp_gradient a).integrable_norm_pow two_ne_zero).locallyIntegrable
  have hj (a : Fin 3) : Integrable (fun x => partialDeriv a η x * ⟪G a x, U x⟫_ℝ) := by
    have hηa := hη.partialDeriv a
    simpa only [mul_comm] using integrable_mul_of_bounded
      (integrable_inner_of_memLp (hG.memLp_gradient a) hG.memLp).locallyIntegrable
      (hηa.smooth.continuous.memLp_top_of_hasCompactSupport hηa.compact volume) hηa.compact
  have hkin : (∫ x, ∑ a, ⟪η x • G a x + partialDeriv a η x • U x, G a x⟫_ℝ) =
      2 * (∫ x, η x * K x) - 1 / 2 * (∫ x, η x * l x) := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      fun x a => real_inner_comm (G a x) (U x), Finset.sum_add_distrib]
    rw [integral_add (integrable_finsetSum _ fun a _ => hi a)
      (integrable_finsetSum _ fun a _ => hj a), integral_finsetSum _ (fun a _ => hj a), hweak]
    have hKη : (∫ x, ∑ a, η x * ‖G a x‖ ^ 2) = 2 * ∫ x, η x * K x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [K, ← Finset.mul_sum]; ring)
    rw [hKη]
    ring
  rw [hkin] at hvec
  have hpot : (∫ x, v x * ⟪η x • U x, U x⟫_ℝ) = ∫ x, η x * (v x * ρ x) :=
    integral_congr_ae (hU.factor.density.mono fun x hx => by
      dsimp only
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hx]; ring)
  have henergy : (∫ x, ⟪η x • U x, D (U x)⟫_ℝ) = ∫ x, η x * W x :=
    integral_congr_ae (ae_of_all _ fun x => by
      change ⟪η x • U x, D (U x)⟫_ℝ = η x * ⟪D (U x), U x⟫_ℝ
      rw [real_inner_smul_left, real_inner_comm (D (U x)) (U x)])
  change _ + (∫ x, v x * ⟪η x • U x, U x⟫_ℝ) =
    ∫ x, ⟪η x • U x, D (U x)⟫_ℝ at hvec
  rw [hpot, henergy] at hvec
  have iL := htest l hl.locallyIntegrable
  have iηK := htest K iK.locallyIntegrable
  have iηW := htest W iW.locallyIntegrable
  have hparts : (fun x => η x * (l x / 4 - K x + W x)) =
      fun x => (1 / 4 : ℝ) * (η x * l x) - η x * K x + η x * W x := by
    funext x
    ring
  change (∫ x, η x * (v x * ρ x)) = ∫ x, η x * (l x / 4 - K x + W x)
  have iLK : Integrable (fun x => (1 / 4 : ℝ) * (η x * l x) - η x * K x) :=
    (iL.const_mul (1 / 4)).sub iηK
  rw [hparts, integral_add iLK iηW, integral_sub (iL.const_mul (1 / 4)) iηK, integral_const_mul]
  linarith


/-- The actual real-trace equations have a normalized unit solution with a
ballwise nonvanishing occupied coordinate and the signed potential formula. -/
theorem exists_unitSolution (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    {mol : Molecule} (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x) (hN : 0 < N)
    {ds : Fin 3 → R3 → ℝ} {l : R3 → ℝ} (hds : HasH1Gradient (fun x => √(ρ x)) ds)
    (hl : IsWeakLaplacian ρ l)
    (hlb : IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ x)) :
    ∃ (e : ℕ → OrbitalFactorSpace) (u : R3 → OrbitalFactorSpace)
      (du : Fin 3 → R3 → OrbitalFactorSpace),
      IsUnitSolution ρ (occupiedEnergyOperator F ε e) u du ∧
      (∀ᵐ x, v x * ρ x = l x / 4 -
        1 / 2 * (ρ x * ∑ a, ‖du a x‖ ^ 2 + ∑ a, ds a x ^ 2) +
        ρ x * ⟪occupiedEnergyOperator F ε e (u x), u x⟫_ℝ) ∧
      (∀ i, ‖e i‖ ≤ 1) ∧
      (∀ᵐ x, ∀ i, √(ρ x) * ⟪e i, u x⟫_ℝ = √(X.occupation i) * X.orbital i x) ∧
      ∃ i, X.occupation i ≠ 0 ∧ ∀ R, ∃ m > 0, ∀ᵐ x, ‖x‖ < R → m ≤ |⟪e i, u x⟫_ℝ| := by
  classical
  obtain ⟨e, U, G, hU⟩ := h.exists_realTraceOrbitalFactor
  let D := occupiedEnergyOperator F ε e
  have hS (x : R3) : 0 < √(ρ x) := Real.sqrt_pos.2 (hp x)
  have hsq (x : R3) : ρ x = √(ρ x) ^ 2 := (Real.sq_sqrt (hp x).le).symm
  have hUs : ∀ᵐ x, ‖U x‖ = √(ρ x) := hU.factor.density.mono fun x hx => by
    rw [← hx, Real.sqrt_sq (norm_nonneg _)]
  have hf := h.formula_vector hρ hl hU
  have hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C := by
    intro K hK
    obtain ⟨C, hC⟩ := hlb K hK
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hρ.inv₀ fun x => (hp x).ne').continuousOn
    refine ⟨|C| / 4 * |B|, ?_⟩
    filter_upwards [hf, hC] with x hx hxC hxK
    have hpot : 0 ≤ mol.potential x :=
      Finset.sum_nonneg fun a _ => div_nonneg (mol.charge_pos a).le dist_nonneg
    have hlC : l x ≤ |C| := by
      linarith [(le_abs_self _).trans ((hxC hxK).trans (le_abs_self C)), mul_nonneg hpot (hp x).le]
    have he : ⟪D (U x), U x⟫_ℝ ≤ 0 := by
      rw [inner_occupiedEnergyOperator]
      exact Finset.sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg
        ((h.energy i (by rw [(h.filled i).1 hi]; norm_num)).1) (mul_self_nonneg _)
    have hv : v x * ρ x ≤ |C| / 4 := by
      nlinarith [Finset.sum_nonneg (s := Finset.univ) fun a _ => sq_nonneg ‖G a x‖]
    have hi : (ρ x)⁻¹ ≤ |B| := by
      have hh := (hB x hxK).trans (le_abs_self B)
      rwa [Pi.inv_apply, Real.norm_of_nonneg (inv_nonneg.2 (hp x).le)] at hh
    calc
      v x ≤ (|C| / 4) / ρ x := (le_div_iff₀ (hp x)).2 hv
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hi (by positivity)
  obtain ⟨du, hunit, hGu⟩ := isUnitSolution_of_equation
    (.of_hasH1Gradient hds (.of_continuousOn hρ.sqrt.continuousOn))
    hρ.sqrt hS hsq hl (fun K hK => hl.memLp_indicator hρ hlb hK)
    hU.factor.gradient hUs h.locallyIntegrable hf (fun w dw hw hc => h.vectorEquation hρ hU hw hc)
  let u := fun x => (√(ρ x))⁻¹ • U x
  have hUu (x : R3) : U x = √(ρ x) • u x := (smul_inv_smul₀ (hS x).ne' _).symm
  refine ⟨e, u, du, hunit, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hf, hGu, hunit.norm_eq, hunit.isLocalH1.inner_gradient_eq_zero hunit.norm_eq]
      with x h1 h2 h3 h4
    have hnorm (a : Fin 3) : ‖G a x‖ ^ 2 = ρ x * ‖du a x‖ ^ 2 + ds a x ^ 2 := by
      rw [h2 a, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (u x) (du a x), h4 a]
      simp only [norm_smul, h3, mul_pow, Real.norm_eq_abs, sq_abs, ← hsq]
      ring
    rw [h1]
    simp only [hnorm, hUu x, map_smul, real_inner_smul_left, real_inner_smul_right,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← mul_assoc (√(ρ x)), ← sq, ← hsq]
  · intro i
    have hh := hU.orthonormal i i
    rw [real_inner_self_eq_norm_sq] at hh
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 (hh.le.trans ?_)
    split_ifs <;> norm_num
  · filter_upwards [hU.coordinates] with x hx i
    simp only [u, real_inner_smul_right, mul_inv_cancel_left₀ (hS x).ne', (hx i).1]
  · exact h.exists_normalized_coordinate_lower hρ hp hN hvb
      (hU.coordinates.mono fun _ hx i => (hx i).1)

end SolvesLocalPotentialEquations

/-- Recover the bounded correction to the attractive Coulomb term from the
weak density Laplacian and the already bounded part of the potential formula. -/
theorem locallyBounded_coulombCorrection_of_formula {mol : Molecule} {ρ v l r : R3 → ℝ}
    (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x)
    (hl : IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ x))
    (hr : IsLocallyBounded r)
    (hv : ∀ᵐ x, v x * ρ x = l x / 4 + r x) :
    IsLocallyBounded (fun x => v x + mol.potential x) := by
  have hinv := hρ.inv₀ (fun x => (hp x).ne')
  intro K hK
  obtain ⟨L, hL⟩ := hl K hK
  obtain ⟨B, hB⟩ := hr K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hinv.continuousOn
  refine ⟨|C| * (|L| / 4 + |B|), ?_⟩
  filter_upwards [hv, hL, hB] with x hx hxL hxB hxK
  have hEq : v x + mol.potential x =
      (ρ x)⁻¹ * ((l x + 4 * mol.potential x * ρ x) / 4 + r x) := by
    apply (eq_inv_mul_iff_mul_eq₀ (hp x).ne').2
    linear_combination hx
  rw [hEq, abs_mul]
  have hi : |(ρ x)⁻¹| ≤ |C| := (hC x hxK).trans (le_abs_self C)
  have hb := (abs_add_le _ _).trans
    (add_le_add (?_ : |(l x + 4 * mol.potential x * ρ x) / 4| ≤ |L| / 4)
      ((hxB hxK).trans (le_abs_self B)))
  · exact mul_le_mul hi hb (abs_nonneg _) (abs_nonneg _)
  · rw [abs_div, abs_of_pos (by norm_num : 0 < (4 : ℝ))]
    exact div_le_div_of_nonneg_right ((hxL hxK).trans (le_abs_self L)) (by norm_num)

/-- A formula with smooth representatives off the nuclei yields a regular
representative of the potential whenever its Coulomb correction is bounded. -/
theorem exists_regularPotential_of_formula {mol : Molecule} {ρ v l r L R : R3 → ℝ}
    (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x)
    (hs : ContDiffOn ℝ ∞ ρ (range mol.position)ᶜ)
    (hl : IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ x))
    (hr : IsLocallyBounded r)
    (hL : ContDiffOn ℝ ∞ L (range mol.position)ᶜ) (hR : ContDiffOn ℝ ∞ R (range mol.position)ᶜ)
    (heL : ∀ᵐ x, x ∈ (range mol.position)ᶜ → L x = l x)
    (heR : ∀ᵐ x, x ∈ (range mol.position)ᶜ → R x = r x)
    (hv : ∀ᵐ x, v x * ρ x = l x / 4 + r x) :
    ∃ v' : R3 → ℝ, v' =ᵐ[volume] v ∧ IsRegularPotential mol v' := by
  let v' := fun x => (L x / 4 + R x) / ρ x
  have hΩ : ∀ᵐ x ∂(volume : Measure R3), x ∈ (range mol.position)ᶜ :=
    compl_mem_ae_iff.2 ((finite_range mol.position).measure_zero volume)
  have hae : v' =ᵐ[volume] v := by
    filter_upwards [hΩ, heL, heR, hv] with x hx h1 h2 h3
    dsimp [v']
    rw [h1 hx, h2 hx, ← h3, mul_div_cancel_right₀ _ (hp x).ne']
  refine ⟨v', hae, ⟨?_, (hL.div_const 4 |>.add hR).div hs (fun x _ => (hp x).ne')⟩⟩
  intro K hK
  obtain ⟨C, hC⟩ := locallyBounded_coulombCorrection_of_formula hρ hp hl hr hv K hK
  exact ⟨C, by filter_upwards [hC, hae] with x hx hy hxK; simpa only [hy] using hx hxK⟩

/-- For a positive locally Lipschitz density with the Coulomb Laplacian
correction, the real-trace potential has a regular representative and all
occupied orbitals are continuous, with a nonvanishing occupied orbital. -/
theorem SolvesLocalPotentialEquations.potential_regular
    {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
    {F : Finset ℕ} {ε : ℕ → ℝ} {g : ℕ → Fin 3 → R3 → ℝ} {mol : Molecule}
    (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    (hρ : PositiveRegularDensity N ρ) (hLip : LocallyLipschitz ρ)
    (hSmooth : ContDiffOn ℝ ∞ ρ (range mol.position)ᶜ)
    {l : R3 → ℝ} (hl : IsWeakLaplacian ρ l)
    (hlb : IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ x)) :
    (∃ v', v' =ᵐ[volume] v ∧ IsRegularPotential mol v') ∧
    (∀ i, X.occupation i ≠ 0 → ∃ φ, Continuous φ ∧ φ =ᵐ[volume] X.orbital i) ∧
    ∃ i, X.occupation i ≠ 0 ∧ ∃ φ, Continuous φ ∧ φ =ᵐ[volume] X.orbital i ∧ ∀ x, φ x ≠ 0 := by
  have h0 := hρ.positive
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology OrbitalFactorSpace := inferInstance
  obtain ⟨ds, hs⟩ := hρ.root_gradient
  obtain ⟨e, u, du, hu, hv, he1, hφ, i₀, hi₀, hm⟩ :=
    h.exists_unitSolution hρ.continuous h0 hρ.mass_pos hs hl hlb
  let D := occupiedEnergyOperator F ε e
  have hρc := hLip.continuous
  have hsc : Continuous fun x => √(ρ x) := hρc.sqrt
  have hs0 : ∀ x, √(ρ x) ≠ 0 := fun x => (Real.sqrt_pos.2 (h0 x)).ne'
  have hss : ∀ x, √(ρ x) * √(ρ x) = ρ x := fun x => Real.mul_self_sqrt (h0 x).le
  -- the second derivatives
  choose ddu hddu using hu.exists_second_derivatives hLip h0 fun R => by
    obtain ⟨m, m0, hp⟩ := hm R
    obtain ⟨θ, C, t1, t2, t3, t4⟩ := hu.exists_gradient_inequality (F := OrbitalFactorSpace) hρc h0 (he1 i₀) m0 hp
    exact ⟨θ, C, t1, t2, t3, fun f df f1 f2 f3 => (t4 f df f1 f2 f3).2⟩
  -- the gradient of the density
  have s1 : IsLocalH1 Set.univ (fun x => √(ρ x)) ds :=
    .of_hasH1Gradient hs (.of_continuousOn hsc.continuousOn)
  obtain ⟨dρ, r1, r2⟩ : ∃ dρ : Fin 3 → R3 → ℝ, IsLocalH1 Set.univ ρ dρ ∧
      ∀ a x, dρ a x = 2 * √(ρ x) * ds a x :=
    ⟨fun a x => √(ρ x) * ds a x + ds a x * √(ρ x), (s1.mul isOpen_univ s1).congr
      (ae_of_all _ fun x => (hss x).symm) fun a => .rfl, fun a x => by ring⟩
  have r3 : ∀ a, LocallyMemLp Set.univ (dρ a) ∞ := r1.weak.locallyMemLp_top hLip
    fun a => (r1.gradient a).mono_exponent one_le_two
  have hinv : Continuous fun x => (ρ x)⁻¹ := hρc.inv₀ fun x => (h0 x).ne'
  -- the gradient of the unit vectors
  have d1 := hu.laplacian_eq h0 r1 (fun a => (hddu a).1) fun a => (hddu a).2
  have d2 : ∀ a, LocallyMemLp Set.univ (du a) ∞ := hu.locallyMemLp_top_gradient
    (fun a => (hddu a).1) (fun a => (hddu a).2)
    (fun a => (LocallyMemLp.of_continuousOn (p := ∞) hinv.neg.continuousOn).mul (r3 a)) d1
  have r4 : ∀ a, LocallyMemLp Set.univ (ds a) ∞ := fun a => by
    have t1 : ds a = fun x => (2 * √(ρ x))⁻¹ * dρ a x := funext fun x => by
      rw [r2, inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero (hs0 x))]
    rw [t1]
    exact (LocallyMemLp.of_continuousOn (p := ∞) ((continuous_const.mul hsc).inv₀ fun x =>
      mul_ne_zero two_ne_zero (hs0 x)).continuousOn).mul (r3 a)
  -- the orbitals
  have o1 : ∀ i, X.occupation i ≠ 0 → ∃ φ, Continuous φ ∧ φ =ᵐ[volume] X.orbital i ∧
      ∀ᵐ x, φ x = (√(X.occupation i))⁻¹ * (√(ρ x) * ⟪e i, u x⟫_ℝ) := fun i hi => by
    have hn : 0 < √(X.occupation i) :=
      Real.sqrt_pos.2 ((X.occupation_nonneg i).lt_of_ne' hi)
    obtain ⟨φ, f1, f2⟩ := (s1.mul isOpen_univ
      (hu.isLocalH1.clm (innerSL ℝ (e i)))).exists_continuous fun a =>
        ((LocallyMemLp.of_continuousOn (p := ∞) hsc.continuousOn).mul
          ((d2 a).clm (innerSL ℝ (e i)))).add
        ((r4 a).mul (hu.isLocalH1.bounded.clm (innerSL ℝ (e i))))
    refine ⟨fun x => (√(X.occupation i))⁻¹ * φ x, continuous_const.mul f1, ?_, ?_⟩
    · filter_upwards [f2, hφ] with x h1 h2
      rw [h1, innerSL_apply_apply, h2 i, inv_mul_cancel_left₀ hn.ne']
    · filter_upwards [f2] with x h1
      rw [h1, innerSL_apply_apply]
  refine ⟨?_, fun i hi => (o1 i hi).imp fun φ hφ => ⟨hφ.1, hφ.2.1⟩, i₀, hi₀, ?_⟩
  · -- the potential
    set Ω : Set R3 := (Set.range mol.position)ᶜ
    have hΩ : IsOpen Ω := (Set.finite_range mol.position).isClosed.isOpen_compl
    have hΩ' : ∀ᵐ x, x ∈ Ω :=
      compl_mem_ae_iff.2 ((Set.finite_range mol.position).measure_zero volume)
    have p1 := fun a => contDiffOn_partialDeriv hΩ hSmooth a
    have p2 := (r1.mono_set (Set.subset_univ Ω)).weak.ae_eq_partialDeriv hΩ
      (fun a => ((r1.gradient a).mono_exponent one_le_two).mono_set (Set.subset_univ Ω)) hSmooth
    have p3 := hl.ae_eq_sum_partialDeriv hΩ hSmooth
    have p4 : ContDiffOn ℝ ∞ (fun x => (ρ x)⁻¹) Ω := hSmooth.inv fun x _ => (h0 x).ne'
    obtain ⟨⟨W, w1, w2⟩, E, w3, w4⟩ := (hu.isLocalH1.mono_set (Set.subset_univ Ω)).exists_contDiffOn
      hΩ (fun a => ⟨(d2 a).mono_set (Set.subset_univ Ω),
        fun b => ((hddu a).2 b).mono_set (Set.subset_univ Ω),
        fun η hη _ => (hddu a).1 η hη (Set.subset_univ _)⟩) D
      (c := fun a x => -(ρ x)⁻¹ * partialDeriv a ρ x) (fun a => p4.neg.mul (p1 a)) (by
        filter_upwards [d1, ae_all_iff.2 p2] with x h1 h2 hx
        simp only [D, h1, h2 _ hx])
    let r := fun x => -(1 / 2) * (ρ x * ∑ a, ‖du a x‖ ^ 2 + ∑ a, ds a x ^ 2) +
      ρ x * ⟪D (u x), u x⟫_ℝ
    let L := fun x => ∑ a, partialDeriv a (partialDeriv a ρ) x
    let R := fun x => -(1 / 2) * (ρ x * W x + ∑ a, (ρ x)⁻¹ * partialDeriv a ρ x ^ 2 / 4) +
      ρ x * E x
    have hL : ContDiffOn ℝ ∞ L Ω :=
      ContDiffOn.sum fun a (_ : a ∈ Finset.univ) => contDiffOn_partialDeriv hΩ (p1 a) a
    have hR : ContDiffOn ℝ ∞ R Ω := by
      have hsum := ContDiffOn.sum fun a (_ : a ∈ Finset.univ) => (p4.mul ((p1 a).pow 2)).div_const 4
      exact (contDiffOn_const.mul ((hSmooth.mul w1).add hsum)).add (hSmooth.mul w3)
    have hRa : ∀ᵐ x, x ∈ Ω → R x = r x := by
      filter_upwards [ae_all_iff.2 p2, w2, w4] with x h2 h4 h5 hx
      have hsq (a : Fin 3) : (ρ x)⁻¹ * partialDeriv a ρ x ^ 2 / 4 = ds a x ^ 2 := by
        rw [← h2 a hx, r2, mul_pow, mul_pow, Real.sq_sqrt (h0 x).le]
        field_simp [(h0 x).ne']
        ring
      simp only [R, r, hsq, ← h4 hx, ← h5 hx]
    have hr : IsLocallyBounded r := by
      have hbρ : LocallyMemLp univ ρ ∞ := .of_continuousOn hρc.continuousOn
      have t1 : LocallyMemLp univ (fun x => ∑ a, ‖du a x‖ * ‖du a x‖) ∞ :=
        .sum fun a _ => (d2 a).norm.mul (d2 a).norm
      have t2 : LocallyMemLp univ (fun x => ∑ a, ds a x * ds a x) ∞ :=
        .sum fun a _ => (r4 a).mul (r4 a)
      have t3 : LocallyMemLp univ (fun x => ⟪D (u x), u x⟫_ℝ) ∞ :=
        (hu.isLocalH1.bounded.clm D).inner hu.isLocalH1.bounded
      simpa only [r, pow_two] using
        ((((hbρ.mul t1).add t2).const_mul (-(1 / 2))).add (hbρ.mul t3)).isLocallyBounded
    refine exists_regularPotential_of_formula hρc h0 hSmooth hlb hr hL hR
      (p3.mono fun x hx hxΩ => (hx hxΩ).symm) hRa ?_
    filter_upwards [hv] with x hx
    dsimp only [r, D]
    linarith
  · -- the orbital without zeros
    obtain ⟨φ, f1, f2, f3⟩ := o1 i₀ hi₀
    refine ⟨φ, f1, f2, fun x => ?_⟩
    obtain ⟨m, m0, hp⟩ := hm (‖x‖ + 1)
    have hn : 0 < √(X.occupation i₀) :=
      Real.sqrt_pos.2 ((X.occupation_nonneg i₀).lt_of_ne' hi₀)
    have h1 := le_of_ae_le_of_isOpen (isOpen_ball (x := (0 : R3)) (ε := ‖x‖ + 1))
      (continuous_const.mul (hsc.mul continuous_const)) f1.abs
      (f := fun x => (√(X.occupation i₀))⁻¹ * (√(ρ x) * m)) (by
        filter_upwards [hp, f3] with y h1 h2 hy
        rw [h2, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hn), abs_of_nonneg (Real.sqrt_nonneg _)]
        gcongr
        exact h1 (by simpa using hy)) x (by simp)
    have h2 : 0 < (√(X.occupation i₀))⁻¹ * (√(ρ x) * m) :=
      mul_pos (inv_pos.2 hn) (mul_pos (Real.sqrt_pos.2 (h0 x)) m0)
    exact abs_pos.1 (h2.trans_le h1)


/-- Almost-everywhere changes of the potential preserve the actual inverse
witness, including the closed form on every occupied orbital. -/
theorem HasClosedInverse.congr_potential {N T : ℝ} {ρ v v' : R3 → ℝ} {X : DensityMatrix ℝ N}
    (h : HasClosedInverse ρ X T v) (hae : v' =ᵐ[volume] v) :
    HasClosedInverse ρ X T v' := by
  have hform {𝕜 : Type} [RCLike 𝕜] : potentialForm (𝕜 := 𝕜) v' = potentialForm v := by
    funext f
    unfold potentialForm
    congr 1
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    change v' x * ‖f x‖ ^ 2 = v x * ‖f x‖ ^ 2
    rw [hx]
  have hc {𝕜 : Type} [RCLike 𝕜] (hh : InClosableClass 𝕜 v) : InClosableClass 𝕜 v' := by
    refine ⟨hh.locallyIntegrable.congr hae.symm, ?_, ?_⟩
    · rw [hform]
      exact hh.bddBelow
    · simpa only [IsFormCauchy, hform] using hh.closable
  have hclosed {𝕜 : Type} [RCLike 𝕜] {f : R3 → 𝕜} {E : ℝ} :
      HasClosedFormValue v' f E ↔ HasClosedFormValue v f E := by
    simp only [HasClosedFormValue, IsFormCauchy, hform]
  have hground {𝕜 : Type} [RCLike 𝕜] {Y : DensityMatrix 𝕜 N} :
      Y.IsGround v' ↔ Y.IsGround v := by
    simp only [DensityMatrix.IsGround, DensityMatrix.HasEnergy, hclosed]
  refine ⟨h.least, hc h.closable_real, hc h.closable_complex, hground.2 h.ground_real, ?_⟩
  obtain ⟨Y, hY, hρ, hstationary⟩ := h.complex_witness
  refine ⟨Y, hground.2 hY, hρ, ?_⟩
  obtain ⟨S, p, ε, hnonneg, hsum, hcard, hmass, heigen⟩ := hstationary.witness
  refine ⟨S, p, ε, hnonneg, hsum, hcard, hmass, fun i hi => ?_⟩
  simpa only [IsFormEigenvector, hclosed] using heigen i hi

/-- The regular representative retains the closed inverse and has the actual
continuous occupied orbitals required by the uniqueness argument. -/
theorem SolvesLocalPotentialEquations.regular_closedInverse
    {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
    {F : Finset ℕ} {ε : ℕ → ℝ} {g : ℕ → Fin 3 → R3 → ℝ} {mol : Molecule}
    (h : SolvesLocalPotentialEquations ρ v X T g F ε) (hinv : HasClosedInverse ρ X T v)
    (hρ : PositiveRegularDensity N ρ) (hLip : LocallyLipschitz ρ)
    (hSmooth : ContDiffOn ℝ ∞ ρ (range mol.position)ᶜ)
    {l : R3 → ℝ} (hl : IsWeakLaplacian ρ l)
    (hlb : IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ x)) :
    ∃ v', v' =ᵐ[volume] v ∧ HasClosedInverse ρ X T v' ∧
      HasRegularOccupiedOrbitals X ∧ IsRegularPotential mol v' := by
  classical
  obtain ⟨⟨v', hv', hreg⟩, hcoeff, ⟨i, hi, φ, hφ, hφae, hφnz⟩⟩ := h.potential_regular hρ hLip hSmooth hl hlb
  have heach (j : ℕ) : ∃ f : R3 → ℝ, X.occupation j ≠ 0 →
      Continuous f ∧ f =ᵐ[volume] X.orbital j := by
    by_cases hj : X.occupation j ≠ 0
    · obtain ⟨f, hf, hfae⟩ := hcoeff j hj
      exact ⟨f, fun _ => ⟨hf, hfae⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose f hf using heach
  let ψ (j : ℕ) := if j = i then φ else f j
  refine ⟨v', hv', hinv.congr_potential hv', ⟨ψ, ?_, ⟨i, hi, ?_⟩⟩, hreg⟩
  · intro j hj
    by_cases hji : j = i
    · subst j
      simpa only [ψ, ite_eq_left rfl] using And.intro hφ hφae
    · simpa only [ψ, ite_eq_right hji] using hf j hj
  · simpa only [ψ, ite_eq_left rfl] using hφnz

end MolecularGround.Fractional
