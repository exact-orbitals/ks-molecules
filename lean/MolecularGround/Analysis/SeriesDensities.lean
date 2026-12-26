module

public import MolecularGround.Analysis.ConeFamily
public import MolecularGround.Analysis.SeriesCoefficients

/-!
# Series with densities

The coefficients of the series of a family with values in the functions that decay exponentially are
finite sums `∑ⱼ (∫ a gⱼ(l, ·)) zⱼ` (`SeriesCoefficient`). So the integrals of the family against a
function of `y` have a series whose coefficients have densities (`HasDensities`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

/-! ## Scalar series with densities -/

section Scalar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 : Set (EuclideanSpace ℝ ι)}
  {Z Z' : ℝ → OpenTest 𝒞 → ℂ} {E E' : ℤ → ℝ → EuclideanSpace ℝ ι → ℂ}

/-- `Z` has a series, and the coefficient of `e^{tl}` has the density `E t l`. -/
def HasDensities (Z : ℝ → OpenTest 𝒞 → ℂ) (E : ℤ → ℝ → EuclideanSpace ℝ ι → ℂ) : Prop :=
  ∃ A, HasSeries .scalar Z A ∧ ∀ t l, IsDensity (A t l) (E t l)

namespace HasDensities

lemma congr (h : HasDensities Z E) (hZ : ∀ l ≥ 0, ∀ a, Z' l a = Z l a)
    (hE : ∀ t l, ∀ X ∈ 𝒞, E' t l X = E t l X) : HasDensities Z' E' := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨A, h1.congr hZ, fun t l => (h2 t l).congr (fun _ => rfl) (hE t l)⟩

lemma add (h𝒞 : IsOpen 𝒞) (h : HasDensities Z E) (h' : HasDensities Z' E') :
    HasDensities (fun l a => Z l a + Z' l a) fun t l X => E t l X + E' t l X := by
  obtain ⟨A, h1, h2⟩ := h
  obtain ⟨A', h1', h2'⟩ := h'
  exact ⟨_, h1.add h1', fun t l => (h2 t l).add h𝒞 (h2' t l)⟩

lemma sum (h𝒞 : IsOpen 𝒞) {κ : Type*} {s : Finset κ} {Z : κ → ℝ → OpenTest 𝒞 → ℂ}
    {E : κ → ℤ → ℝ → EuclideanSpace ℝ ι → ℂ} (h : ∀ j ∈ s, HasDensities (Z j) (E j)) :
    HasDensities (fun l a => ∑ j ∈ s, Z j l a) fun t l X => ∑ j ∈ s, E j t l X := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨_, .zero, fun t l => .zero⟩
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add h𝒞
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A factor `c e^{kl} lʲ`. -/
lemma exp_pow_mul (h : HasDensities Z E) (k : ℤ) (j : ℕ) (c : ℂ) :
    HasDensities (fun l a => (c * ((Real.exp (k * l) * l ^ j : ℝ) : ℂ)) * Z l a)
      fun t l X => (c * ((l ^ j : ℝ) : ℂ)) * E (t - k) l X := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨_, h1.exp_pow_smul k j c, fun t l => (h2 (t - k) l).const_mul _⟩

/-- An operator on the test functions. -/
lemma comp_testOp {T : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞} (hT : IsTestOp T) (h : HasDensities Z E)
    (hE : ∀ (A : OpenTest 𝒞 → ℂ) t l, IsDensity A (E t l) → IsDensity (fun a => A (T a)) (E' t l)) :
    HasDensities (fun l a => Z l (T a)) E' := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨_, h1.comp_testOp hT, fun t l => hE _ t l (h2 t l)⟩

/-- The coefficients above the order vanish. -/
lemma eq_zero_of_order (h : HasDensities Z E) (h𝒞 : IsOpen 𝒞) {τ : ℤ}
    (hZ : HasOrder .scalar 𝒞 Z τ) {t : ℤ} (ht : τ < t) (l : ℝ) : ∀ X ∈ 𝒞, E t l X = 0 := by
  obtain ⟨A, h1, h2⟩ := h
  have h3 := h1.eq_zero_of_order hZ ht
  exact (h2 t l).eq_zero h𝒞 fun a => congrFun (congrFun h3 l) a

end HasDensities

end Scalar

/-! ## Coefficients with values in the functions that decay exponentially -/

variable {n m q : ℕ} {𝒞 : Set (Config m)}

/-- A coefficient `Φ` of a series as a finite sum `∑ⱼ (∫ a gⱼ(l, ·)) zⱼ` with linearly independent
functions `zⱼ` and polynomials `gⱼ` in `l`. -/
structure SeriesCoefficient (Φ : ℝ → OpenTest 𝒞 → Decaying q) where
  size : ℕ
  degree : ℕ
  vec : Fin size → Decaying q
  coeff : Fin size → Fin (degree + 1) → Config m → ℂ
  indep : LinearIndependent ℂ vec
  mem : ∀ P : Submodule ℂ (Decaying q), (∀ l a, Φ l a ∈ P) → ∀ j, vec j ∈ P
  smooth : ∀ j p, ContDiffOn ℝ ∞ (coeff j p) 𝒞
  eq : ∀ l a, Φ l a =
    ∑ j, (∫ X, a X • ∑ p : Fin (degree + 1), (l ^ (p : ℕ) : ℝ) • coeff j p X) • vec j

lemma nonempty_seriesCoefficient {Φ : ℝ → OpenTest 𝒞 → Decaying q} (h𝒞 : IsOpen 𝒞)
    (h : Φ ∈ regularLog 𝒞 (Decaying q)) : Nonempty (SeriesCoefficient Φ) := by
  obtain ⟨J, N, z, c, h1, h2, h3, h4⟩ := regularLog.exists_basis h𝒞 h
  exact ⟨⟨J, N, z, c, h1, h2, h3, h4⟩⟩

namespace SeriesCoefficient

variable {Φ : ℝ → OpenTest 𝒞 → Decaying q} (C : SeriesCoefficient Φ)

/-- The polynomial `gⱼ`. -/
def factor (j : Fin C.size) (l : ℝ) (X : Config m) : ℂ :=
  ∑ p : Fin (C.degree + 1), (l ^ (p : ℕ) : ℝ) • C.coeff j p X

lemma contDiffOn_factor (j : Fin C.size) (l : ℝ) : ContDiffOn ℝ ∞ (C.factor j l) 𝒞 :=
  ContDiffOn.sum fun p _ => (C.smooth j p).const_smul (l ^ (p : ℕ) : ℝ)

lemma apply_eq (l : ℝ) (a : OpenTest 𝒞) :
    Φ l a = ∑ j, (∫ X, a X • C.factor j l X) • C.vec j := C.eq l a

/-- The coefficient zero has no terms. -/
lemma size_eq_zero (h : Φ = 0) : C.size = 0 := by
  by_contra h0
  have h1 := C.mem ⊥ (fun l a => by simp [h]) ⟨0, Nat.pos_of_ne_zero h0⟩
  exact C.indep.ne_zero _ ((Submodule.mem_bot ℂ).1 h1)

/-- The density of a component. -/
lemma isDensity (B : Decaying q →ₗ[ℂ] ℂ) (h𝒞 : IsOpen 𝒞) (l : ℝ) :
    IsDensity (fun a => B (Φ l a)) fun X => ∑ j, C.factor j l X * B (C.vec j) := by
  have h1 := IsDensity.sum (s := Finset.univ) h𝒞 fun j _ =>
    (⟨C.contDiffOn_factor j l, fun _ => rfl⟩ : IsDensity (𝒞 := 𝒞)
      (fun a => ∫ X, a X • C.factor j l X) (C.factor j l)).mul_const (B (C.vec j))
  refine h1.congr (fun a => ?_) fun _ _ => rfl
  simp only [C.apply_eq, map_sum, map_smul, smul_eq_mul]

end SeriesCoefficient

lemma IsScaleMap.comp {H H' H'' : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup H']
    [Module ℂ H'] [AddCommGroup H''] [Module ℂ H''] {S : WeightScale H} {S' : WeightScale H'}
    {S'' : WeightScale H''} {B' : H' →ₗ[ℂ] H''} {B : H →ₗ[ℂ] H'} (h' : IsScaleMap S' S'' B')
    (h : IsScaleMap S S' B) : IsScaleMap S S'' (B' ∘ₗ B) := fun w hw => by
  obtain ⟨w', hw', C, h1⟩ := h w hw
  obtain ⟨w'', hw'', C', h2⟩ := h' w' hw'
  refine ⟨w'', hw'', C' * C, fun z => (h2 _).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (h1 z) _

/-- The components of a family with a series. -/
lemma HasSeries.hasDensities {Z : ℝ → OpenTest 𝒞 → Decaying q}
    {Φ : ℤ → ℝ → OpenTest 𝒞 → Decaying q} (h : HasSeries (decayScale q) Z Φ)
    (C : ∀ t, SeriesCoefficient (Φ t)) {B : Decaying q →ₗ[ℂ] ℂ}
    (hB : IsScaleMap (decayScale q) .scalar B) (h𝒞 : IsOpen 𝒞) :
    HasDensities (fun l a => B (Z l a))
      fun t l X => ∑ j, (C t).factor j l X * B ((C t).vec j) :=
  ⟨_, h.map hB, fun t l => (C t).isDensity B h𝒞 l⟩

/-! ## Integrals against a function -/

/-- The integral `∫ φ z` against a real function `φ` in `L²`. -/
def pairWith (φ : Config q → ℝ) (hφ : MemLp φ 2 volume) : Decaying q →ₗ[ℂ] ℂ :=
  innerWith ((hφ.ofReal (K := ℂ)).toLp _)

variable {φ : Config q → ℝ} (hφ : MemLp φ 2 volume)

lemma pairWith_apply (z : Decaying q) : pairWith φ hφ z = ∫ y, φ y • z.toFun y := by
  rw [pairWith, innerWith_apply, L2.inner_def]
  refine integral_congr_ae ((hφ.ofReal (K := ℂ)).coeFn_toLp.mono fun y hy => ?_)
  beta_reduce
  rw [RCLike.inner_apply, hy, RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal,
    Complex.real_smul, mul_comm]

lemma isScaleMap_pairWith : IsScaleMap (decayScale q) .scalar (pairWith φ hφ) :=
  isScaleMap_innerWith _

lemma pairWith_eq {z : Decaying q} {f : Config q → ℂ} (h : z.toFun =ᵐ[volume] f) :
    Integrable (fun y => φ y • f y) ∧ pairWith φ hφ z = ∫ y, φ y • f y := by
  have h1 : (fun y => φ y • z.toFun y) =ᵐ[volume] fun y => φ y • f y := h.mono fun y hy => by
    simp only [hy]
  exact ⟨(L2Limit.integrable_smul hφ z.memLp).congr h1,
    (pairWith_apply hφ z).trans (integral_congr_ae h1)⟩

/-! ## Factors that are homogeneous in `X` -/

variable {e : Division n m q} {γ : Config m → ℝ} {D : ℝ} {v : Config n → ℂ}

/-- The densities for the averages with a homogeneous factor. -/
lemma HasSeries.hasDensities_split {Φ : ℤ → ℝ → OpenTest 𝒞 → Decaying q} (h : IsConeExponent 𝒞 γ)
    (hv : e.IsAveraged 𝒞 v) (hΦ : HasSeries (decayScale q) (e.family h D v) Φ)
    (C : ∀ t, SeriesCoefficient (Φ t)) {κ : ℤ} {s : Config m → Config q → ℂ} (hs : IsSplit 𝒞 κ s) :
    (∀ t, ∀ X ∈ 𝒞, ∀ j, Integrable fun y => φ y • (s X y * ((C t).vec j).toFun y)) ∧
    HasDensities (fun l a => pairWith φ hφ
        (e.family h D (fun x => s (e.leaving x) (e.staying x) * v x) l a))
      fun t l X => ∑ j, (C (t - κ)).factor j l X *
        ∫ y, φ y • (s X y * ((C (t - κ)).vec j).toFun y) := by
  obtain ⟨ν, _, f, g, hf, hg, hs⟩ := hs
  obtain ⟨-, h2⟩ := hv.split h.cone.isOpen (fun j => (hf j).1) hg hs
  have h3 : ∀ l a, pairWith φ hφ
      (e.family h D (fun x => s (e.leaving x) (e.staying x) * v x) l a) =
      ∑ i, (1 * ((Real.exp (κ * l) * l ^ 0 : ℝ) : ℂ)) * (pairWith φ hφ ∘ₗ Decaying.mulBy (hg i))
        (e.family h D v l (OpenTest.mul h.cone.isOpen (hf i).1 a)) := by
    intro l a
    rw [Division.family, h2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.mul_scaled D l (hf i).1 (hf i).2, hv.avg_smul, map_smul, map_smul, pow_zero, mul_one,
      one_mul]
    rfl
  have h4 : ∀ t j i, _ := fun t j i => pairWith_eq hφ (Decaying.mulBy_ae (hg i) ((C t).vec j))
  have h5 : ∀ X ∈ 𝒞, ∀ t j y, φ y • (s X y * ((C t).vec j).toFun y) =
      ∑ i, f i X • (φ y • (g i y * ((C t).vec j).toFun y)) := by
    intro X hX t j y
    rw [hs X hX y, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, smul_comm]
  have h6 : ∀ X ∈ 𝒞, ∀ t j, ∫ y, φ y • (s X y * ((C t).vec j).toFun y) =
      ∑ i, f i X • pairWith φ hφ (Decaying.mulBy (hg i) ((C t).vec j)) := by
    intro X hX t j
    simp only [h5 X hX, (h4 t j _).2, ← integral_smul]
    exact integral_finsetSum _ fun i _ => (h4 t j i).1.smul (f i X)
  refine ⟨fun t X hX j => ?_, ?_⟩
  · simp only [h5 X hX]
    exact integrable_finsetSum _ fun i _ => (h4 t j i).1.smul (f i X)
  have h7 := HasDensities.sum (s := Finset.univ) h.cone.isOpen fun i _ =>
    ((hΦ.hasDensities C ((isScaleMap_pairWith hφ).comp (Decaying.isScaleMap_mulBy (hg i)))
      h.cone.isOpen).comp_testOp (.mul h.cone.isOpen (hf i).1)
        fun A t l hA => hA.mul h.cone.isOpen (hf i).1).exp_pow_mul κ 0 1
  refine h7.congr (fun l _ a => h3 l a) fun t l X hX => ?_
  simp only [h6 X hX, pow_zero, Complex.ofReal_one, mul_one, one_mul, LinearMap.comp_apply,
    Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _

end MolecularGround
