module

public import MolecularGround.Analysis.FormalPoint

/-!
# The Taylor series of a formal solution

The coefficients of a formal solution, expanded at a point `X₀`, satisfy the equations of the tags
as formal series (`IsFormalSolution.exists_pointSolution`). The logarithm `ℓ` and the number `λ` are
elements of the ring of coefficients.
-/

open MeasureTheory MvPowerSeries TopologicalSpace
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

section Radial

variable {ι S : Type*} [Fintype ι] [CommRing S] [Algebra ℂ S]

/-- The derivation `∑ y_a ∂/∂u_a - δ`, where `δ` acts on the coefficients. -/
def radialDeriv (y : ι → MvPowerSeries ι S) (δ : Derivation ℂ S S) :
    Derivation ℂ (MvPowerSeries ι S) (MvPowerSeries ι S) :=
  Derivation.mk' ((∑ a, LinearMap.mulLeft ℂ (y a) ∘ₗ ((pderiv a).restrictScalars ℂ).toLinearMap) -
    mapCoeff δ.toLinearMap) fun f g => by
      have h := mapCoeff_mul (toLinearMap_mul δ) f g
      have h1 : ∀ z, (∑ a, LinearMap.mulLeft ℂ (y a) ∘ₗ
          ((pderiv a).restrictScalars ℂ).toLinearMap) z = ∑ a, y a * pderiv a z := fun z =>
        LinearMap.sum_apply _ _ _
      simp only [LinearMap.sub_apply, h, h1, smul_eq_mul, Derivation.leibniz, mul_add,
        Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_left_comm (y _)]
      ring

theorem radialDeriv_apply (y : ι → MvPowerSeries ι S) (δ : Derivation ℂ S S)
    (f : MvPowerSeries ι S) :
    radialDeriv y δ f = ∑ a, y a * pderiv a f - mapCoeff δ.toLinearMap f :=
  congrArg (· - mapCoeff δ.toLinearMap f) (LinearMap.sum_apply _ _ _)

end Radial

/-! ### The equations for the series -/

section Definition

variable {ι : Type*} [Fintype ι]

/-- Series with complex coefficients as series with coefficients in `PhaseRing`. -/
def inclusion : MvPowerSeries ι ℂ →ₐ[ℂ] MvPowerSeries ι PhaseRing :=
  mapAlgHom (Algebra.ofId ℂ PhaseRing)

omit [Fintype ι] in
theorem pderiv_inclusion (a : ι) (f : MvPowerSeries ι ℂ) :
    pderiv a (inclusion f) = inclusion (pderiv a f) := pderiv_map _ _ _

omit [Fintype ι] in
theorem mapCoeff_inclusion (f : MvPowerSeries ι ℂ) :
    mapCoeff PhaseRing.logDeriv.toLinearMap (inclusion f) = 0 := by
  ext κ : 1
  exact PhaseRing.logDeriv.map_algebraMap _

/-- The derivative `e^{-λκ} ∂/∂u_a e^{λκ}`. -/
def phaseDeriv (κ : MvPowerSeries ι ℂ) (a : ι) (z : MvPowerSeries ι PhaseRing) :
    MvPowerSeries ι PhaseRing :=
  pderiv a z + C (PhaseRing.lam 1) * inclusion (pderiv a κ) * z

/-- The Taylor series at a point of the coefficients `g i` of a formal solution without the factor
`e^{λκ}`. The coordinates of the tags have the series `y a`, the operators of the tags have the
coefficients `H h` and `ν`, and the leading function at the point is `A`. -/
structure IsPointSolution (P S : expDecaying →ₗ[ℂ] expDecaying)
    (H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι ℂ)) (ν : MvPowerSeries ι ℂ)
    (y : ι → MvPowerSeries ι ℂ) (κ : MvPowerSeries ι ℂ) (γ₀ : ℂ) (A : expDecaying)
    (g : ℕ → Module.Dual ℂ expDecaying →ₗ[ℂ] MvPowerSeries ι PhaseRing) : Prop where
  equation : ∀ J ψ, g J ψ - g J (ψ ∘ₗ P) + ∑ i ∈ Finset.range J, tagOp mulMap
    (fun h => (H h).map (inclusion (ι := ι) : _ →+* _)) (phaseDeriv κ) (inclusion ν)
    (fun a => inclusion (y a)) (J - i) (g i) (ψ ∘ₗ (P + S)) = 0
  radial : ∀ i ψ, radialDeriv (fun a => inclusion (y a)) PhaseRing.logDeriv (g i ψ) =
    -(γ₀ + i) • g i ψ
  origin : ∀ i, g i (evalFun 0) = 0
  phaseFree : ∀ ψ, ∃ z : MvPowerSeries ι (Polynomial ℂ), g 0 ψ = map LaurentPolynomial.C z
  leading : ∀ ψ, constantCoeff (g 0 ψ) = algebraMap ℂ PhaseRing (ψ A)

end Definition

/-! ### One coefficient -/

section Coefficient

variable {ι : Type*} [Fintype ι] {k : ℕ} {U : Opens (Config k)} {X₀ : Config k}
  {w : OrthonormalBasis ι ℝ (Config k)}

theorem taylorAt_expOf (f : smoothRing U) (a : ι) :
    pderiv a (taylorAt w X₀ (expOf f)) = pderiv a (taylorAt w X₀ f) * taylorAt w X₀ (expOf f) := by
  rw [pderiv_taylorAt, smoothDeriv_expOf, map_mul, pderiv_taylorAt]

/-- The function `e^{-l(γ - γ₀)} |X|^{-i-γ} ∑ (l + log |X|)^p λ^q c p q`. Here `s` is `log |X|`. -/
def smoothCoeff (γ s : smoothRing U) (γ₀ : ℂ) (i : ℕ) {N : ℕ} (c : Fin N → Fin N → smoothRing U)
    (l lam : ℂ) : smoothRing U :=
  expOf (-(algebraMap ℂ _ l * (γ - algebraMap ℂ _ γ₀))) * expOf (-((algebraMap ℂ _ i + γ) * s)) *
    ∑ p : Fin N, ∑ q : Fin N,
      (algebraMap ℂ _ l + s) ^ (p : ℕ) * algebraMap ℂ _ (lam ^ (q : ℕ)) * c p q

variable (w X₀) in
/-- The Taylor series of `smoothCoeff`. Here `v` is the series of `e^{-l(γ - γ₀)}`. -/
def pointCoeff (γ s : smoothRing U) (v : MvPowerSeries ι (Polynomial ℂ)) (i : ℕ)
    {N : ℕ} (c : Fin N → Fin N → smoothRing U) : MvPowerSeries ι PhaseRing :=
  map LaurentPolynomial.C v *
    inclusion (taylorAt w X₀ (expOf (-((algebraMap ℂ _ i + γ) * s)))) *
      ∑ p : Fin N, ∑ q : Fin N, (C PhaseRing.log + inclusion (taylorAt w X₀ s)) ^ (p : ℕ) *
        C (PhaseRing.lam (q : ℕ)) * inclusion (taylorAt w X₀ (c p q))

/-- The series `v` of `e^{-ℓ g}`. -/
def IsPhaseFactor (g : MvPowerSeries ι ℂ)
    (v : MvPowerSeries ι (Polynomial ℂ)) : Prop :=
  constantCoeff v = 1 ∧ ∀ a, pderiv a (map LaurentPolynomial.C v : MvPowerSeries _ PhaseRing) =
    pderiv a (-(C PhaseRing.log * inclusion g)) * map LaurentPolynomial.C v

omit [Fintype ι] in
theorem map_C_inclusion (g : MvPowerSeries ι ℂ) :
    map LaurentPolynomial.C (mapAlgHom (Algebra.ofId ℂ (Polynomial ℂ)) g) = inclusion g :=
  map_map _ _ _

theorem exists_isPhaseFactor (g : MvPowerSeries ι ℂ) : ∃ v, IsPhaseFactor g v := by
  obtain ⟨v, h1, h2⟩ := exists_exp (-(C Polynomial.X * mapAlgHom (Algebra.ofId ℂ (Polynomial ℂ)) g))
    (1 : Polynomial ℂ)
  refine ⟨v, h1, fun a => ?_⟩
  rw [pderiv_map, h2, map_mul, ← pderiv_map, map_neg, map_mul, map_C, map_C_inclusion]
  rfl

omit [Fintype ι] in
theorem eval_inclusion (l : ℂ) (x : ℂˣ) (g : MvPowerSeries ι ℂ) :
    mapAlgHom (PhaseRing.eval l x) (inclusion g) = g := by
  refine (map_map _ _ _).trans ?_
  have h : (PhaseRing.eval l x : PhaseRing →+* ℂ).comp
      (Algebra.ofId ℂ PhaseRing : ℂ →+* PhaseRing) = RingHom.id ℂ :=
    RingHom.ext fun c => (PhaseRing.eval l x).commutes c
  exact (congrArg (fun f => map f g) h).trans (congrFun (congrArg _ map_id) g)

theorem IsPhaseFactor.eval {γ : smoothRing U} {γ₀ : ℂ} (hγ : γ.1 X₀ = γ₀)
    {v : MvPowerSeries ι (Polynomial ℂ)}
    (hv : IsPhaseFactor (taylorAt w X₀ γ - algebraMap ℂ _ γ₀) v) (l : ℂ) (x : ℂˣ) :
    mapAlgHom (PhaseRing.eval l x) (map LaurentPolynomial.C v) =
      taylorAt w X₀ (expOf (-(algebraMap ℂ _ l * (γ - algebraMap ℂ _ γ₀)))) := by
  refine sub_eq_zero.1 (eq_zero_of_pderiv_eq_mul
    (s := fun a => pderiv a (taylorAt w X₀ (-(algebraMap ℂ _ l * (γ - algebraMap ℂ _ γ₀)))))
    (fun a => ?_) ?_)
  · have h1 : ∀ f : MvPowerSeries ι PhaseRing, pderiv a
        (mapAlgHom (PhaseRing.eval l x) f) = mapAlgHom (PhaseRing.eval l x) (pderiv a f) :=
      fun f => pderiv_map _ _ _
    have h2 : mapAlgHom (σ := ι) (PhaseRing.eval l x) (C PhaseRing.log) =
        algebraMap ℂ _ l := (map_C _ _).trans (congrArg _ (PhaseRing.eval_log l x))
    have h3 : taylorAt w X₀ (-(algebraMap ℂ _ l * (γ - algebraMap ℂ _ γ₀))) =
        -(algebraMap ℂ _ l * (taylorAt w X₀ γ - algebraMap ℂ _ γ₀)) := by
      rw [map_neg, map_mul, map_sub, AlgHom.commutes, AlgHom.commutes]
    rw [map_sub, taylorAt_expOf, h1, hv.2, map_mul, ← h1, map_neg (mapAlgHom _), map_mul, h2,
      eval_inclusion, h3]
    rw [mul_sub (pderiv a _)]
  · have h1 : constantCoeff (mapAlgHom (PhaseRing.eval l x) (map LaurentPolynomial.C v)) = 1 := by
      refine (constantCoeff_map _ _).trans ?_
      rw [constantCoeff_map, hv.1, map_one, map_one]
    rw [map_sub, h1, constantCoeff_taylorAt, sub_eq_zero]
    have h2 : (γ - algebraMap ℂ _ γ₀).1 X₀ = 0 := sub_eq_zero.2 hγ
    refine Eq.symm (Complex.exp_eq_one_iff.2 ⟨0, ?_⟩)
    refine (congrArg (fun z => -(l * z)) h2).trans (by simp)

theorem eval_pointCoeff {γ s : smoothRing U} {γ₀ : ℂ} (hγ : γ.1 X₀ = γ₀)
    {v : MvPowerSeries ι (Polynomial ℂ)}
    (hv : IsPhaseFactor (taylorAt w X₀ γ - algebraMap ℂ _ γ₀) v) (i : ℕ) {N : ℕ}
    (c : Fin N → Fin N → smoothRing U) (l : ℂ) (x : ℂˣ) :
    mapAlgHom (PhaseRing.eval l x) (pointCoeff X₀ w γ s v i c) =
      taylorAt w X₀ (smoothCoeff γ s γ₀ i c l x) := by
  have h1 : ∀ z : PhaseRing, mapAlgHom (σ := ι) (PhaseRing.eval l x) (C z) =
      algebraMap ℂ _ (PhaseRing.eval l x z) := fun z => map_C _ _
  simp only [pointCoeff, smoothCoeff, map_mul, map_sum, map_pow, map_add, hv.eval hγ,
    eval_inclusion, h1, PhaseRing.eval_log, PhaseRing.eval_lam, AlgHom.commutes, zpow_natCast]

variable (w X₀ U) in
/-- The Taylor series of the coordinates. -/
def coordSeries (a : ι) : MvPowerSeries ι ℂ :=
  taylorAt w X₀ (smoothOf U fun X => inner ℝ (w a) X)

variable (w X₀ U) in
/-- The derivation `∑ y_a ∂/∂u_a - ∂/∂ℓ`. -/
def radial : Derivation ℂ (MvPowerSeries ι PhaseRing)
    (MvPowerSeries ι PhaseRing) :=
  radialDeriv (fun a => inclusion (coordSeries U X₀ w a)) PhaseRing.logDeriv

theorem radial_C (z : PhaseRing) : radial U X₀ w (C z) = -C (PhaseRing.logDeriv z) := by
  have h : mapCoeff PhaseRing.logDeriv.toLinearMap (C z : MvPowerSeries ι PhaseRing) =
      C (PhaseRing.logDeriv z) := by
    classical
    ext κ : 1
    rw [coeff_mapCoeff, coeff_C, coeff_C]
    split_ifs
    exacts [rfl, map_zero _]
  simp only [radial, radialDeriv_apply, pderiv_C, mul_zero, Finset.sum_const_zero, h, zero_sub]

theorem radial_inclusion (f : MvPowerSeries ι ℂ) :
    radial U X₀ w (inclusion f) = ∑ a, inclusion (coordSeries U X₀ w a * pderiv a f) := by
  simp only [radial, radialDeriv_apply, mapCoeff_inclusion, sub_zero, pderiv_inclusion, map_mul]

/-- A function that grows by `c` along the rays has the radial derivative `c`. -/
theorem sum_coordSeries_pderiv (hX₀ : X₀ ∈ U) {f : smoothRing U} {c : ℂ}
    (hf : ∀ X ∈ U, fderiv ℝ f.1 X X = c) :
    ∑ a, coordSeries U X₀ w a * pderiv a (taylorAt w X₀ f) = algebraMap ℂ _ c := by
  simp only [coordSeries, pderiv_taylorAt, ← map_mul, ← map_sum]
  rw [taylorAt_congr hX₀ (g := algebraMap ℂ _ c) fun X hX => ?_, AlgHom.commutes]
  refine Eq.trans ?_ (hf X hX)
  rw [fderiv_apply_self w f hX]
  refine (map_sum (valueAt X) _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine (map_mul (valueAt X) _ _).trans (congrArg (· * _) ?_)
  exact smoothOf_apply (contDiff_const.inner ℝ contDiff_id).contDiffOn X

theorem radial_taylorAt (hX₀ : X₀ ∈ U) {f : smoothRing U} {c : ℂ}
    (hf : ∀ X ∈ U, fderiv ℝ f.1 X X = c) :
    radial U X₀ w (inclusion (taylorAt w X₀ f)) = algebraMap ℂ _ c := by
  rw [radial_inclusion, ← map_sum, sum_coordSeries_pderiv hX₀ hf, AlgHom.commutes]

theorem radial_expOf (f : smoothRing U) :
    radial U X₀ w (inclusion (taylorAt w X₀ (expOf f))) =
      radial U X₀ w (inclusion (taylorAt w X₀ f)) * inclusion (taylorAt w X₀ (expOf f)) := by
  simp only [radial_inclusion, taylorAt_expOf, map_mul, Finset.sum_mul, mul_assoc]

theorem radial_phaseFactor (hX₀ : X₀ ∈ U) {γ : smoothRing U} {γ₀ : ℂ} (hγ : γ.1 X₀ = γ₀)
    (hγ' : ∀ X ∈ U, fderiv ℝ γ.1 X X = 0) {v : MvPowerSeries ι (Polynomial ℂ)}
    (hv : IsPhaseFactor (taylorAt w X₀ γ - algebraMap ℂ _ γ₀) v) :
    radial U X₀ w (map LaurentPolynomial.C v) =
      inclusion (taylorAt w X₀ γ - algebraMap ℂ _ γ₀) * map LaurentPolynomial.C v := by
  have h0 : constantCoeff (inclusion (taylorAt w X₀ γ - algebraMap ℂ _ γ₀)) = 0 := by
    refine (constantCoeff_map _ _).trans ?_
    rw [map_sub, constantCoeff_taylorAt, hγ, MvPowerSeries.algebraMap_apply, constantCoeff_C,
      Algebra.algebraMap_self, RingHom.id_apply, sub_self, map_zero]
  have h1 := mapCoeff_exp (toLinearMap_mul PhaseRing.logDeriv) hv.2 (by
    rw [constantCoeff_map, hv.1, map_neg constantCoeff, map_mul constantCoeff, h0, mul_zero,
      neg_zero, map_zero, zero_mul]
    exact PhaseRing.logDeriv.map_one_eq_zero)
  have h2 : radial U X₀ w (map LaurentPolynomial.C v) = radial U X₀ w
      (-(C PhaseRing.log * inclusion (taylorAt w X₀ γ - algebraMap ℂ _ γ₀))) *
        map LaurentPolynomial.C v := by
    rw [radial, radialDeriv_apply, radialDeriv_apply, h1, sub_mul, Finset.sum_mul]
    simp only [hv.2, mul_assoc]
  have h3 : radial U X₀ w (inclusion (taylorAt w X₀ γ - algebraMap ℂ _ γ₀)) = 0 := by
    rw [map_sub, map_sub, radial_taylorAt hX₀ hγ', AlgHom.commutes, Derivation.map_algebraMap,
      map_zero, sub_zero]
  rw [h2, map_neg, Derivation.leibniz, h3, smul_zero, zero_add, radial_C, PhaseRing.logDeriv_log,
    smul_neg, neg_neg, map_one, smul_eq_mul, mul_one]

theorem radial_pointCoeff (hX₀ : X₀ ∈ U) {γ s : smoothRing U} {γ₀ : ℂ} (hγ : γ.1 X₀ = γ₀)
    (hγ' : ∀ X ∈ U, fderiv ℝ γ.1 X X = 0) (hs : ∀ X ∈ U, fderiv ℝ s.1 X X = 1)
    {v : MvPowerSeries ι (Polynomial ℂ)}
    (hv : IsPhaseFactor (taylorAt w X₀ γ - algebraMap ℂ _ γ₀) v) (i : ℕ) {N : ℕ}
    {c : Fin N → Fin N → smoothRing U} (hc : ∀ p q, ∀ X ∈ U, fderiv ℝ (c p q).1 X X = 0) :
    radial U X₀ w (pointCoeff X₀ w γ s v i c) = -(γ₀ + i) • pointCoeff X₀ w γ s v i c := by
  have h1 : radial U X₀ w (C PhaseRing.log + inclusion (taylorAt w X₀ s)) = 0 := by
    rw [map_add, radial_C, PhaseRing.logDeriv_log, radial_taylorAt hX₀ hs, map_one, map_one,
      neg_add_cancel]
  have h2 : radial U X₀ w (∑ p : Fin N, ∑ q : Fin N,
      (C PhaseRing.log + inclusion (taylorAt w X₀ s)) ^ (p : ℕ) * C (PhaseRing.lam (q : ℕ)) *
        inclusion (taylorAt w X₀ (c p q))) = 0 := by
    simp only [map_sum, Derivation.leibniz, Derivation.leibniz_pow, h1, radial_C,
      PhaseRing.logDeriv_lam, radial_taylorAt hX₀ (hc _ _), map_zero, neg_zero, smul_zero, add_zero,
      Finset.sum_const_zero]
  have h3 : radial U X₀ w (inclusion (taylorAt w X₀ (-((algebraMap ℂ _ i + γ) * s)))) =
      -(algebraMap ℂ _ i + inclusion (taylorAt w X₀ γ)) := by
    simp only [map_neg, map_mul, map_add, AlgHom.commutes, Derivation.leibniz,
      radial_taylorAt hX₀ hγ', radial_taylorAt hX₀ hs, Derivation.map_algebraMap, map_zero,
      add_zero, map_one, smul_eq_mul, mul_one, mul_zero]
  rw [pointCoeff, Derivation.leibniz, Derivation.leibniz, h2, radial_phaseFactor hX₀ hγ hγ' hv,
    radial_expOf, h3, map_sub, AlgHom.commutes, Algebra.smul_def, map_neg, map_add]
  simp only [smul_eq_mul]
  ring

end Coefficient

end MolecularGround
