module

public import MolecularGround.Analysis.PointSolution

/-!
# The Taylor series of a formal solution satisfy the equations of the tags

The theorem `IsFormalSolution.exists_pointSolution` passes from the functions in `IsFormalSolution`
to formal series at a point.
-/

open MeasureTheory MvPowerSeries TopologicalSpace Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] {mol : Molecule} {k : ℕ} {U : Opens (Config k)}
  {X₀ : Config k} {D e : ℝ} {κ : Config k → ℝ} {b : ℕ → ℝ → ℝ → Config k → R3 → ℂ}

/-- The derivative along the rays. -/
theorem fderiv_self_of_exp (f : smoothRing U) {X : Config k} (hX : X ∈ U) {c : ℂ}
    (h : ∀ l : ℝ, f.1 (Real.exp l • X) = f.1 X + l * c) : fderiv ℝ f.1 X X = c := by
  have h1 : HasDerivAt (fun l : ℝ => Real.exp l • X) X 0 := by
    simpa using (Real.hasDerivAt_exp 0).smul_const X
  have h2 : HasFDerivAt f.1 (fderiv ℝ f.1 X) (Real.exp 0 • X) := by
    rw [Real.exp_zero, one_smul]
    exact (differentiableAt_of_mem f hX).hasFDerivAt
  have h3 : HasDerivAt (fun l : ℝ => f.1 X + l * c) c 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c).const_add (f.1 X)
  exact (h2.comp_hasDerivAt (0 : ℝ) h1).unique (h3.congr_of_eventuallyEq (.of_forall h))

/-- The coefficients of a formal solution in terms of smooth functions. -/
theorem IsFormalSolution.exists_coefficients (hb : IsFormalSolution mol D e U κ b) (i : ℕ) :
    ∃ (N : ℕ) (u : Fin N → expDecaying) (c : Fin N → Fin N → Fin N → smoothRing U),
      (∀ l lam : ℝ, ∀ X ∈ U, ∀ y, b i l lam X y =
        ∑ j, ∑ p : Fin N, ∑ q : Fin N, ((l : ℂ) ^ (p : ℕ) * lam ^ (q : ℕ) * (c j p q).1 X) *
          (u j).1 y) ∧
      (∀ j p q, ∀ X ∈ U, fderiv ℝ (c j p q).1 X X = 0) ∧
      (i = 0 → ∀ (j p q : Fin N), (p : ℕ) ≠ 0 ∨ (q : ℕ) ≠ 0 → c j p q = 0) := by
  obtain ⟨t, ht, N, u, c, hu, hc, hbc⟩ := hb.finite i
  let u' : Fin N → expDecaying := fun j => ⟨u j, (hu j).1, t, ht, (hu j).2.1⟩
  let c' : Fin N → Fin N → Fin N → smoothRing U := fun j p q => ⟨c j p q, (hc j p q).1⟩
  have h1 : ∀ l lam : ℝ, ∀ X ∈ U, ∀ y, b i l lam X y =
        ∑ j, ∑ p : Fin N, ∑ q : Fin N, ((l : ℂ) ^ (p : ℕ) * lam ^ (q : ℕ) * (c' j p q).1 X) *
          (u' j).1 y := fun l lam X hX y => by
    rw [hbc l lam X hX y]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
    rfl
  have h2 : ∀ j p q, ∀ X ∈ U, fderiv ℝ (c' j p q).1 X X = 0 := fun j p q X hX =>
    fderiv_self_of_exp _ hX fun l => by
      rw [mul_zero, add_zero]
      exact (hc j p q).2 _ (Real.exp_pos l) X hX
  by_cases hi : i = 0
  · subst hi
    refine ⟨N, u', fun j p q => if (p : ℕ) = 0 ∧ (q : ℕ) = 0 then c' j p q else 0,
      fun l lam X hX y => ?_, fun j p q X hX => ?_, fun _ j p q hpq => ?_⟩
    · rw [(hb.leading X hX).2, h1 0 0 X hX y]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => ?_
      beta_reduce
      split_ifs with hpq
      · simp [hpq.1, hpq.2]
      · rcases not_and_or.1 hpq with h | h <;> simp [h]
    · beta_reduce
      split_ifs
      · exact h2 j p q X hX
      · exact fderiv_self_of_exp _ hX fun l => by simp
    · exact ite_eq_right fun h => hpq.elim (· h.1) (· h.2)
  · exact ⟨N, u', c', h1, h2, fun h => absurd h hi⟩

/-- The term of order `i` of a formal solution in terms of `smoothCoeff`. -/
theorem seriesTerm_eq (h𝒞 : IsDirectionCone (U : Set (Config k))) (hk : 1 ≤ k)
    (hκ : ContDiffOn ℝ ∞ κ U) {i N : ℕ} {u : Fin N → expDecaying}
    {c : Fin N → Fin N → Fin N → smoothRing U} {l lam : ℝ} (hb : ∀ l lam : ℝ, ∀ X ∈ U, ∀ y,
      b i l lam X y = ∑ j, ∑ p : Fin N, ∑ q : Fin N,
        ((l : ℂ) ^ (p : ℕ) * lam ^ (q : ℕ) * (c j p q).1 X) * (u j).1 y)
    {γ₀ : ℝ} {X : Config k} (hX : X ∈ U) (y : R3) :
    valueAt X (expOf (algebraMap ℂ _ lam * smoothOf U κ - algebraMap ℂ _ (l * γ₀)) *
      ∑ j, evalFun y (u j) • smoothCoeff (smoothOf U (tagExponent mol 1 D))
        (smoothOf U fun X => Real.log ‖X‖) γ₀ i (c j) l lam) =
    seriesTerm (tagExponent mol 1 D) (-i)
      (fun l X => Real.exp (lam * κ X) • b i l lam X y) l X := by
  have hγ := isConeExponent_tagExponent mol 1 D h𝒞 hk
  have h0 : 0 < ‖X‖ := norm_pos_iff.2 (hγ.cone.ne_zero X hX)
  have h1 : valueAt X (smoothOf U κ) = κ X := smoothOf_apply hκ X
  have h2 : valueAt X (smoothOf U (tagExponent mol 1 D)) = tagExponent mol 1 D X :=
    smoothOf_apply hγ.smooth X
  have h3 : valueAt X (smoothOf U fun X => Real.log ‖X‖) = Real.log ‖X‖ :=
    smoothOf_apply hγ.cone.contDiffOn_log_norm X
  have h4 : ∀ f : smoothRing U, valueAt X (expOf f) = Complex.exp (valueAt X f) := fun f => rfl
  simp only [smoothCoeff, map_mul, map_sum, map_smul, h1, h2, h3, h4, map_sub, map_neg, map_add,
    map_pow, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have h5 : seriesTerm (tagExponent mol 1 D) (-i)
      (fun l X => Real.exp (lam * κ X) • b i l lam X y) l X =
      Complex.exp (lam * κ X - l * γ₀) * (Complex.exp (-(l * (tagExponent mol 1 D X - γ₀))) *
        Complex.exp (-((i + tagExponent mol 1 D X) * Real.log ‖X‖))) *
          b i (l + Real.log ‖X‖) lam X y := by
    rw [seriesTerm, Real.rpow_def_of_pos h0, ← Complex.exp_add, ← Complex.exp_add,
      Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      ← Real.exp_add, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  rw [h5, hb _ _ X hX, mul_assoc]
  congr 1
  simp only [Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.ofReal_add, show evalFun y (u j) = (u j).1 y from rfl]
  have h6 : valueAt X (c j p q) = (c j p q).1 X := rfl
  rw [h6]
  ring

/-- A coefficient without `ℓ` and `λ`. -/
theorem exists_pointCoeff_eq {w : OrthonormalBasis ι ℝ (Config k)}
    {γ s : smoothRing U} {γ₀ : ℂ} (hγ : γ.1 X₀ = γ₀) {g : MvPowerSeries ι ℂ}
    {v : MvPowerSeries ι (Polynomial ℂ)} (hv : IsPhaseFactor g v) {N : ℕ}
    {c : Fin N → Fin N → smoothRing U}
    (hc : ∀ p q : Fin N, (p : ℕ) ≠ 0 ∨ (q : ℕ) ≠ 0 → c p q = 0) :
    ∃ z, pointCoeff X₀ w γ s v 0 c = map LaurentPolynomial.C z ∧ constantCoeff z =
      Polynomial.C (Complex.exp (-(γ₀ * s.1 X₀)) * ∑ p : Fin N, ∑ q : Fin N, (c p q).1 X₀) := by
  refine ⟨v * mapAlgHom (Algebra.ofId ℂ (Polynomial ℂ)) (taylorAt w X₀
    (expOf (-((algebraMap ℂ _ (0 : ℕ) + γ) * s)) * ∑ p, ∑ q, c p q)), ?_, ?_⟩
  · have h : ∀ p q : Fin N, (C PhaseRing.log + inclusion (taylorAt w X₀ s)) ^ (p : ℕ) *
        C (PhaseRing.lam (q : ℕ)) * inclusion (taylorAt w X₀ (c p q)) =
        inclusion (taylorAt w X₀ (c p q)) := fun p q => by
      by_cases hpq : (p : ℕ) ≠ 0 ∨ (q : ℕ) ≠ 0
      · rw [hc p q hpq, map_zero, map_zero, mul_zero]
      · obtain ⟨hp, hq⟩ := not_or.1 hpq
        rw [not_not.1 hp, not_not.1 hq, pow_zero, Nat.cast_zero, PhaseRing.lam_zero, map_one,
          one_mul, one_mul]
    simp only [pointCoeff, h]
    rw [map_mul, map_C_inclusion, map_mul, map_mul, map_sum, map_sum, mul_assoc]
    simp only [map_sum]
  · have h : ∀ f : MvPowerSeries ι ℂ,
        constantCoeff (mapAlgHom (Algebra.ofId ℂ (Polynomial ℂ)) f) =
          Polynomial.C (constantCoeff f) := fun f => constantCoeff_map _ _
    rw [map_mul, hv.1, one_mul, h, map_mul, map_mul, constantCoeff_taylorAt, map_sum, map_sum]
    simp only [map_sum, constantCoeff_taylorAt]
    congr 3
    change Complex.exp (-((((0 : ℕ) : ℂ) + γ.1 X₀) * s.1 X₀)) = _
    rw [hγ, Nat.cast_zero, zero_add]

theorem smoothDeriv_smul (w : Config k) (c : ℂ) (f : smoothRing U) :
    smoothDeriv w (c • f) = c • smoothDeriv w f := by
  rw [Algebra.smul_def, smoothDeriv_mul, smoothDeriv_algebraMap, zero_mul, zero_add,
    Algebra.smul_def]

theorem isVector_sum {N : ℕ} (u : Fin N → expDecaying) (r : Fin N → ℂ) :
    IsVector fun ψ => ∑ j, ψ (u j) • r j :=
  ⟨∑ j, r j • u j, fun ψ => by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]⟩

/-- The operators of the tags for the series and for the functions. -/
theorem eval_tagOp {w : OrthonormalBasis ι ℝ (Config k)}
    {Φ : Module.Dual ℂ expDecaying → smoothRing U}
    {g : Module.Dual ℂ expDecaying → MvPowerSeries ι PhaseRing} (K : smoothRing U)
    (l : ℂ) (x : ℂˣ)
    (h : ∀ ψ, mapAlgHom (PhaseRing.eval l x) (g ψ) = taylorAt w X₀ (Φ ψ)) (p : ℕ)
    (ψ : Module.Dual ℂ expDecaying) :
    mapAlgHom (PhaseRing.eval l x) (tagOp mulMap (fun h => ((smoothMultipole mol U h).map
        ((taylorAt w X₀ : smoothRing U →ₐ[ℂ] _) : smoothRing U →+* _)).map
          ((inclusion (ι := ι) : _ →ₐ[ℂ] _) : MvPowerSeries ι ℂ →+* _))
      (phaseDeriv (taylorAt w X₀ K)) (inclusion (taylorAt w X₀ (smoothOf U fun X => D / ‖X‖)))
      (fun a => inclusion (coordSeries U X₀ w a)) p g ψ) =
    taylorAt w X₀ (tagOp mulMap (smoothMultipole mol U)
      (fun a z => smoothDeriv (w a) z + algebraMap ℂ _ (x : ℂ) * smoothDeriv (w a) K * z)
      (smoothOf U fun X => D / ‖X‖) (fun a => smoothOf U fun X => inner ℝ (w a) X) p Φ ψ) := by
  let ev : MvPowerSeries ι PhaseRing →ₐ[ℂ] MvPowerSeries ι ℂ :=
    mapAlgHom (PhaseRing.eval l x)
  let T : smoothRing U →ₐ[ℂ] MvPowerSeries ι ℂ := taylorAt w X₀
  let d : ι → MvPowerSeries ι ℂ → MvPowerSeries ι ℂ :=
    fun a z => pderiv a z + algebraMap ℂ _ (x : ℂ) * pderiv a (T K) * z
  refine (map_tagOp (f := ev.toRingHom.toAddMonoidHom) (g := ev) (map_mul ev) (d' := d)
    (fun a z => ?_) _ _ _ _ _ _).trans (Eq.trans ?_ (map_tagOp (f := T.toRingHom.toAddMonoidHom)
      (g := T) (map_mul T) (d' := d) (fun a z => ?_) _ _ _ _ _ _).symm)
  · change ev (pderiv a z + C (PhaseRing.lam 1) * inclusion (pderiv a (T K)) * z) =
      pderiv a (ev z) + algebraMap ℂ _ (x : ℂ) * pderiv a (T K) * ev z
    have h1 : ev (C (PhaseRing.lam 1)) = algebraMap ℂ _ (x : ℂ) :=
      (map_C _ _).trans (congrArg _ ((PhaseRing.eval_lam l x 1).trans (zpow_one _)))
    rw [map_add, map_mul, map_mul, h1, eval_inclusion]
    exact congrArg (· + _) (pderiv_map _ _ _).symm
  · have h2 : (fun ψ => ev.toRingHom.toAddMonoidHom (g ψ)) =
        fun ψ => T.toRingHom.toAddMonoidHom (Φ ψ) := funext h
    rw [h2]
    congr 1
    · refine funext fun h => (MvPolynomial.map_map _ _ _).trans
        (Eq.trans ?_ (MvPolynomial.map_id _))
      exact congrArg (fun f => MvPolynomial.map f _) (RingHom.ext fun f => eval_inclusion l x f)
    · exact eval_inclusion l x _
    · exact funext fun a => eval_inclusion l x _
  · change T (smoothDeriv (w a) z + algebraMap ℂ _ (x : ℂ) * smoothDeriv (w a) K * z) =
      pderiv a (T z) + algebraMap ℂ _ (x : ℂ) * pderiv a (T K) * T z
    rw [map_add, map_mul, map_mul, AlgHom.commutes, pderiv_taylorAt, pderiv_taylorAt]

/-- **The Taylor series of a formal solution.** -/
theorem IsFormalSolution.exists_pointSolution (hb : IsFormalSolution mol D e U κ b)
    (h𝒞 : IsDirectionCone (U : Set (Config k))) (hk : 1 ≤ k) (hκ : ContDiffOn ℝ ∞ κ U)
    {P S : expDecaying →ₗ[ℂ] expDecaying} (hP : IsReducedPair mol e P S)
    (w : OrthonormalBasis ι ℝ (Config k)) (hX₀ : X₀ ∈ U) :
    ∃ g A, IsPointSolution P S
      (fun h => (smoothMultipole mol U h).map
        ((taylorAt w X₀ : smoothRing U →ₐ[ℂ] _) : smoothRing U →+* _))
      (taylorAt w X₀ (smoothOf U fun X => D / ‖X‖)) (coordSeries U X₀ w)
      (taylorAt w X₀ (smoothOf U κ)) (tagExponent mol 1 D X₀) A g ∧
      ∃ a : ℂ, a ≠ 0 ∧ A.1 = a • b 0 0 0 X₀ := by
  have hγ := isConeExponent_tagExponent mol 1 D h𝒞 hk
  let γ := smoothOf U (tagExponent mol 1 D)
  let s := smoothOf U fun X => Real.log ‖X‖
  let γ₀ : ℝ := tagExponent mol 1 D X₀
  have hγ₀ : γ.1 X₀ = γ₀ := smoothOf_apply hγ.smooth X₀
  have hγ' : ∀ X ∈ U, fderiv ℝ γ.1 X X = 0 := fun X hX => fderiv_self_of_exp _ hX fun l => by
    rw [smoothOf_apply hγ.smooth, smoothOf_apply hγ.smooth, hγ.degree l X hX]
    simp
  have hs : ∀ X ∈ U, fderiv ℝ s.1 X X = 1 := fun X hX => fderiv_self_of_exp _ hX fun l => by
    rw [smoothOf_apply hγ.cone.contDiffOn_log_norm, smoothOf_apply hγ.cone.contDiffOn_log_norm,
      norm_smul, Real.log_mul (norm_ne_zero_iff.2 (Real.exp_pos l).ne')
        (norm_ne_zero_iff.2 (hγ.cone.ne_zero X hX)), Real.norm_of_nonneg (Real.exp_pos l).le,
      Real.log_exp]
    push_cast
    ring
  have hsX : s.1 X₀ = Real.log ‖X₀‖ := smoothOf_apply hγ.cone.contDiffOn_log_norm X₀
  choose N u c hbc hc hc0 using hb.exists_coefficients
  obtain ⟨v, hv⟩ := exists_isPhaseFactor (taylorAt w X₀ γ - algebraMap ℂ _ (γ₀ : ℂ))
  let g : ℕ → Module.Dual ℂ expDecaying →ₗ[ℂ] MvPowerSeries ι PhaseRing := fun i =>
    ∑ j, (Module.Dual.eval ℂ expDecaying (u i j)).smulRight (pointCoeff X₀ w γ s v i (c i j))
  have hg : ∀ i ψ, g i ψ = ∑ j, ψ (u i j) • pointCoeff X₀ w γ s v i (c i j) := fun i ψ =>
    LinearMap.sum_apply _ _ _
  -- the smooth functions
  let Φ : ℂ → ℂ → ℕ → Module.Dual ℂ expDecaying → smoothRing U := fun l x i ψ =>
    ∑ j, ψ (u i j) • smoothCoeff γ s γ₀ i (c i j) l x
  have heval : ∀ (l : ℂ) (x : ℂˣ) i ψ, mapAlgHom (PhaseRing.eval l x) (g i ψ) =
      taylorAt w X₀ (Φ l x i ψ) := fun l x i ψ => by
    simp only [hg, Φ, map_sum, map_smul, eval_pointCoeff hγ₀ hv]
  have hzero : ∀ f : MvPowerSeries ι PhaseRing, (∀ (l x : ℝ) (hx : 0 < x),
      mapAlgHom (PhaseRing.eval l (Units.mk0 x (Complex.ofReal_ne_zero.2 hx.ne'))) f = 0) →
      f = 0 := fun f hf => by
    ext κ : 1
    refine PhaseRing.eq_zero_of_eval fun l x hx => ?_
    exact (coeff_map _ _ _).symm.trans (congrArg (coeff κ) (hf l x hx))
  refine ⟨g, ∑ j, (Complex.exp (-(γ₀ * Real.log ‖X₀‖)) * ∑ p : Fin (N 0), ∑ q : Fin (N 0),
    (c 0 j p q).1 X₀) • u 0 j, ⟨fun J ψ => hzero _ fun l x hx => ?_, fun i ψ => ?_, fun i => ?_,
      fun ψ => ?_, fun ψ => ?_⟩, Complex.exp (-(γ₀ * Real.log ‖X₀‖)), Complex.exp_ne_zero _, ?_⟩
  · let q : ι → smoothRing U := fun a =>
      algebraMap ℂ _ x * smoothDeriv (w a) (smoothOf U κ)
    let L : smoothRing U := Φ l x J ψ - Φ l x J (ψ ∘ₗ P) + ∑ i ∈ Finset.range J, tagOp mulMap
      (smoothMultipole mol U) (fun a z => smoothDeriv (w a) z + q a * z)
      (smoothOf U fun X => D / ‖X‖) (fun a => smoothOf U fun X => inner ℝ (w a) X) (J - i)
      (Φ l x i) (ψ ∘ₗ (P + S))
    suffices h : taylorAt w X₀ L = 0 by
      have h1 := fun i => eval_tagOp (mol := mol) (Φ := Φ l x i) (g := g i) (smoothOf U κ) l
        (Units.mk0 x (Complex.ofReal_ne_zero.2 hx.ne')) (heval _ _ i) (D := D) (J - i)
        (ψ ∘ₗ (P + S))
      let T : smoothRing U →ₐ[ℂ] MvPowerSeries ι ℂ := taylorAt w X₀
      rw [map_add, map_sub, heval, heval, ← h]
      exact (congrArg _ ((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => h1 i))).trans
        ((map_add T _ _).trans (congrArg₂ _ (map_sub T _ _) (map_sum T _ _))).symm
    rw [taylorAt_congr hX₀ (g := 0) fun X hX => ?_, map_zero]
    refine smooth_equation hP h𝒞.separated (contDiffOn_const.div hγ.cone.contDiffOn_norm fun X hX =>
      norm_ne_zero_iff.2 (hγ.cone.ne_zero X hX)) w (ε := expOf (algebraMap ℂ _ x * smoothOf U κ -
        algebraMap ℂ _ (l * γ₀))) (fun a => ?_) hX (Complex.exp_ne_zero _) (fun i => ?_)
        (fun i a => ?_) (fun i a => ?_) (fun η hη => ?_) ψ
    · rw [smoothDeriv_expOf, map_sub, smoothDeriv_mul, smoothDeriv_algebraMap,
        smoothDeriv_algebraMap, zero_mul, zero_add, sub_zero]
    · simp only [Φ, map_sum, map_smul]
      exact isVector_sum _ _
    · simp only [Φ, map_sum, map_smul, smoothDeriv_smul]
      exact isVector_sum _ _
    · simp only [Φ, map_sum, map_smul, smoothDeriv_smul]
      exact isVector_sum _ _
    · have h1 : ∀ (i : ℕ) y, ∀ X ∈ U, (expOf (algebraMap ℂ _ (x : ℂ) * smoothOf U κ -
          algebraMap ℂ _ ((l : ℂ) * γ₀)) * Φ l x i (evalFun y)).1 X =
          seriesTerm (tagExponent mol 1 D) (-i)
            (fun l X => Real.exp (x * κ X) • b i l x X y) l X := fun i y X hX =>
        seriesTerm_eq (mol := mol) (D := D) (γ₀ := γ₀) (l := l) (lam := x) h𝒞 hk hκ (hbc i) hX y
      rw [← hb.equation J l x η hη X hX]
      refine integral_congr_ae (.of_forall fun y => ?_)
      beta_reduce
      rw [h1 J y X hX]
      refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => tagOperator_congr ?_))
      filter_upwards [U.isOpen.mem_nhds hX] with X hX using h1 i y X hX
  · rw [hg, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.map_smul, smul_comm]
    exact congrArg _ (radial_pointCoeff hX₀ hγ₀ hγ' hs hv i (hc i j))
  · refine hzero _ fun l x hx => ?_
    rw [heval, taylorAt_congr hX₀ (g := 0) fun X hX => ?_, map_zero]
    have h1 := seriesTerm_eq (mol := mol) (D := D) (γ₀ := γ₀) (l := l) (lam := x) h𝒞 hk hκ (hbc i)
      hX 0
    simp only [seriesTerm, hb.zero i _ _ X hX, smul_zero] at h1
    exact (mul_eq_zero.1 ((map_mul (valueAt X) _ _).symm.trans h1)).resolve_left
      (Complex.exp_ne_zero _)
  · choose z hz _ using fun j => exists_pointCoeff_eq (w := w) (s := s) hγ₀ hv (hc0 0 rfl j)
    refine ⟨∑ j, C (Polynomial.C (ψ (u 0 j))) * z j, ?_⟩
    rw [hg, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz, map_mul, map_C, Algebra.smul_def, MvPowerSeries.algebraMap_apply]
    rfl
  · choose z hz hz' using fun j => exists_pointCoeff_eq (w := w) (s := s) hγ₀ hv (hc0 0 rfl j)
    rw [hg, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz, Algebra.smul_def, map_mul, constantCoeff_map, hz', map_smul, smul_eq_mul,
      mul_comm _ (ψ _), map_mul (algebraMap ℂ PhaseRing), MvPowerSeries.algebraMap_apply,
      constantCoeff_C, hsX]
    rfl
  · funext y
    have h1 := hbc 0 0 0 X₀ hX₀ y
    change evalFun y _ = _ * _
    rw [h1, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_assoc, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => congrArg (· * _) ?_
    by_cases hpq : (p : ℕ) ≠ 0 ∨ (q : ℕ) ≠ 0
    · rw [hc0 0 rfl j p q hpq]
      exact (mul_zero _).symm
    · obtain ⟨hp, hq⟩ := not_or.1 hpq
      rw [not_not.1 hp, not_not.1 hq, pow_zero, one_mul, one_mul]

end MolecularGround
