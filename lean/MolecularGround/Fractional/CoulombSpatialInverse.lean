module

public import MolecularGround.Fractional.TrimerHeatIdentity
public import MolecularGround.Analysis.ShiftedInverse

/-! The scalar molecular resolvent construction on configuration space. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

variable (𝕜) in
/-- A real test function as an element of `L²`. -/
def IsTest.toConfigLp {η : (Config n) → ℝ} (hη : IsTest η) : Lp 𝕜 2 (volume : Measure (Config n)) :=
  MemLp.toLp (fun x => (η x : 𝕜)) hη.memLp.ofReal

lemma IsTest.inner_toConfigLp {η : (Config n) → ℝ} (hη : IsTest η) {y : Lp 𝕜 2 (volume : Measure (Config n))}
    {w : (Config n) → 𝕜} (hw : y =ᵐ[volume] w) : ⟪hη.toConfigLp 𝕜, y⟫_𝕜 = ∫ x, η x • w x := by
  rw [IsTest.toConfigLp, inner_eq_integral_of_ae hη.memLp.ofReal.coeFn_toLp hw]
  simp only [RCLike.inner_apply, RCLike.conj_ofReal, RCLike.real_smul_eq_coe_mul, mul_comm]

variable (𝕜) in
/-- The functions in `H¹(Config n)` with their gradients. -/
def configSobolevSpace {n : ℕ} :
    Submodule 𝕜 (WithLp 2 (Lp 𝕜 2 (volume : Measure (Config n)) ×
      PiLp 2 fun _ : (Fin n × Fin 3) => Lp 𝕜 2 (volume : Measure (Config n)))) where
  carrier := {y | ∀ (η : (Config n) → ℝ) (hη : IsTest η) (i : (Fin n × Fin 3)),
    ⟪(hη.partialDeriv i).toConfigLp 𝕜, y.fst⟫_𝕜 = -⟪hη.toConfigLp 𝕜, y.snd i⟫_𝕜}
  add_mem' := fun h h' η hη i => by
    simp only [WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, inner_add_right, h η hη i,
      h' η hη i, neg_add]
  zero_mem' := fun η hη i => by simp
  smul_mem' := fun c y h η hη i => by
    simp only [WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, inner_smul_right, h η hη i,
      mul_neg]

lemma isClosed_configSobolevSpace :
    IsClosed (configSobolevSpace (n := n) 𝕜 : Set (WithLp 2 (Lp 𝕜 2 (volume : Measure (Config n)) ×
      PiLp 2 fun _ : (Fin n × Fin 3) => Lp 𝕜 2 (volume : Measure (Config n))))) := by
  have h : (configSobolevSpace (n := n) 𝕜 : Set (WithLp 2 (Lp 𝕜 2 (volume : Measure (Config n)) ×
      PiLp 2 fun _ : (Fin n × Fin 3) => Lp 𝕜 2 (volume : Measure (Config n))))) =
      ⋂ (η : (Config n) → ℝ) (hη : IsTest η) (i : (Fin n × Fin 3)), {y |
        ⟪(hη.partialDeriv i).toConfigLp 𝕜, y.fst⟫_𝕜 =
          -⟪hη.toConfigLp 𝕜, y.snd i⟫_𝕜} := by
    ext y
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun η => isClosed_iInter fun hη => isClosed_iInter fun i =>
    isClosed_eq (innerSL 𝕜 _ ∘L WithLp.fstL 2 𝕜 _ _).continuous
      (innerSL 𝕜 (hη.toConfigLp 𝕜) ∘L PiLp.proj (𝕜 := 𝕜) 2 (fun _ : (Fin n × Fin 3) => Lp 𝕜 2 volume) i ∘L
        WithLp.sndL 2 𝕜 (Lp 𝕜 2 volume) (PiLp 2 fun _ : (Fin n × Fin 3) => Lp 𝕜 2 volume)).continuous.neg

instance : CompleteSpace (configSobolevSpace (n := n) 𝕜) := isClosed_configSobolevSpace.completeSpace_coe

/-- A function in `H¹` as an element of the Hilbert space. -/
def HasH1Gradient.toConfigSobolev {f : (Config n) → 𝕜} {g : (Fin n × Fin 3) → (Config n) → 𝕜} (h : HasH1Gradient f g) :
    configSobolevSpace (n := n) 𝕜 :=
  ⟨WithLp.toLp 2 (h.memLp.toLp f, WithLp.toLp 2 fun i => (h.memLp_gradient i).toLp (g i)),
    fun η hη i => ((hη.partialDeriv i).inner_toConfigLp h.memLp.coeFn_toLp).trans
      ((h.weak η hη i).trans
        (congrArg _ (hη.inner_toConfigLp (h.memLp_gradient i).coeFn_toLp).symm))⟩

lemma hasH1Gradient_configSobolevSpace (y : configSobolevSpace (n := n) 𝕜) :
    HasH1Gradient y.1.fst fun i => y.1.snd i where
  memLp := Lp.memLp _
  memLp_gradient i := Lp.memLp _
  weak η hη i := by
    have h := y.2 η hη i
    rwa [(hη.partialDeriv i).inner_toConfigLp .rfl, hη.inner_toConfigLp .rfl] at h

variable (𝕜) in
/-- The embedding into `L²`. -/
def configSobolevEmbedding : configSobolevSpace (n := n) 𝕜 →L[𝕜] Lp 𝕜 2 (volume : Measure (Config n)) :=
  (WithLp.fstL 2 𝕜 _ _) ∘L (configSobolevSpace (n := n) 𝕜).subtypeL

lemma configSobolevEmbedding_injective : Function.Injective (configSobolevEmbedding (n := n) 𝕜) := fun y y' h => by
  have h1 : y.1.fst = y'.1.fst := h
  refine Subtype.ext ((WithLp.ofLp_injective 2) (Prod.ext h1 (PiLp.ext fun i => Lp.ext ?_)))
  exact (hasH1Gradient_configSobolevSpace y).gradient_ae_eq (hasH1Gradient_configSobolevSpace y')
    (.of_eq (by rw [h1])) i

lemma HasH1Gradient.toConfigSobolev_eq {f : (Config n) → 𝕜} {g : (Fin n × Fin 3) → (Config n) → 𝕜} (h : HasH1Gradient f g)
    {y : configSobolevSpace (n := n) 𝕜} (hy : configSobolevEmbedding (n := n) 𝕜 y =ᵐ[volume] f) : y = h.toConfigSobolev :=
  configSobolevEmbedding_injective (Lp.ext (hy.trans h.memLp.coeFn_toLp.symm))

variable (𝕜) in
set_option maxHeartbeats 650000 in
/-- **The space `H¹(Config n)`** is a Hilbert space `V` with an injective embedding `J` into `L²`. -/
lemma exists_configSobolevSpace {n : ℕ} :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace 𝕜 V) (_ : CompleteSpace V)
      (J : V →L[𝕜] Lp 𝕜 2 (volume : Measure (Config n))), Function.Injective J ∧
      (∀ y, ∃ g, HasH1Gradient (J y) g) ∧ (∀ f g, HasH1Gradient f g → ∃ y, J y =ᵐ[volume] f) ∧
      ∀ {y y' f f' g g'}, HasH1Gradient f g → HasH1Gradient f' g' → J y =ᵐ[volume] f →
        J y' =ᵐ[volume] f' →
        ⟪y, y'⟫_𝕜 = (∫ x, ⟪f x, f' x⟫_𝕜) + ∫ x, ∑ i, ⟪g i x, g' i x⟫_𝕜 := by
  refine ⟨configSobolevSpace (n := n) 𝕜, inferInstance, inferInstance, inferInstance, configSobolevEmbedding (n := n) 𝕜,
    configSobolevEmbedding_injective, fun y => ⟨_, hasH1Gradient_configSobolevSpace y⟩,
    fun f g h => ⟨h.toConfigSobolev, h.memLp.coeFn_toLp⟩, fun {y y' f f' g g'} h h' hy hy' => ?_⟩
  rw [h.toConfigSobolev_eq hy, h'.toConfigSobolev_eq hy',
    integral_finsetSum (μ := volume) (f := fun i x => ⟪g i x, g' i x⟫_𝕜) Finset.univ
      fun i _ => (L2.integrable_inner (𝕜 := 𝕜) ((h.memLp_gradient i).toLp _)
        ((h'.memLp_gradient i).toLp _)).congr <| by
          filter_upwards [(h.memLp_gradient i).coeFn_toLp, (h'.memLp_gradient i).coeFn_toLp]
            with x h1 h2
          rw [h1, h2],
    ← inner_eq_integral_of_ae h.memLp.coeFn_toLp h'.memLp.coeFn_toLp]
  simp only [← inner_eq_integral_of_ae (𝕜 := 𝕜) (h.memLp_gradient _).coeFn_toLp
    (h'.memLp_gradient _).coeFn_toLp]
  rfl



namespace Fractional.Trimer
open ContinuousLinearMap
open scoped Laplacian

variable {n : ℕ} {mol : Molecule}

def spatialAttraction (mol : Molecule) (x : Config n) := -mol.coulombEnergy x

/-- `u`, with the gradient `g`, solves `(h + c) u = f` in the sense of forms on `H¹`. -/
structure IsSpatialSolution {𝕜 : Type} [RCLike 𝕜] (mol : Molecule) (c : ℝ) (f u : (Config n) → 𝕜)
    (g : (Fin n × Fin 3) → (Config n) → 𝕜) : Prop where
  hasH1Gradient : HasH1Gradient u g
  form : ∀ v dv, HasH1Gradient v dv →
    ((1 / 2 : ℝ) : 𝕜) * (∑ i, ∫ y, ⟪dv i y, g i y⟫_𝕜) + (c : 𝕜) * (∫ y, ⟪v y, u y⟫_𝕜) -
      ∫ y, ⟪v y, spatialAttraction mol y • u y⟫_𝕜 = ∫ y, ⟪v y, f y⟫_𝕜

/-- The operator `B = (h + c)⁻¹` on `L²`, as the solution of the equation of forms. -/
lemma exists_spatialOperator (𝕜 : Type) [RCLike 𝕜] {C c : ℝ} (hC : 0 ≤ C)
    (hV : ∀ (f : (Config n) → 𝕜) (g : (Fin n × Fin 3) → (Config n) → 𝕜), HasH1Gradient f g →
      MemLp (fun y => spatialAttraction mol y • f y) 2 volume ∧
        ∫ y, ‖spatialAttraction mol y • f y‖ ^ 2 ≤ C * ∑ i, ∫ y, ‖g i y‖ ^ 2)
    (hc : 1 + 2 * C ≤ c) :
    ∃ B : Lp 𝕜 2 (volume : Measure (Config n)) →L[𝕜] Lp 𝕜 2 volume, B.IsPositive ∧ ‖B‖ ≤ 2 / c ∧
      ∀ f : Lp 𝕜 2 (volume : Measure (Config n)), ∃ g, IsSpatialSolution mol c f (B f) g := by
  obtain ⟨V, _, _, _, J, -, hJ, hJV, hin⟩ := exists_configSobolevSpace (n := n) 𝕜
  choose G hG using hJ
  have hsq : ∀ y, ‖y‖ ^ 2 = ‖J y‖ ^ 2 + ∑ i, ∫ x, ‖G y i x‖ ^ 2 := fun y => by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
    have h1 := congrArg RCLike.re (hin (hG y) (hG y) .rfl .rfl)
    have h2 : ∀ a : 𝕜, ⟪a, a⟫_𝕜 = ((‖a‖ ^ 2 : ℝ) : 𝕜) := fun a => by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    simp only [h2, ← RCLike.ofReal_sum, integral_ofReal, ← RCLike.ofReal_add,
      RCLike.ofReal_re] at h1
    rw [h1, integral_finsetSum _ fun i _ =>
      ((hG y).memLp_gradient i).integrable_norm_pow two_ne_zero, Lp.norm_def,
      toReal_eLpNorm_sq (Lp.memLp _)]
  -- the potential as an operator
  have hW : ∃ W : V →L[𝕜] Lp 𝕜 2 (volume : Measure (Config n)), ∀ y,
      W y =ᵐ[volume] (fun x => spatialAttraction mol x • J y x) ∧ ‖W y‖ ^ 2 ≤ C * ‖y‖ ^ 2 := by
    have h1 := fun y => hV _ _ (hG y)
    let W : V →ₗ[𝕜] Lp 𝕜 2 (volume : Measure (Config n)) :=
      { toFun y := (h1 y).1.toLp
        map_add' y y' := by
          rw [← MemLp.toLp_add]
          refine MemLp.toLp_congr _ _ ?_
          rw [map_add]
          filter_upwards [Lp.coeFn_add (J y) (J y')] with x hx
          rw [hx, Pi.add_apply, Pi.add_apply, smul_add]
        map_smul' c y := by
          rw [← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ ?_
          rw [map_smul]
          filter_upwards [Lp.coeFn_smul c (J y)] with x hx
          rw [hx, Pi.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_comm] }
    have h2 : ∀ y, ‖W y‖ ^ 2 ≤ C * ‖y‖ ^ 2 := fun y => by
      change ‖(h1 y).1.toLp‖ ^ 2 ≤ _
      rw [Lp.norm_toLp, toReal_eLpNorm_sq (h1 y).1]
      refine (h1 y).2.trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [hsq]
      linarith [sq_nonneg ‖J y‖]
    refine ⟨W.mkContinuous √C fun y => ?_, fun y => ⟨(h1 y).1.coeFn_toLp, h2 y⟩⟩
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hC]
    exact h2 y
  obtain ⟨W, hW⟩ := hW
  have hWs : ∀ x y, ⟪J x, W y⟫_𝕜 = ⟪W x, J y⟫_𝕜 := fun x y => by
    rw [inner_eq_integral_of_ae .rfl (hW y).1, inner_eq_integral_of_ae (hW x).1 .rfl]
    simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_right, inner_smul_left,
      RCLike.conj_ofReal]
  obtain ⟨B, hB, hBn, hBf⟩ := exists_inverse_of_perturbation J W hWs hC (fun y => (hW y).2) hc
  refine ⟨B, hB, hBn, fun f => ?_⟩
  obtain ⟨y, hy, hyT⟩ := hBf f
  rw [hy]
  refine ⟨G y, hG y, fun v dv hv => ?_⟩
  obtain ⟨x, hx⟩ := hJV _ _ hv
  have e1 : ∀ {a : Lp 𝕜 2 (volume : Measure (Config n))} {w : (Config n) → 𝕜}, a =ᵐ[volume] w →
      ⟪J x, a⟫_𝕜 = ∫ z, ⟪v z, w z⟫_𝕜 := inner_eq_integral_of_ae hx
  have h1 := hyT x
  rw [e1 .rfl, e1 (hW y).1, e1 .rfl, hin hv (hG y) hx .rfl,
    integral_finsetSum _ fun i _ => (L2.integrable_inner (𝕜 := 𝕜) ((hv.memLp_gradient i).toLp _)
      (((hG y).memLp_gradient i).toLp _)).congr <| by
        filter_upwards [(hv.memLp_gradient i).coeFn_toLp, ((hG y).memLp_gradient i).coeFn_toLp]
          with x h1 h2
        rw [h1, h2]] at h1
  rw [← h1]
  push_cast
  ring

/-- A solution of the equation of forms is in `H²`. -/
lemma IsSpatialSolution.hasH2Laplacian {c : ℝ} {u f : (Config n) → ℂ}
    {g : (Fin n × Fin 3) → (Config n) → ℂ} (h : IsSpatialSolution mol c f u g) (hf : MemLp f 2 volume) :
    HasH2Laplacian u g fun y =>
      (2 * c) • u y - (2 : ℝ) • spatialAttraction mol y • u y - (2 : ℝ) • f y := by
  have hu := h.hasH1Gradient
  have hVu : MemLp (fun x => spatialAttraction mol x • u x) 2 volume := by
    simpa only [spatialAttraction, neg_smul, Pi.neg_def] using (hu.memLp_coulombEnergy_smul (mol := mol)).neg
  have h1 := hu.memLp.const_smul (2 * c)
  have h2 := hVu.const_smul (2 : ℝ)
  have h3 := hf.const_smul (2 : ℝ)
  refine ⟨hu, (h1.sub h2).sub h3, fun η hη => ?_⟩
  have h4 := h.form _ _ (hη.hasH1Gradient.clm (RCLike.ofRealCLM (K := ℂ)))
  have e1 : ∀ (r : ℝ) (a : ℂ), ⟪RCLike.ofRealCLM (K := ℂ) r, a⟫_ℂ = r • a := fun r a => by
    rw [RCLike.ofRealCLM_apply, RCLike.inner_apply, RCLike.conj_ofReal,
      RCLike.real_smul_eq_coe_mul, mul_comm]
  simp only [e1] at h4
  have e2 : ∫ z, Δ η z • u z = -∑ i, ∫ z, partialDeriv i η z • g i z := by
    simp only [laplacian_eq_sum_partialDeriv hη.smooth, Finset.sum_smul]
    rw [integral_finsetSum _ fun i _ => L2Limit.integrable_smul
      ((hη.partialDeriv i).partialDeriv i).memLp hu.memLp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hu.weak _ (hη.partialDeriv i) i
  have j1 : Integrable fun z => (2 * c) • η z • u z :=
    (L2Limit.integrable_smul hη.memLp hu.memLp).smul (2 * c)
  have j2 : Integrable fun z => (2 : ℝ) • η z • spatialAttraction mol z • u z :=
    (L2Limit.integrable_smul hη.memLp hVu).smul (2 : ℝ)
  have j3 : Integrable fun z => (2 : ℝ) • η z • f z :=
    (L2Limit.integrable_smul hη.memLp hf).smul (2 : ℝ)
  have j4 : Integrable fun z => (2 * c) • η z • u z - (2 : ℝ) • η z • spatialAttraction mol z • u z :=
    j1.sub j2
  have e3 : ∫ z, η z • ((2 * c) • u z - (2 : ℝ) • spatialAttraction mol z • u z - (2 : ℝ) • f z) =
      (2 * c) • (∫ z, η z • u z) - (2 : ℝ) • (∫ z, η z • spatialAttraction mol z • u z) -
        (2 : ℝ) • ∫ z, η z • f z := by
    rw [← integral_smul, ← integral_smul, ← integral_smul, ← integral_sub j1 j2,
      ← integral_sub j4 j3]
    exact integral_congr_ae (ae_of_all _ fun z => by module)
  rw [e2, e3, ← h4]
  simp only [RCLike.real_smul_eq_coe_mul]
  push_cast
  ring


end Fractional.Trimer
end MolecularGround
