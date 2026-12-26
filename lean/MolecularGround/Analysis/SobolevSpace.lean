module

public import MolecularGround.Analysis.BoundedGradient
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Hilbert space `H¹(ℝ³)`

The functions in `H¹(ℝ³)` with values in `𝕜` form a Hilbert space (`exists_sobolevSpace`): the
closed space of the pairs of a function and its weak gradient in `L²`. The embedding into `L²` is
injective, because a function has only one weak gradient.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {𝕜 : Type} [RCLike 𝕜]

variable (𝕜) in
/-- A real test function as an element of `L²`. -/
def IsTest.toLp {η : R3 → ℝ} (hη : IsTest η) : Lp 𝕜 2 (volume : Measure R3) :=
  MemLp.toLp (fun x => (η x : 𝕜)) hη.memLp.ofReal

lemma IsTest.inner_toLp {η : R3 → ℝ} (hη : IsTest η) {y : Lp 𝕜 2 (volume : Measure R3)}
    {w : R3 → 𝕜} (hw : y =ᵐ[volume] w) : ⟪hη.toLp 𝕜, y⟫_𝕜 = ∫ x, η x • w x := by
  rw [IsTest.toLp, inner_eq_integral_of_ae hη.memLp.ofReal.coeFn_toLp hw]
  simp only [RCLike.inner_apply, RCLike.conj_ofReal, RCLike.real_smul_eq_coe_mul, mul_comm]

variable (𝕜) in
/-- The functions in `H¹(ℝ³)` with their gradients. -/
def sobolevSpace :
    Submodule 𝕜 (WithLp 2 (Lp 𝕜 2 (volume : Measure R3) ×
      PiLp 2 fun _ : Fin 3 => Lp 𝕜 2 (volume : Measure R3))) where
  carrier := {y | ∀ (η : R3 → ℝ) (hη : IsTest η) (i : Fin 3),
    ⟪(hη.partialDeriv i).toLp 𝕜, y.fst⟫_𝕜 = -⟪hη.toLp 𝕜, y.snd i⟫_𝕜}
  add_mem' := fun h h' η hη i => by
    simp only [WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, inner_add_right, h η hη i,
      h' η hη i, neg_add]
  zero_mem' := fun η hη i => by simp
  smul_mem' := fun c y h η hη i => by
    simp only [WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, inner_smul_right, h η hη i,
      mul_neg]

lemma isClosed_sobolevSpace :
    IsClosed (sobolevSpace 𝕜 : Set (WithLp 2 (Lp 𝕜 2 (volume : Measure R3) ×
      PiLp 2 fun _ : Fin 3 => Lp 𝕜 2 (volume : Measure R3)))) := by
  have h : (sobolevSpace 𝕜 : Set (WithLp 2 (Lp 𝕜 2 (volume : Measure R3) ×
      PiLp 2 fun _ : Fin 3 => Lp 𝕜 2 (volume : Measure R3)))) =
      ⋂ (η : R3 → ℝ) (hη : IsTest η) (i : Fin 3), {y |
        ⟪(hη.partialDeriv i).toLp 𝕜, y.fst⟫_𝕜 =
          -⟪hη.toLp 𝕜, y.snd i⟫_𝕜} := by
    ext y
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun η => isClosed_iInter fun hη => isClosed_iInter fun i =>
    isClosed_eq (innerSL 𝕜 _ ∘L WithLp.fstL 2 𝕜 _ _).continuous
      (innerSL 𝕜 (hη.toLp 𝕜) ∘L PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Fin 3 => Lp 𝕜 2 volume) i ∘L
        WithLp.sndL 2 𝕜 (Lp 𝕜 2 volume) (PiLp 2 fun _ : Fin 3 => Lp 𝕜 2 volume)).continuous.neg

instance : CompleteSpace (sobolevSpace 𝕜) := isClosed_sobolevSpace.completeSpace_coe

/-- A function in `H¹` as an element of the Hilbert space. -/
def HasH1Gradient.toSobolev {f : R3 → 𝕜} {g : Fin 3 → R3 → 𝕜} (h : HasH1Gradient f g) :
    sobolevSpace 𝕜 :=
  ⟨WithLp.toLp 2 (h.memLp.toLp f, WithLp.toLp 2 fun i => (h.memLp_gradient i).toLp (g i)),
    fun η hη i => ((hη.partialDeriv i).inner_toLp h.memLp.coeFn_toLp).trans
      ((h.weak η hη i).trans
        (congrArg _ (hη.inner_toLp (h.memLp_gradient i).coeFn_toLp).symm))⟩

lemma hasH1Gradient_sobolevSpace (y : sobolevSpace 𝕜) :
    HasH1Gradient y.1.fst fun i => y.1.snd i where
  memLp := Lp.memLp _
  memLp_gradient i := Lp.memLp _
  weak η hη i := by
    have h := y.2 η hη i
    rwa [(hη.partialDeriv i).inner_toLp .rfl, hη.inner_toLp .rfl] at h

variable (𝕜) in
/-- The embedding into `L²`. -/
def sobolevEmbedding : sobolevSpace 𝕜 →L[𝕜] Lp 𝕜 2 (volume : Measure R3) :=
  (WithLp.fstL 2 𝕜 _ _) ∘L (sobolevSpace 𝕜).subtypeL

lemma sobolevEmbedding_injective : Function.Injective (sobolevEmbedding 𝕜) := fun y y' h => by
  have h1 : y.1.fst = y'.1.fst := h
  refine Subtype.ext ((WithLp.ofLp_injective 2) (Prod.ext h1 (PiLp.ext fun i => Lp.ext ?_)))
  exact (hasH1Gradient_sobolevSpace y).gradient_ae_eq (hasH1Gradient_sobolevSpace y')
    (.of_eq (by rw [h1])) i

lemma HasH1Gradient.toSobolev_eq {f : R3 → 𝕜} {g : Fin 3 → R3 → 𝕜} (h : HasH1Gradient f g)
    {y : sobolevSpace 𝕜} (hy : sobolevEmbedding 𝕜 y =ᵐ[volume] f) : y = h.toSobolev :=
  sobolevEmbedding_injective (Lp.ext (hy.trans h.memLp.coeFn_toLp.symm))

variable (𝕜) in
/-- **The space `H¹(ℝ³)`** is a Hilbert space `V` with an injective embedding `J` into `L²`. -/
lemma exists_sobolevSpace :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace 𝕜 V) (_ : CompleteSpace V)
      (J : V →L[𝕜] Lp 𝕜 2 (volume : Measure R3)), Function.Injective J ∧
      (∀ y, ∃ g, HasH1Gradient (J y) g) ∧ (∀ f g, HasH1Gradient f g → ∃ y, J y =ᵐ[volume] f) ∧
      ∀ {y y' f f' g g'}, HasH1Gradient f g → HasH1Gradient f' g' → J y =ᵐ[volume] f →
        J y' =ᵐ[volume] f' →
        ⟪y, y'⟫_𝕜 = (∫ x, ⟪f x, f' x⟫_𝕜) + ∫ x, ∑ i, ⟪g i x, g' i x⟫_𝕜 := by
  refine ⟨sobolevSpace 𝕜, inferInstance, inferInstance, inferInstance, sobolevEmbedding 𝕜,
    sobolevEmbedding_injective, fun y => ⟨_, hasH1Gradient_sobolevSpace y⟩,
    fun f g h => ⟨h.toSobolev, h.memLp.coeFn_toLp⟩, fun {y y' f f' g g'} h h' hy hy' => ?_⟩
  rw [h.toSobolev_eq hy, h'.toSobolev_eq hy',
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

end MolecularGround
