module
public import MolecularGround.Analysis.WordDerivativeNorm
public import Mathlib.Analysis.Calculus.Taylor
open Metric Filter Topology
open scoped BigOperators ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex multilinear extension of a real Cartesian multilinear map with complex output. -/
def complexMultilinearLift {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ ι) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => EuclideanSpace ℂ ι) ℂ :=
  ∑ p : Fin n → ι,
    (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (A (fun j => EuclideanSpace.single (p j) 1))).compContinuousLinearMap
      (fun j => EuclideanSpace.proj (p j))

lemma complexMultilinearLift_apply {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ ι) ℂ)
    (v : Fin n → EuclideanSpace ℂ ι) :
    complexMultilinearLift A v =
      ∑ p : Fin n→ι, (∏ j, v j (p j))*A (fun j => EuclideanSpace.single (p j) 1) := by
  simp [complexMultilinearLift,ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousMultilinearMap.mkPiRing_apply,
    smul_eq_mul]

lemma complexMultilinearLift_real {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ ι) ℂ)
    (v : Fin n → EuclideanSpace ℝ ι) :
    complexMultilinearLift A (fun j => realEmbed (v j)) = A v := by
  rw [complexMultilinearLift_apply]
  have hv : v = fun j => ∑ i : ι, (v j i) • EuclideanSpace.single i (1:ℝ) := by
    funext j
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [hv,A.map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [A.map_smul_univ]
  simp [Complex.real_smul,Complex.ofReal_prod]

lemma complexMultilinearLift_norm_le {n : ℕ}
    {A : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ ι) ℂ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ p : Fin n→ι, ‖A (fun j => EuclideanSpace.single (p j) 1)‖ ≤ M) :
    ‖complexMultilinearLift A‖ ≤ (Fintype.card ι:ℝ)^n*M := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [complexMultilinearLift_apply]
  apply (norm_sum_le _ _).trans
  have hb (p : Fin n→ι) : ‖(∏ j, v j (p j))*A (fun j => EuclideanSpace.single (p j) 1)‖ ≤
      (∏ j, ‖v j‖)*M := by
    rw [norm_mul,norm_prod]
    have hprod (s : Finset (Fin n)) : (∏ j ∈ s, ‖v j (p j)‖) ≤ ∏ j ∈ s, ‖v j‖ := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj,Finset.prod_insert hj]
        exact mul_le_mul (PiLp.norm_apply_le (v j) (p j)) ih (by positivity) (norm_nonneg _)
    exact mul_le_mul (hprod Finset.univ) (h p) (norm_nonneg _) (by positivity)
  calc
    _ ≤ ∑ _p : Fin n→ι, (∏ j, ‖v j‖)*M := Finset.sum_le_sum fun p _ => hb p
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]; ring

/-- Taylor series at the real origin, lifted as complex multilinear coefficients. -/
def complexTaylorSeries (f : EuclideanSpace ℝ ι → ℂ) :
    FormalMultilinearSeries ℂ (EuclideanSpace ℂ ι) ℂ :=
  fun n => complexMultilinearLift ((n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n f 0)

lemma complexTaylorSeries_real (f : EuclideanSpace ℝ ι → ℂ) (n : ℕ) (x : EuclideanSpace ℝ ι) :
    complexTaylorSeries f n (fun _ => realEmbed x) =
      (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 (fun _ => x) := by
  rw [complexTaylorSeries,complexMultilinearLift_real]
  rfl

lemma basis_iteratedFDeriv_word {f : EuclideanSpace ℝ ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (p : Fin n → ι) (x : EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ n f x (fun j => EuclideanSpace.single (p j) 1) =
      partialWord (List.ofFn p) f x := by
  generalize hw : List.ofFn p = w
  have he : w.length=n := hw ▸ List.length_ofFn
  subst n
  have hp : p = w.get := by
    funext j
    have h := congrArg (fun l : List ι => l[j.val]?) hw
    simpa using h
  rw [hp,partialWord_eq_iteratedFDeriv hf]
  rfl

lemma complexTaylorSeries_norm_le {f : EuclideanSpace ℝ ι → ℂ} (hf : ContDiff ℝ ∞ f)
    {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbound : ∀ w : List ι, ‖partialWord w f 0‖ ≤ M*D^w.length*(w.length.factorial:ℝ)) (n : ℕ) :
    ‖complexTaylorSeries f n‖ ≤ M*((Fintype.card ι:ℝ)*D)^n := by
  have hfac : 0 < (n.factorial:ℝ) := by positivity
  have hb : ∀ p : Fin n→ι, ‖((n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n f 0)
      (fun j => EuclideanSpace.single (p j) 1)‖ ≤ M*D^n := by
    intro p
    rw [ContinuousMultilinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 hfac.le),
      basis_iteratedFDeriv_word hf]
    have h := hbound (List.ofFn p)
    rw [List.length_ofFn] at h
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hfac.le)).trans_eq (by field_simp)
  have h := complexMultilinearLift_norm_le (mul_nonneg hM (pow_nonneg hD _)) hb
  change ‖complexTaylorSeries f n‖ ≤ _ at h
  rw [mul_pow]
  exact h.trans_eq (by ring)

end MolecularGround
