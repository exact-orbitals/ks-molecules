module
public import MolecularGround.Analysis.PairTwoLogEndpointShift
public import MolecularGround.Analysis.PairRightShiftAlgebra
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two independent logarithms are shifted in a local right-end
chart. The normalized physical factor exp(λκ) is handled separately.
One chart is valid for all τ and λ, not just fixed numerical values. -/
def IsPairRightShiftChart (f : E×ℝ→ℝ→ℂ) (T : ℝ)
    (a₀ : E) {A : ℕ} (G : Fin (A+1)→JointLaurentSection E ℂ a₀) : Prop :=
  ∃ R>0,∀ a u,‖a-a₀‖<R → 0<u → u<R → ∀ τ : ℝ,
    f (a,T*(1-u)) τ=twoLogShift G a u τ 0

lemma IsPairBoundedAdmissiblePolynomial.exists_rightShiftCharts {V : Set E} {T : ℝ}
    {f : E×ℝ→ℝ→ℂ} {q : ℤ} (hV : IsOpen V) (hT : 0<T)
    (hf : IsPairBoundedAdmissiblePolynomial V T f q) :
    ∃ A M : ℕ,∀ a₀∈V,∃ G : Fin (A+1)→JointLaurentSection E ℂ a₀,
      (∀ j k,(G j).logPower k≤M) ∧ IsPairRightShiftChart f T a₀ G := by
  obtain ⟨A,M,g,hg,he⟩ := hf
  refine ⟨A,M,fun a₀ ha₀=>?_⟩
  choose G hM hG using fun j : Fin (A+1)=>(hg j).2 a₀ ha₀
  have hz (j : Fin (A+1)) : ∃ r>0,∀ a u,‖a-a₀‖<r → 0<u → u<r →
      g j (a,T*(1-u))=(G j).eval a u := by
    obtain ⟨r,hr,hh⟩ := Metric.mem_nhdsWithin_iff.1 (hG j)
    refine ⟨r,hr,fun a u ha hu hur=>?_⟩
    change (a,u) ∈ {p | g j (p.1,T*(1-p.2))=(G j).eval p.1 p.2}
    apply hh
    refine ⟨?_,hu⟩
    rw [mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_zero,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hu]
    exact max_lt ha hur
  choose r hr hrr using hz
  obtain ⟨R,hR,hRr⟩ := JointLaurentSection.finite_common_radius r hr
  obtain ⟨S,hS,hSV⟩ := Metric.isOpen_iff.1 hV a₀ ha₀
  let Q := min 1 (min R S)
  have hQ : 0<Q := lt_min zero_lt_one (lt_min hR hS)
  refine ⟨G,hM,Q,hQ,fun a u ha hu huQ τ=>?_⟩
  have haV : a∈V := hSV (mem_ball.2 (by rw [dist_eq_norm]; exact ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hu1 : u<1 := huQ.trans_le (min_le_left _ _)
  have ht : T*(1-u)∈Set.Ioo 0 T := by
    constructor
    · exact mul_pos hT (sub_pos.2 hu1)
    · nlinarith
  rw [he a haV _ ht]
  unfold twoLogShift
  simp only [add_zero]
  refine Finset.sum_congr rfl fun j _=>?_ 
  rw [hrr j a u (ha.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (hRr j))))
    hu (huQ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (hRr j))))]
  rfl

open Polynomial

/-- Equality for every real log implies equality of the individual
coefficient functions; this step never differentiates a pointwise
infinite series. -/
lemma pair_finite_log_coeff_eq {A : ℕ} {f g : Fin (A+1)→ℂ}
    (he : ∀ l : ℝ,(∑ j,l^j.val • f j)=(∑ j,l^j.val • g j)) :
    ∀ j,f j=g j := by
  let P : Polynomial ℂ := ∑ j : Fin (A+1),Polynomial.C (f j)*Polynomial.X^j.val
  let Q : Polynomial ℂ := ∑ j : Fin (A+1),Polynomial.C (g j)*Polynomial.X^j.val
  have hpq : P=Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q
      ((Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_)
    rintro _ ⟨l,rfl⟩
    change P.eval (l:ℂ) = Q.eval (l:ℂ)
    simp only [P,Q,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    have hh := he l
    simp only [Complex.real_smul,Complex.ofReal_pow] at hh
    simpa only [mul_comm] using hh
  intro j
  have h := congrArg (fun p : Polynomial ℂ=>p.coeff j.val) hpq
  simp only [P,Q,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow] at h
  have hf : (∑ i : Fin (A+1),if j.val=i.val then f i else 0)=f j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Ne.symm (Fin.val_ne_of_ne hb)]
    · simp
  have hg : (∑ i : Fin (A+1),if j.val=i.val then g i else 0)=g j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Ne.symm (Fin.val_ne_of_ne hb)]
    · simp
  simpa only [hf,hg] using h

end MolecularGround
