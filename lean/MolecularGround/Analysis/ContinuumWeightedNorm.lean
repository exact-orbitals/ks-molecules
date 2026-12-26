module

public import MolecularGround.Analysis.ContinuumWeightedDomainTest
public import MolecularGround.Analysis.ContinuumWeakRadialKinetic
public import MolecularGround.Analysis.ContinuumWeightedPrincipalIdentity

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The weighted function `exp(μ/2) v` is in `H¹`, with the product rule for its gradient. -/
theorem continuumWeightedState_exists
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (hV : ∀ (f : R3→ℂ) (g : Fin 3→R3→ℂ), HasH1Gradient f g → ∃ u : H, J none u =ᵐ[volume] f)
    (μ : ℝ→ℝ) (hm : ContDiff ℝ ∞ μ)
    (R B M : ℝ) (hR : 0<R) (hM : 0≤M)
    (hflatμ : ∀ t<R, μ t=μ 0)
    (hB : ∀ t, μ t≤B) (hμ : ∀ t, |deriv μ t|≤M)
    (v : H) : ∃ u : H,
      (J none u =ᵐ[volume] fun x => (Real.exp (μ ‖x‖):ℂ)*J none v x) ∧
      (∀ i : Fin 3, J (some i) u =ᵐ[volume] fun x =>
        (Real.exp (μ ‖x‖):ℂ)*(J (some i) v x+(deriv μ ‖x‖:ℝ)*(continuumDirection x i:ℂ)*J none v x)) := by
  let μ₂ : ℝ→ℝ := fun t => μ t/2
  have hm₂ : ContDiff ℝ ∞ μ₂ := hm.div_const 2
  have hder (t : ℝ) : deriv μ₂ t=deriv μ t/2 :=
    ((hm.differentiable (by simp) t).hasDerivAt.div_const 2).deriv
  obtain ⟨u,hu⟩ := continuumWeightedDomainTest_exists J hG hV μ₂ (fun _ => 0) hm₂ contDiff_const R (B/2) (M/2) 0 hR (by positivity) le_rfl
    (fun t ht => by change μ t/2=μ 0/2; rw [hflatμ t ht]) (fun t ht => rfl)
    (fun t => by change μ t/2≤B/2; linarith [hB t])
    (fun t => by rw [hder,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]; linarith [hμ t])
    (fun t => by simp) v
  have hExp (t : ℝ) : Real.exp (μ₂ t)^2=Real.exp (μ t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    unfold μ₂
    norm_num
    ring
  refine ⟨u,?_,?_⟩
  · filter_upwards [hu] with x hx
    have h := congrFun hx none
    simp only [continuumWeightedTestJet,sub_self,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at h
    have hs := congrArg star h
    simp only [star_star,star_mul,star_pow,Complex.star_def,Complex.conj_ofReal,Complex.conj_conj] at hs
    rw [← Complex.ofReal_pow,hExp] at hs
    simpa only [mul_comm] using hs
  · intro i
    filter_upwards [hu] with x hx
    have h := congrFun hx (some i)
    simp only [continuumWeightedTestJet,sub_self,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,deriv_const,mul_zero,add_zero] at h
    have hs := congrArg star h
    simp only [star_star,star_mul,star_pow,star_add,Complex.star_def,map_mul,map_add,Complex.conj_ofReal,Complex.conj_conj] at hs
    rw [← Complex.ofReal_pow,hExp,hder] at hs
    have htwo : (starRingEnd ℂ) (2:ℂ)=2 := by
      change (starRingEnd ℂ) ((2:ℕ):ℂ)=((2:ℕ):ℂ)
      exact map_natCast _ _
    rw [htwo] at hs
    push_cast at hs ⊢
    convert hs using 1
    ring

end MolecularGround

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Reduced radial and angular kinetic norm sums recover the H¹
kinetic seminorm exactly, by the physical weak radial cancellation. -/
theorem continuumReducedKinetic_integral
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u)) (u : H) :
    let g := fun i : Fin 3 => fun x => J (some i) u x
    let f := fun x => J none u x
    (∫ x, ‖continuumWeakReducedRadialJet f g x‖^2+
      ((∑ i : Fin 3,‖g i x‖^2)-‖continuumWeakRadialJet g x‖^2))=
      ∑ i : Fin 3,‖J (some i) u‖^2 := by
  intro g f
  have h : HasH1Gradient f g := hG u
  have hD := (continuumWeakReducedRadialJet_memLp h).integrable_norm_pow two_ne_zero
  have hR := (continuumWeakRadialJet_memLp h).integrable_norm_pow two_ne_zero
  have hS : Integrable (fun x => ∑ i : Fin 3,‖g i x‖^2) :=
    integrable_finsetSum _ fun i _ => ((h.memLp_gradient i).integrable_norm_pow two_ne_zero)
  have he : (∫ x, ‖continuumWeakReducedRadialJet f g x‖^2+
      ((∑ i : Fin 3,‖g i x‖^2)-‖continuumWeakRadialJet g x‖^2)) =
      (∫ x, ‖continuumWeakReducedRadialJet f g x‖^2)+
      (∫ x, (∑ i : Fin 3,‖g i x‖^2)-‖continuumWeakRadialJet g x‖^2) := by
    exact integral_add hD (hS.sub hR)
  rw [he]
  have he' : (∫ x, (∑ i : Fin 3,‖g i x‖^2)-‖continuumWeakRadialJet g x‖^2) =
    (∫ x, ∑ i : Fin 3,‖g i x‖^2)-(∫ x,‖continuumWeakRadialJet g x‖^2) := integral_sub hS hR
  rw [he',continuumWeakReducedRadialJet_normSq h]
  ring_nf
  calc
    _ = ∑ i : Fin 3,∫ x, ‖g i x‖^2 := integral_finsetSum _ (fun i _ => (h.memLp_gradient i).integrable_norm_pow two_ne_zero)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Lp.norm_def,toReal_eLpNorm_sq (Lp.memLp _)]

end MolecularGround


