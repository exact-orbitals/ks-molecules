module

public import MolecularGround.Analysis.ContinuumSobolevMultiplier

/-! H¹ unit-modulus test multipliers have bounded inverses on the same domain. -/

open MeasureTheory Filter
open scoped InnerProductSpace ContDiff ENNReal

@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMultiplier_inverse_generic {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (J : H →L[ℂ] ContinuumL2) (hJ : Function.Injective J)
    (P Q : H →L[ℂ] H) (a b : R3 → ℂ)
    (hP : ∀ u, J (P u)=ᵐ[volume] (fun x => a x*J u x))
    (hQ : ∀ u, J (Q u)=ᵐ[volume] (fun x => b x*J u x))
    (h : ∀ x, a x*b x=1) : IsUnit P := by
  have hPQ : P*Q=1 := by
    ext1 u
    apply hJ
    apply Lp.ext
    filter_upwards [hP (Q u),hQ u] with x hx hy
    change J (P (Q u)) x=J u x
    rw [hx,hy,← mul_assoc,h,one_mul]
  have hQP : Q*P=1 := by
    ext1 u
    apply hJ
    apply Lp.ext
    filter_upwards [hQ (P u),hP u] with x hx hy
    change J (Q (P u)) x=J u x
    rw [hx,hy,← mul_assoc,mul_comm (b x),h,one_mul]
  exact ⟨⟨P,Q,hPQ,hQP⟩,rfl⟩

end MolecularGround
