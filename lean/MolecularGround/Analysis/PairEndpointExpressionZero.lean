module
public import MolecularGround.Analysis.PairEndpointExpressionAlgebra
open Filter Topology Metric Polynomial
@[expose] public noncomputable section
namespace MolecularGround
namespace PairEndpointExpression
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a₀ : E}

/-- Uniformity in both logs follows from a finite interpolation grid.
No radius is inferred from pointwise convergence across a continuum
of free logarithms. -/
theorem zero_both_logs (G : PairEndpointExpression E a₀)
    (he : ∃ R>0,∀ a u,‖a-a₀‖<R → 0<u → u<R → ∀ τ,G.eval a u τ (Real.log u)=0) :
    ∃ R>0,∀ a u,‖a-a₀‖<R → 0<u → u<R → ∀ τ l,G.eval a u τ l=0 := by
  let K := Finset.univ.sup G.tauPower
  have hK (j : Fin G.size) : G.tauPower j≤K := Finset.le_sup (Finset.mem_univ j)
  choose r hr hre using fun j : Fin (K+1)=>G.zero_independent he (j.val:ℝ)
  obtain ⟨R,hR,hRr⟩ := JointLaurentSection.finite_common_radius r hr
  refine ⟨R,hR,fun a u ha hu huR τ l=>?_⟩
  let P : Polynomial ℂ := ∑ j : Fin G.size,
    Polynomial.C ((G.angular j a*(u^G.power j*l^G.logPower j)) • G.analytic j (a,u)) *
      Polynomial.X^G.tauPower j
  have hP : P.natDegree≤K := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hK j)
  have heval (x : ℝ) : G.eval a u x l=P.eval (x:ℂ) := by
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X,eval,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun j _=>by ring
  have hPz : ∀ j∈Finset.range (K+1),P.eval (j:ℂ)=0 := by
    intro j hj
    rw [←Complex.ofReal_natCast,←heval]
    exact hre ⟨j,Finset.mem_range.1 hj⟩ a u (ha.trans_le (hRr _)) hu (huR.trans_le (hRr _)) l
  have hd : P.degree < ((Finset.range (K+1)).card : WithBot ℕ) := by
    simp only [Finset.card_range]
    exact lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.1 hP) (by exact_mod_cast Nat.lt_succ_self K)
  have hPzero : P=0 := by
    calc
      P=Lagrange.interpolate (Finset.range (K+1)) (fun n : ℕ=>(n:ℂ)) (fun n=>P.eval (n:ℂ)) :=
        Lagrange.eq_interpolate (s:=Finset.range (K+1)) (v:=fun n : ℕ=>(n:ℂ))
          (f:=P) (pairTauGrid_inj K) hd
      _=0 := by
        rw [Lagrange.interpolate_apply]
        exact Finset.sum_eq_zero fun j hj=>by rw [hPz j hj]; simp
  rw [heval,hPzero,Polynomial.eval_zero]

end PairEndpointExpression
end MolecularGround
