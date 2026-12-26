module
public import MolecularGround.Analysis.PairRightShiftCalculus
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace JointLaurentSection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a₀ : E}

def constMulSection (G : JointLaurentSection E ℂ a₀) (c : ℂ) :
    JointLaurentSection E ℂ a₀ :=
  ⟨G.size,G.angular,G.angular_smooth,fun j p=>c*G.analytic j p,
    fun j=>analyticAt_const.mul (G.analytic_at j),G.power,G.logPower⟩

/-- A zero residual germ remains zero on every independent
log branch throughout a smaller common tube. -/
theorem zero_shift (G : JointLaurentSection E ℂ a₀)
    (he : ∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a₀,0),G.eval p.1 p.2=0) :
    ∃ q>0,∀ a u,‖a-a₀‖<q → 0<u → u<q → ∀ l,G.evalWithLog a u l=0 := by
  let H : JointLaurentSection E ℂ a₀ :=
    ofIndex (ι:=Empty) (fun j=>j.elim) (fun j=>j.elim) (fun j=>j.elim) (fun j=>j.elim)
      (fun j=>j.elim) (fun j=>j.elim)
  have hHz (a : E) (u l : ℝ) : H.evalWithLog a u l=0 := by
    dsimp only [H]
    rw [evalWithLog_ofIndex]
    simp
  have hH : ∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a₀,0),(0:ℂ)=H.eval p.1 p.2 :=
    .of_forall fun p=> (hHz p.1 p.2 (Real.log p.2)).symm
  obtain ⟨q,hq,h⟩ := G.evalWithLog_eventuallyEq H (f:=fun _=>0)
    (he.mono fun p hp=>hp.symm) hH
  exact ⟨q,hq,fun a u ha hu hu' l=>(h a u ha hu hu' l).trans (hHz a u l)⟩

end JointLaurentSection
end MolecularGround
