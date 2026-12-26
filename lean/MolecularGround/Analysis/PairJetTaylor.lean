module
public import MolecularGround.Analysis.PairJetCommute
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialTaylorCoeff (v : E) (f : E→ℝ) (n : ℕ) (x : E) : ℝ :=
  iteratedDeriv n (fun t : ℝ=>f (x+t•v)) 0/n.factorial

lemma directionalWord_const_mul {f : E→ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ∀ x∈U,AnalyticAt ℝ f x)
    (w : List E) (a : ℝ) :
    Set.EqOn (directionalWord w (fun x=>a*f x))
      (fun x=>a*directionalWord w f x) U := by
  induction w with
  | nil=>intro x hx; rfl
  | cons v w ih=>
    intro x hx
    have h := directionalWord_congrOn hU ih [v] hx
    change directionalDerivative v (directionalWord w (fun x=>a*f x)) x =
      directionalDerivative v (fun x=>a*directionalWord w f x) x at h
    change directionalDerivative v (directionalWord w (fun x=>a*f x)) x=a*directionalDerivative v (directionalWord w f) x
    rw [h]
    unfold directionalDerivative
    rw [fderiv_const_mul (analyticAt_directionalWord (hf x hx) w).differentiableAt]
    simp [smul_eq_mul]

/-- Commutation of every angular derivative word with the radial Taylor
coefficient operation. This is the angular derivative of a
coefficient as a function of direction, not a separate formal jet. -/
lemma directionalWord_radialTaylorCoeff {f : E→ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ∀ x∈U,AnalyticAt ℝ f x) (w : List E) (v : E) (n : ℕ) :
    Set.EqOn (directionalWord w (radialTaylorCoeff v f n))
      (radialTaylorCoeff v (directionalWord w f) n) U := by
  intro x hx
  have hcoeff : Set.EqOn (radialTaylorCoeff v f n)
      (fun x=>(n.factorial:ℝ)⁻¹*directionalWord (List.replicate n v) f x) U := by
    intro y hy
    unfold radialTaylorCoeff
    have he := iteratedDeriv_line_eq_directionalWord hU hf y v n 0 (by simpa using hy)
    rw [he,zero_smul,add_zero,div_eq_mul_inv,mul_comm]
  have h1 := directionalWord_congrOn hU hcoeff w hx
  have h2 := directionalWord_const_mul hU
    (fun y hy=>analyticAt_directionalWord (hf y hy) (List.replicate n v))
    w (n.factorial:ℝ)⁻¹ hx
  have h3 := directionalWord_commute_replicate hU hf w v n hx
  have he := iteratedDeriv_line_eq_directionalWord hU
    (fun y hy=>analyticAt_directionalWord (hf y hy) w) x v n 0 (by simpa using hx)
  rw [h1,h2]
  change (n.factorial:ℝ)⁻¹*directionalWord w (directionalWord (List.replicate n v) f) x=_
  rw [h3,radialTaylorCoeff,he,zero_smul,add_zero,div_eq_mul_inv,mul_comm]

/-- The true angular jet of analytic radial coefficients has geometric
growth at every angle in the analytic domain. -/
theorem directionalWord_radialTaylorCoeff_geometric {f : E→ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ∀ x∈U,AnalyticAt ℝ f x) {x : E} (hx : x∈U)
    (w : List E) (v : E) :
    ∃ A>0,∃ B>0,∀ n,‖directionalWord w (radialTaylorCoeff v f n) x‖≤A*B^n := by
  obtain ⟨A,hA,B,hB,h⟩ := directionalWord_coeff_geometric (v:=v) (hf x hx) w
  refine ⟨A,hA,B,hB,fun n=>?_⟩
  rw [directionalWord_radialTaylorCoeff hU hf w v n hx]
  exact h n

end MolecularGround
