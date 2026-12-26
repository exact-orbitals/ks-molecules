module
public import MolecularGround.Analysis.PairJetGeometric
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma directionalDerivative_line {f : E→ℝ} {x v : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x+t•v)) :
    deriv (fun s : ℝ=>f (x+s•v)) t=directionalDerivative v f (x+t•v) := by
  have hpath : HasDerivAt (fun s : ℝ=>x+s•v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact (hf.hasFDerivAt.comp_hasDerivAt t hpath).deriv

/-- Iterating the line derivative agrees with the directional word
on an open analytic patch, including derivatives of arbitrary finite
order. -/
lemma iteratedDeriv_line_eq_directionalWord {f : E→ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ∀ x∈U,AnalyticAt ℝ f x)
    (x v : E) (n : ℕ) :
    ∀ t, x+t•v∈U →
      iteratedDeriv n (fun s : ℝ=>f (x+s•v)) t =
        directionalWord (List.replicate n v) f (x+t•v) := by
  induction n with
  | zero=>intro t ht; rfl
  | succ n ih=>
    intro t ht
    rw [iteratedDeriv_succ]
    have hnear : ∀ᶠ s : ℝ in 𝓝 t, x+s•v∈U :=
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
        (hU.mem_nhds ht))
    have he : iteratedDeriv n (fun s : ℝ=>f (x+s•v)) =ᶠ[𝓝 t]
        fun s=>directionalWord (List.replicate n v) f (x+s•v) := by
      filter_upwards [hnear] with s hs
      exact ih s hs
    rw [he.deriv_eq,directionalDerivative_line
      (analyticAt_directionalWord (hf _ ht) _).differentiableAt]
    rfl

lemma directionalWord_commute_replicate {f : E→ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ∀ x∈U,AnalyticAt ℝ f x)
    (w : List E) (v : E) (n : ℕ) :
    Set.EqOn (directionalWord w (directionalWord (List.replicate n v) f))
      (directionalWord (List.replicate n v) (directionalWord w f)) U := by
  induction n with
  | zero=>intro x hx; rfl
  | succ n ih=>
    intro x hx
    change directionalWord w (directionalDerivative v (directionalWord (List.replicate n v) f)) x =
      directionalDerivative v (directionalWord (List.replicate n v) (directionalWord w f)) x
    have h1 := directionalWord_commute hU
      (fun y hy=>analyticAt_directionalWord (hf y hy) (List.replicate n v)) w v hx
    have h2 := directionalWord_congrOn hU ih [v] hx
    exact h1.trans h2

end MolecularGround
