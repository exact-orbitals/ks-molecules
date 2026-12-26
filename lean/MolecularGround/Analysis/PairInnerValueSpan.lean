module
public import MolecularGround.Analysis.PairProjectedEquation
open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- A second coefficient and all its tag derivatives can be expressed in
finitely many values. -/
theorem SecondExpansion.exists_innerValueSpan (E : SecondExpansion B W slow)
    (i : A.FullIndex) (s : ℕ) (l₀ : ℝ) :
    ∃ N : ℕ, ∃ w : Fin N → Config 1 → ℂ, ∃ c : Fin N → Config 1 → ℂ,
      (∀ a, ∃ l U, U∈({0}ᶜ:Set (Config 1)) ∧ w a=(E.F i s).value l U) ∧
      (∀ a, ContDiffOn ℝ ∞ (c a) ({0}ᶜ:Set (Config 1))) ∧
      ∀ U∈({0}ᶜ:Set (Config 1)), ∀ y, E.innerTerm i s l₀ y U=∑ a,c a U*w a y := by
  obtain ⟨G,hG,hchoose,heq⟩ := (E.regular i s).exists_value_rebase
  let c (a : Fin G.size) := seriesTerm (tagExponent mol 1 slow.rate) ((i.1:ℤ)-(s:ℤ))
    (fun l U=>G.factor l U a) l₀
  refine ⟨G.size,G.space,c,fun a=>?_ ,fun a=>?_,fun U hU y=>?_⟩
  · obtain ⟨l,U,hU,hw,-⟩ := hchoose a
    exact ⟨l,U,hU,hw⟩
  · have hγ := isConeExponent_tagExponent mol 1 slow.rate isDirectionCone_single (by decide)
    have h1 : ∀ U∈({0}ᶜ:Set (Config 1)),‖U‖≠0 :=
      fun U hU=>norm_ne_zero_iff.2 (hγ.cone.ne_zero U hU)
    have h2 : ContDiffOn ℝ ∞ (fun U : Config 1=>l₀+Real.log ‖U‖) ({0}ᶜ:Set (Config 1)) :=
      contDiffOn_const.add hγ.cone.contDiffOn_log_norm
    have h3 : ContDiffOn ℝ ∞ (fun U : Config 1=>
      Real.exp (-(l₀*tagExponent mol 1 slow.rate U))*‖U‖^((((i.1:ℤ)-(s:ℤ):ℤ):ℝ) - tagExponent mol 1 slow.rate U))
      ({0}ᶜ:Set (Config 1)) :=
      (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hγ.smooth).neg).mul
        (hγ.cone.contDiffOn_norm.rpow (contDiffOn_const.sub hγ.smooth) h1)
    have h4 : ContDiffOn ℝ ∞ (fun U : Config 1=>∑ p : Fin (G.logDegree+1),
      ((l₀+Real.log ‖U‖)^(p:ℕ):ℝ) • G.coeff a p U) ({0}ᶜ:Set (Config 1)) :=
      ContDiffOn.sum fun p _ => (h2.pow (p:ℕ)).smul (hG.smooth a p)
    exact h3.smul h4
  · rw [E.innerTerm_at,←heq _ _ hU,G.value_eq,Finset.smul_sum]
    simp only [c,seriesTerm,innerAmplitude,smul_mul_assoc]

/-- On the open cone the exact tag differential is a linear combination of
the same evaluated vectors (with differentiated scalar factors). -/
theorem SecondExpansion.innerValueSpan_differential (E : SecondExpansion B W slow)
    (i : A.FullIndex) (s : ℕ) (l₀ : ℝ)
    {N : ℕ} {w : Fin N → Config 1 → ℂ} {c : Fin N → Config 1 → ℂ}
    (hc : ∀ a, ContDiffOn ℝ ∞ (c a) ({0}ᶜ:Set (Config 1)))
    (h : ∀ U∈({0}ᶜ:Set (Config 1)), ∀ y, E.innerTerm i s l₀ y U=∑ a,c a U*w a y)
    (p : ℕ) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) (y : Config 1) :
    tagDifferential slow.rate p (E.innerTerm i s l₀ y) U =
      ∑ a, tagDifferential slow.rate p (c a) U*w a y := by
  have he : E.innerTerm i s l₀ y =ᶠ[𝓝 U] fun V=>∑ a,c a V*w a y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hU] with V hV
    exact h V hV y
  have hd : fderiv ℝ (E.innerTerm i s l₀ y) U = fderiv ℝ (fun V=>∑ a,c a V*w a y) U := he.fderiv_eq
  have hl := (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds
  have hv := he.eq_of_nhds
  calc
    _ = tagDifferential slow.rate p (fun V=>∑ a,c a V*w a y) U := by
      unfold tagDifferential
      rw [hd,hl,hv]
    _ = _ := tagDifferential_sum_mul slow.rate p _ isClosed_singleton.isOpen_compl hU (fun a _=>hc a)

end PairConeInitial
end MolecularGround
