module
public import MolecularGround.Analysis.JointLaurentSection
public import MolecularGround.Analysis.PairPhysicalPhase
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Interior local finite smooth-angular x analytic ratio section.
The angular factors need only be smooth, not analytic. -/
def IsSmoothAnalyticSectionAt (f : E×ℝ→F) (a₀ : E) (t₀ : ℝ) : Prop :=
  ∃ N : ℕ,∃ α : Fin N→E→ℝ,∃ h : Fin N→(E×ℝ)→F,
    (∀ j,ContDiffAt ℝ ∞ (α j) a₀) ∧
    (∀ j,AnalyticAt ℝ (h j) (a₀,t₀)) ∧
    f =ᶠ[𝓝 (a₀,t₀)] fun p=>∑ j,α j p.1 • h j p

/-- Endpoint class in the positive endpoint coordinate v. A lower
Laurent power bound is part of the class, needed for extraction at 0. -/
def IsSmoothLaurentSectionAt (f : E×ℝ→F) (a₀ : E) (pmin : ℤ) : Prop :=
  ∃ G : JointLaurentSection E F a₀,
    (∀ j,pmin≤G.power j) ∧
    ∃ δ>0,∀ a v,‖a-a₀‖<δ → 0<v → v<δ → f (a,v)=G.eval a v

/-- Common fractional endpoint phase u^κ has been removed from the
physical coefficient. The initial endpoint has nonnegative powers,
the final endpoint has some finite Laurent lower bound. -/
def IsPairAdmissibleRatio (V : Set E) (T : ℝ) (f : E×ℝ→F) (pmin : ℤ) : Prop :=
  (∀ a∈V,∀ t∈Set.Ioo 0 T,IsSmoothAnalyticSectionAt f a t) ∧
  (∀ a∈V,IsSmoothLaurentSectionAt f a pmin) ∧
  (∀ a∈V,∃ N : ℤ,IsSmoothLaurentSectionAt
    (fun p=>f (p.1,T*(1-p.2))) a N)

/-- All characteristic logs stay independent, with one finite degree
at each total order. This is the reduced (common u^κ removed) family. -/
def IsPairAdmissiblePolynomial (V : Set E) (T : ℝ) (f : E×ℝ→ℝ→F)
    (pmin : ℤ) : Prop :=
  ∃ K : ℕ,∃ g : Fin (K+1)→E×ℝ→F,
    (∀ j,IsPairAdmissibleRatio V T (g j) pmin) ∧
    ∀ a∈V,∀ t∈Set.Ioo 0 T,∀ τ : ℝ,
      f (a,t) τ=∑ j : Fin (K+1),τ^(j:ℕ) • g j (a,t)

/-- The exact reduced angular derivative in direction v after removing
u^κ: d_a C + (d_a κ) log u C. -/
def pairReducedAngular {m : ℕ} (D d : ℝ)
    (f : (Config m×Config 1)×ℝ→ℝ→ℂ)
    (v : Config m×Config 1) (p : (Config m×Config 1)×ℝ) (τ : ℝ) : ℂ :=
  fderiv ℝ (fun a=>f (a,p.2) τ) p.1 v +
    (fderiv ℝ (pairPhaseResidue D d) p.1 v*Real.log (1-D*p.2/d)) • f p τ

/-- The reduced ratio derivative multiplied by t. The phase derivative
is rational in t with only endpoint pole. -/
def pairReducedRatio {m : ℕ} (D d : ℝ)
    (f : (Config m×Config 1)×ℝ→ℝ→ℂ)
    (p : (Config m×Config 1)×ℝ) (τ : ℝ) : ℂ :=
  p.2 • deriv (fun t=>f (p.1,t) τ) p.2 -
    (p.2*pairPhaseResidue D d p.1/(d/D-p.2)) • f p τ

end MolecularGround
