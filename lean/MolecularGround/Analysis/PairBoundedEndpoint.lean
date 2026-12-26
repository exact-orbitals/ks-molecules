module
public import MolecularGround.Analysis.PairAdmissibleAlgebra
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A local finite Laurent-log expression with a specified degree in
the independent endpoint logarithm. No uniform Laurent valuation or
radius is demanded. -/
def HasLaurentLogBound (f : E×ℝ→F) (a₀ : E) (M : ℕ) : Prop :=
  ∃ G : JointLaurentSection E F a₀, (∀ j,G.logPower j≤M) ∧
    ∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a₀,0),f p=G.eval p.1 p.2

/-- The refined whole-cone bound. The same finite degree works at every
angular center, but the neighborhoods may depend on that center. -/
def HasRightLogBound (V : Set E) (T : ℝ) (f : E×ℝ→F) (M : ℕ) : Prop :=
  ∀ a∈V,HasLaurentLogBound (fun p=>f (p.1,T*(1-p.2))) a M

/-- Internal strengthened continuation class, needed to obtain a
single finite λ polynomial on the full angular cone after the shift. -/
def IsPairBoundedAdmissiblePolynomial (V : Set E) (T : ℝ) (f : E×ℝ→ℝ→F) (q : ℤ) : Prop :=
  ∃ K M : ℕ,∃ g : Fin (K+1)→E×ℝ→F,
    (∀ j,IsPairAdmissibleRatio V T (g j) q ∧ HasRightLogBound V T (g j) M) ∧
    ∀ a∈V,∀ t∈Set.Ioo 0 T,∀ τ : ℝ,f (a,t) τ=∑ j,τ^j.val • g j (a,t)

lemma IsPairBoundedAdmissiblePolynomial.admissible {V : Set E} {T : ℝ} {f : E×ℝ→ℝ→F} {q : ℤ}
    (hf : IsPairBoundedAdmissiblePolynomial V T f q) : IsPairAdmissiblePolynomial V T f q := by
  obtain ⟨K,M,g,hg,he⟩ := hf
  exact ⟨K,g,fun j=>(hg j).1,he⟩

namespace HasLaurentLogBound
variable {f g : E×ℝ→F} {a₀ : E} {M N : ℕ}

lemma mono (hf : HasLaurentLogBound f a₀ M) (h : M≤N) : HasLaurentLogBound f a₀ N := by
  obtain ⟨G,hG,he⟩ := hf
  exact ⟨G,fun j=>(hG j).trans h,he⟩

lemma congr (hf : HasLaurentLogBound f a₀ M)
    (he : ∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a₀,0),g p=f p) :
    HasLaurentLogBound g a₀ M := by
  obtain ⟨G,hG,h⟩ := hf
  exact ⟨G,hG,(he.and h).mono fun _ hp=>hp.1.trans hp.2⟩

lemma of_fintype {ι : Type*} [Fintype ι] {α : ι→E→ℝ} {h : ι→E×ℝ→F}
    {n : ι→ℤ} {k : ι→ℕ} (hk : ∀ j,k j≤M)
    (hα : ∀ j,ContDiffAt ℝ ∞ (α j) a₀) (hh : ∀ j,AnalyticAt ℝ (h j) (a₀,0))
    (hf : ∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a₀,0),
      f p=∑ j,(α j p.1*(p.2^n j*Real.log p.2^k j)) • h j p) :
    HasLaurentLogBound f a₀ M := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨Fintype.card ι,fun j=>α (e j),fun j=>hα _,fun j=>h (e j),fun j=>hh _,
    fun j=>n (e j),fun j=>k (e j)⟩,fun j=>hk _,hf.mono fun p hp=>hp.trans ?_⟩
  exact (e.sum_comp fun i => (α i p.1*(p.2^n i*Real.log p.2^k i)) • h i p).symm

lemma sum {ι : Type*} [Fintype ι] {f : ι→E×ℝ→F}
    (hf : ∀ i,HasLaurentLogBound (f i) a₀ M) :
    HasLaurentLogBound (fun p=>∑ i,f i p) a₀ M := by
  choose G hG he using hf
  refine of_fintype (ι:=Σ i,Fin (G i).size) (α:=fun j=>(G j.1).angular j.2)
    (h:=fun j=>(G j.1).analytic j.2) (n:=fun j=>(G j.1).power j.2)
    (k:=fun j=>(G j.1).logPower j.2) (fun j=>hG _ _)
    (fun j=>(G j.1).angular_smooth _) (fun j=>(G j.1).analytic_at _) ?_
  filter_upwards [eventually_all.2 he] with p hp
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _=>hp i

end HasLaurentLogBound

end MolecularGround
