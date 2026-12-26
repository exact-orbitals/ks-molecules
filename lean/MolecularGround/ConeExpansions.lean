module

public import MolecularGround.FormalSolutions

/-!
# Expansions on cones

Let `m` electrons, the *tags*, be far away at the positions `X` in the directions of an open cone,
while `q` electrons stay near the nuclei at the positions `y`. Functions that solve the equation,
or a system of equations with sources, have an expansion in powers of `1/|X|` with logarithms of
`|X|`. This file says what such a system is and what it means that the expansion solves it.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-! ## Systems of equations -/

/-- `(H_n - E) Ψ = f` for a function `Ψ` in `H¹`. -/
structure SolvesWithSource (mol : Molecule) (E : ℝ) (Ψ f : Config n → ℂ) : Prop where
  memH1 : ∃ g, HasH1Gradient Ψ g
  locallyIntegrable : LocallyIntegrable f volume
  equation : ∀ η : Config n → ℝ, IsTest η →
    ∫ x, (mol.hamiltonian η x - E * η x) • Ψ x = ∫ x, η x • f x

/-- `s(X, y)` is a finite sum of products `f(X) g(y)`, where `f` is real, smooth on the cone `𝒞` and
homogeneous of degree `k`, and `g` is continuous and grows at most like a power of `|y|`. -/
def IsSourceFactor (𝒞 : Set (Config m)) (k : ℕ) (s : Config m → Config q → ℂ) : Prop :=
  ∃ (N : ℕ) (f : Fin N → Config m → ℝ) (g : Fin N → Config q → ℂ),
    (∀ ν, ContDiffOn ℝ ∞ (f ν) 𝒞 ∧ ∀ t : ℝ, 0 < t → ∀ X ∈ 𝒞, f ν (t • X) = t ^ k * f ν X) ∧
    (∀ ν, Continuous (g ν) ∧ ∃ (C : ℝ) (p : ℕ), ∀ y, ‖g ν y‖ ≤ C * (1 + ‖y‖) ^ p) ∧
    ∀ X ∈ 𝒞, ∀ y, s X y = ∑ ν, f ν X • g ν y

/-- A system of equations `(H_n - L + ½D²) uᵢ = ∑ S_{ii'k} u_{i'}`. The sum is over finitely many
`i'` of lower grade than `i` and over `k` below the difference of the grades. The factor `S_{ii'k}`
has the degree `k` in the positions of the `m` electrons that leave. These electrons leave at the
rate `D` in the directions of `𝒞`, and at most two electrons stay. The energy `L` is negative unless
all electrons leave. -/
structure IsConeSystem (mol : Molecule) (e : Division n m q) (D L : ℝ) (𝒞 : Set (Config m))
    {ι : Type} (grade : ι → ℕ) (lower : ι → Finset ι) (S : ι → ι → ℕ → Config m → Config q → ℂ)
    (u : ι → Config n → ℂ) : Prop where
  leaving_pos : 1 ≤ m
  staying_le : q ≤ 2
  rate_pos : 0 < D
  energy_neg : 0 < q → L < 0
  cone : IsDirectionCone 𝒞
  grade_lt : ∀ i, ∀ i' ∈ lower i, grade i' < grade i
  factor : ∀ i, ∀ i' ∈ lower i, ∀ k < grade i - grade i', IsSourceFactor 𝒞 k (S i i' k)
  equation : ∀ i, SolvesWithSource mol (L - 1 / 2 * D ^ 2) (u i) fun x =>
    ∑ i' ∈ lower i, ∑ k ∈ Finset.range (grade i - grade i'),
      S i i' k (e.leaving x) (e.staying x) * u i' x
  weight : ∀ i, HasStayingWeight e D 𝒞 (u i)

/-- Over compact sets of directions in `𝒞` the function `u` decays faster than `e^{-D|X|}` by an
exponential factor. -/
def HasFasterDecay (e : Division n m q) (D : ℝ) (𝒞 : Set (Config m)) (u : Config n → ℂ) : Prop :=
  ∀ K ⊆ 𝒞, IsCompact K → ∃ c > 0,
    MemLp (fun x => Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x) 2
      (volume.restrict {x | e.leaving x ∈ coneOver K})

/-! ## Expansions with logarithms -/

/-- A coefficient of an expansion. It is a polynomial in `log |X|`. The coefficients of this
polynomial are functions of `X` with values in the space spanned by finitely many functions of `y`.
-/
structure LogCoefficient (m q : ℕ) where
  size : ℕ
  logDegree : ℕ
  /-- The functions of `y`. -/
  space : Fin size → Config q → ℂ
  /-- The factor of `(log |X|)ᵖ` and of the function `space j`. -/
  coeff : Fin size → Fin (logDegree + 1) → Config m → ℂ

namespace LogCoefficient

/-- The value at `X` and `y`, with `l` in place of `log |X|`. -/
def value (F : LogCoefficient m q) (l : ℝ) (X : Config m) (y : Config q) : ℂ :=
  ∑ j, ∑ p : Fin (F.logDegree + 1), ((l ^ (p : ℕ) : ℝ) • F.coeff j p X) * F.space j y

/-- `F` depends smoothly on the direction of `X` in `𝒞`, and its functions of `y` are in `H²` with
an exponential weight. -/
structure IsRegular (F : LogCoefficient m q) (𝒞 : Set (Config m)) : Prop where
  smooth : ∀ j p, ContDiffOn ℝ ∞ (F.coeff j p) 𝒞
  homogeneous : ∀ j p, ∀ t : ℝ, 0 < t → ∀ X ∈ 𝒞, F.coeff j p (t • X) = F.coeff j p X
  weight : ∃ w > 0, ∀ j, IsWeightedH2 w (F.space j)

/-- `F` vanishes for all directions in `𝒞`. -/
def IsZeroOn (F : LogCoefficient m q) (𝒞 : Set (Config m)) : Prop :=
  ∀ l, ∀ X ∈ 𝒞, F.value l X =ᵐ[volume] 0

end LogCoefficient

/-- The series `e^{-D|X|} |X|^{-γ} ∑ₛ |X|^{g(i) - s} F_{is}(log |X|, X)(y)`, where `γ` is the
exponent of the tags and `g(i)` the grade, solve the system order by order. The equations are tested
against `η` in the positions `y` of the electrons that stay. -/
def SolvesFormally (mol : Molecule) (q : ℕ) (D L : ℝ) (𝒞 : Set (Config m)) {ι : Type}
    (grade : ι → ℕ) (lower : ι → Finset ι) (S : ι → ι → ℕ → Config m → Config q → ℂ)
    (F : ι → ℕ → LogCoefficient m q) : Prop :=
  ∀ (i : ι) (J : ℕ) (l : ℝ) (η : Config q → ℝ), IsTest η → ∀ X ∈ 𝒞,
    let term (i : ι) (s : ℕ) (y : Config q) : Config m → ℂ :=
      seriesTerm (tagExponent mol q D) (grade i - s) (fun l X => (F i s).value l X y) l
    ∫ y, ((mol.hamiltonian η y - L * η y) • term i J y X +
      η y • (∑ s ∈ Finset.range J, mol.tagOperator D (J - s) (pos y) (term i s y) X -
        ∑ i' ∈ lower i, ∑ k ∈ Finset.range (grade i - grade i'),
          if grade i ≤ grade i' + J + k then
            S i i' k X y * term i' (grade i' + J + k - grade i) y X else 0)) = 0

/-- A linear relation `∑ⱼ Tⱼ u_{i(j)} = 0` on the cone, with factors `Tⱼ` that are homogeneous in
`X` and of polynomial growth in `y`, is a relation between the series of the functions `u_{i(j)}`,
order by order. -/
def RespectsRelations (e : Division n m q) (γ : Config m → ℝ) (𝒞 : Set (Config m)) {ι : Type}
    (grade : ι → ℕ) (u : ι → Config n → ℂ) (F : ι → ℕ → LogCoefficient m q) : Prop :=
  ∀ (N : ℕ) (i : Fin N → ι) (k : Fin N → ℕ) (T : Fin N → Config m → Config q → ℂ),
    (∀ j, IsSourceFactor 𝒞 (k j) (T j)) →
    (∀ᵐ x, e.leaving x ∈ 𝒞 → ∑ j, T j (e.leaving x) (e.staying x) * u (i j) x = 0) →
    ∀ (g J : ℕ) (l : ℝ), ∀ X ∈ 𝒞, ∀ᵐ y,
      let term (i : ι) (s : ℕ) : ℂ :=
        seriesTerm γ (grade i - s) (fun l X => (F i s).value l X y) l X
      ∑ j, (if g ≤ grade (i j) + J + k j then
        T j X y * term (i j) (grade (i j) + J + k j - g) else 0) = 0

end MolecularGround
