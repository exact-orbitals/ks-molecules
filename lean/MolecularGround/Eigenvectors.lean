module

public import MolecularGround.MainDefinitions

/-!
# Localized eigenvectors and the directions in which electrons leave

A localized eigenvector of `n` electrons solves `H_n Ψ = E Ψ` and decays exponentially. Its energy
`E` may lie anywhere, also inside the continuous spectrum. *Escape data* describe where it decays
most slowly: `m` electrons move away in directions from an open cone, the other `q` electrons stay.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

/-- `f` is in the Sobolev space `H²`, with the weak gradient `g` and the weak Laplacian `l`. -/
structure HasH2Laplacian {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : EuclideanSpace ℝ ι → F) (g : ι → EuclideanSpace ℝ ι → F)
    (l : EuclideanSpace ℝ ι → F) : Prop where
  hasH1Gradient : HasH1Gradient f g
  memLp_laplacian : MemLp l 2 volume
  weak : ∀ η : EuclideanSpace ℝ ι → ℝ, IsTest η → ∫ x, Δ η x • f x = ∫ x, η x • l x

/-- `f` is in `H²` with the weight `e^{w|x|}`: `f` and its Laplacian are in `L²` with this weight.
-/
def IsWeightedH2 {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : ℝ) (f : EuclideanSpace ℝ ι → F) : Prop :=
  MemLp (fun x => Real.exp (w * ‖x‖) • f x) 2 volume ∧
    ∃ g l, HasH2Laplacian f g l ∧ MemLp (fun x => Real.exp (w * ‖x‖) • l x) 2 volume

/-- The operator `H_n = -½Δ + coulombEnergy` of `n` electrons, on test functions. -/
def Molecule.hamiltonian (mol : Molecule) {n : ℕ} (η : Config n → ℝ) (x : Config n) : ℝ :=
  -(1 / 2) * Δ η x + mol.coulombEnergy x * η x

/-- `w` solves `H_n w = E w` and decays exponentially. Spin and the symmetry of `w` play no role
here, and `w` may be zero. -/
structure IsLocalizedSolution (mol : Molecule) {n : ℕ} (E : ℝ) (w : Config n → ℂ) : Prop where
  memH1 : ∃ g, HasH1Gradient w g
  equation : ∀ η : Config n → ℝ, IsTest η → ∫ x, (mol.hamiltonian η x - E * η x) • w x = 0
  decay : ∃ b > 0, MemLp (fun x => Real.exp (b * ‖x‖) • w x) 2 volume

/-- `Ψ` is a localized eigenvector of `n` electrons with the energy `E`. -/
structure IsLocalizedEigenvector (mol : Molecule) {n : ℕ} (E : ℝ) (Ψ : Spins n → Config n → ℂ) :
    Prop where
  ne_zero : ∃ σ, ¬ Ψ σ =ᵐ[volume] 0
  antisymmetric : IsAntisymmetric Ψ
  solution : ∀ σ, IsLocalizedSolution mol E (Ψ σ)

/-- `w` vanishes whenever electron `j` is at `p`. This is said without a choice of representative:
the integral of `|w|²` over the configurations with electron `j` in a ball of radius `r` about `p`
is `o(r³)`. -/
def VanishesWhen {n : ℕ} (j : Fin n) (p : R3) (w : Config n → ℂ) : Prop :=
  Tendsto (fun r : ℝ => (∫ x in {x | dist (pos x j) p < r}, ‖w x‖ ^ 2) / r ^ 3) (𝓝[>] 0) (𝓝 0)

/-- `Ψ` vanishes whenever one electron is at `p`. -/
def VanishesAt {n : ℕ} (p : R3) (Ψ : Spins n → Config n → ℂ) : Prop :=
  ∀ σ j, VanishesWhen j p (Ψ σ)

/-- The nuclei moved by `-p`, so that the point `p` becomes the origin. -/
def Molecule.recenter (mol : Molecule) (p : R3) : Molecule where
  numNuclei := mol.numNuclei
  position a := mol.position a - p
  charge := mol.charge
  position_injective _ _ h := mol.position_injective (sub_left_injective h)
  charge_pos := mol.charge_pos

/-! ## Directions -/

/-- The electrons of `X` are at distinct points off the origin. -/
def IsSeparated {k : ℕ} (X : Config k) : Prop :=
  (∀ i, pos X i ≠ 0) ∧ Pairwise fun i j => pos X i ≠ pos X j

/-- An open cone of directions with nonzero distinct blocks. A set of directions is always described
by the open cone over it. -/
structure IsDirectionCone {k : ℕ} (𝒞 : Set (Config k)) : Prop where
  isOpen : IsOpen 𝒞
  nonempty : 𝒞.Nonempty
  smul_mem : ∀ t : ℝ, 0 < t → ∀ X ∈ 𝒞, t • X ∈ 𝒞
  separated : ∀ X ∈ 𝒞, IsSeparated X

/-- The cone over a set. -/
def coneOver {k : ℕ} (K : Set (Config k)) : Set (Config k) :=
  {X | ∃ t : ℝ, 0 < t ∧ ∃ Y ∈ K, X = t • Y}

/-- The positions of the electrons with the labels `e i`. -/
def select {n k : ℕ} (e : Fin k → Fin n) (x : Config n) : Config k :=
  WithLp.toLp 2 fun q => x (e q.1, q.2)

/-- A division of `n` electrons into `m` that leave and `q` that stay. -/
abbrev Division (n m q : ℕ) := Fin m ⊕ Fin q ≃ Fin n

namespace Division

variable {n m q : ℕ} (e : Division n m q)

/-- The positions of the electrons that leave. -/
def leaving (x : Config n) : Config m := select (fun i => e (Sum.inl i)) x

/-- The positions of the electrons that stay. -/
def staying (x : Config n) : Config q := select (fun i => e (Sum.inr i)) x

/-- The configuration in which the electrons that leave are at `X` and the others at `y`. -/
def join (X : Config m) (y : Config q) : Config n :=
  WithLp.toLp 2 fun p => Sum.elim (fun i => X (i, p.2)) (fun i => y (i, p.2)) (e.symm p.1)

end Division

/-- In the directions of `𝒞`, over compact sets, `w` admits every rate below `D` in the electrons
that leave, together with one exponential weight in the electrons that stay. -/
def HasStayingWeight {n m q : ℕ} (e : Division n m q) (D : ℝ) (𝒞 : Set (Config m))
    (w : Config n → ℂ) : Prop :=
  ∀ K ⊆ 𝒞, IsCompact K → ∃ b > 0, ∀ ε > 0,
    MemLp (fun x => Real.exp ((D - ε) * ‖e.leaving x‖ + b * ‖e.staying x‖) • w x) 2
      (volume.restrict {x | e.leaving x ∈ coneOver K})

/-- Escape data of `Ψ`: the full exponential rate `D`, a division of the electrons and an open cone
of directions `𝒞` in which the first `m` electrons leave at this rate while the others stay. -/
structure IsEscape {n m q : ℕ} (Ψ : Spins n → Config n → ℂ) (e : Division n m q) (D : ℝ)
    (𝒞 : Set (Config m)) : Prop where
  rate_pos : 0 < D
  leaving_pos : 1 ≤ m
  cone : IsDirectionCone 𝒞
  /-- Every rate below `D` is admitted in all coordinates together. -/
  rate_below : ∀ t < D, ∀ σ, MemLp (fun x => Real.exp (t * ‖x‖) • Ψ σ x) 2 volume
  /-- No rate above `D` is admitted, even in the position of one electron. -/
  rate_above : ∀ t > D, ∀ j, ∃ σ, ¬ MemLp (fun x => Real.exp (t * ‖pos x j‖) • Ψ σ x) 2 volume
  /-- Over compact sets of directions the other electrons have an exponential weight. -/
  weight : ∀ σ, HasStayingWeight e D 𝒞 (Ψ σ)
  /-- No open set of directions admits a better rate, even with the other electrons near by. -/
  no_gain : ∀ 𝒞' ⊆ 𝒞, IsDirectionCone 𝒞' → ∀ c > 0, ∀ ε > 0, ∃ σ,
    ¬ MemLp (fun x => Real.exp ((D + ε) * ‖e.leaving x‖) • Ψ σ x) 2
      (volume.restrict {x | e.leaving x ∈ 𝒞' ∧ ‖e.staying x‖ < c * ‖e.leaving x‖})

end MolecularGround
