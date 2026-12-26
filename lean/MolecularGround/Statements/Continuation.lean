module

public import MolecularGround.FormalSolutions

/-!
# The continuation in the common scale of all electrons but one

Suppose that an eigenvector `Ψ` of energy `-½D²` decays at the rate `D` in all electrons together.
Let `y` be the position of one electron and `x` the positions of the others. For `|x|` much larger
than `|y|`, the function `Ψ(κx, y)` continues from `κ > 0` to every complex `κ` with `Re κ > 0`. The
continued function decays like `e^{-D Re κ |x|}`, up to factors that are explicit in the angle of
`κ` (`FastContinuation`). Together with the leading amplitude at real positions this excludes that
all electrons leave together.
-/

open MeasureTheory

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ}

/-- The configuration `x` with electron `j` moved to zero. -/
def others (j : Fin n) (x : Config n) : Config n :=
  WithLp.toLp 2 fun p => if p.1 = j then 0 else x p

/-- The configuration `x` with the positions of all electrons but `j` multiplied by `s`. -/
def stretch (j : Fin n) (s : ℝ) (x : Config n) : Config n :=
  WithLp.toLp 2 fun p => if p.1 = j then x p else s * x p

/-- The region for the slope `t`, where `κ = 1 - it`. Electron `j` is far from the nuclei, and the
others are much farther away. Their distances from the origin and from each other are at least `c`
times their common radius, which exceeds a power of `1 + |t|`. -/
def fastRegion (j : Fin n) (c C t : ℝ) : Set (Config n) :=
  {x | C < ‖pos x j‖ ∧ C * ‖pos x j‖ < ‖others j x‖ ∧ C * (1 + |t|) ^ C < ‖others j x‖ ∧
    ∀ i, i ≠ j → c * ‖others j x‖ < ‖pos x i‖ ∧
      ∀ k, k ≠ j → k ≠ i → c * ‖others j x‖ < ‖pos x i - pos x k‖}

/-- The function `Ψ(κx, y)` for a complex scale `κ` of positive real part, when `u t` is
`Ψ((1 - it)x, y)`. -/
def atScale (j : Fin n) (u : ℝ → Config n → ℂ) (κ : ℂ) (x : Config n) : ℂ :=
  u (-κ.im / κ.re) (stretch j κ.re x)

/-- `g` and `W` are the weak gradient of `u` and the continued Coulomb energy for the slope `t`: in
the region, `u` solves `-½ (1 - it)⁻² Δ_x u - ½ Δ_y u + W u = -½ D² u` weakly, and `W` is
`-Z / |y|` up to terms of the order `1 / |x|` and `1 / |y|²`. -/
structure IsContinuedSolution (mol : Molecule) (D : ℝ) (j : Fin n) (c C t : ℝ) (u : Config n → ℂ)
    (g : Fin n × Fin 3 → Config n → ℂ) (W : Config n → ℂ) : Prop where
  memLp_gradient : ∀ K, IsCompact K → K ⊆ fastRegion j c C t → ∀ p,
    MemLp (g p) 2 (volume.restrict K)
  weak : ∀ η : Config n → ℝ, IsTest η → tsupport η ⊆ fastRegion j c C t → ∀ p,
    ∫ x, partialDeriv p η x • u x = -∫ x, η x • g p x
  measurable : AEStronglyMeasurable W (volume.restrict (fastRegion j c C t))
  energy_le : ∀ x ∈ fastRegion j c C t,
    ‖W x + (mol.totalCharge / ‖pos x j‖ : ℝ)‖ ≤ C * (1 / ‖others j x‖ + 1 / ‖pos x j‖ ^ 2)
  equation : ∀ η : Config n → ℝ, IsTest η → tsupport η ⊆ fastRegion j c C t →
    ∫ x, (1 / 2 * ∑ p : Fin n × Fin 3,
      (if p.1 = j then 1 else ((1 - t * Complex.I) ^ 2)⁻¹) * (partialDeriv p η x * g p x) +
        (W x + (1 / 2 * D ^ 2 : ℝ)) * (η x * u x)) = 0

/-- `u t` is the function `Ψ((1 - it)x, y)`, where `y` is the position of electron `j` and `x` are
the positions of the others. -/
structure IsFastContinuation (mol : Molecule) (D : ℝ) (j : Fin n) (c C : ℝ) (Ψ : Config n → ℂ)
    (u : ℝ → Config n → ℂ) : Prop where
  /-- For the slope zero it is the given function. -/
  zero : u 0 =ᵐ[volume] Ψ
  /-- The bound at real positions, with the rate `D` in all electrons together. -/
  bound_zero : ∀ ρ ≥ 1, eLpNorm (fun x => Real.exp (D * ‖x‖) • Ψ x) 2
    (volume.restrict {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ρ}) ≤
      ENNReal.ofReal (Real.exp (C * ρ ^ (1 / 3 : ℝ)))
  measurable : ∀ t, AEStronglyMeasurable (u t) (volume.restrict (fastRegion j c C t))
  /-- The bound at complex positions, with the rate `D` in the real part of `(1 - it)x`. -/
  bound : ∀ t, ∀ ρ ≥ 1, eLpNorm (fun x => Real.exp (D * ‖others j x‖) • u t x) 2
    (volume.restrict (fastRegion j c C t ∩ {x | ρ ≤ ‖others j x‖ ∧ ‖others j x‖ ≤ 2 * ρ})) ≤
      ENNReal.ofReal (Real.exp (C * ρ ^ (1 / 3 : ℝ) + C * (1 + |t|) ^ C))
  /-- The continued function solves the continued equation. -/
  solution : ∀ t, ∃ g W, IsContinuedSolution mol D j c C t (u t) g W
  /-- Averages of `Ψ(κx, y)` against fixed functions are holomorphic in `κ`. -/
  holomorphic : ∀ (K : Set (Config n)) (O : Set ℂ) (b : Config n → ℂ), IsCompact K → IsOpen O →
    (∀ κ ∈ O, 0 < κ.re ∧ ∀ x ∈ K, stretch j κ.re x ∈ fastRegion j c C (-κ.im / κ.re)) →
    MemLp b 2 volume → Function.support b ⊆ K →
    DifferentiableOn ℂ (fun κ => ∫ x, b x * atScale j u κ x) O

/-- **Continuation in the common scale of all electrons but one.** Suppose that a localized
eigenvector of at least two electrons with the energy `-½D²` admits every exponential rate below `D`
in all coordinates together. Then it has the continuation of `IsFastContinuation` for every electron
`j` and every bound `c` on the directions of the others. -/
def FastContinuation : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (n : ℕ) (E D : ℝ) (Ψ : Spins n → Config n → ℂ),
    2 ≤ n → IsLocalizedEigenvector mol E Ψ → 0 < D → E = -(1 / 2) * D ^ 2 →
    (∀ t < D, ∀ σ, MemLp (fun x => Real.exp (t * ‖x‖) • Ψ σ x) 2 volume) →
    ∀ (j : Fin n), ∀ c > 0, ∃ C ≥ 1, ∀ σ, ∃ u, IsFastContinuation mol D j c C (Ψ σ) u

end MolecularGround
