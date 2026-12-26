module

public import MolecularGround.Analysis.LocalRepresentatives
public import MolecularGround.Analysis.SecondDerivatives
public import MolecularGround.Analysis.SmoothSolutions
public import MolecularGround.Analysis.UnitInequality
public import MolecularGround.Analysis.UnitRegular
public import MolecularGround.Proofs.UnitEquation

/-!
# The potential is regular

The unit vectors `u` of the orbitals solve an equation that does not contain the potential `v`. Its
solutions have bounded gradients, also at the nuclei, and are smooth where `ρ` is smooth. The
formula

`v ρ = ¼ Δρ - ½ (ρ |∇u|² + |∇√ρ|²) + ρ ⟨Du, u⟩`

then shows that `v` is `-V` up to a bounded function near the nuclei and smooth elsewhere
(`potentialRegular`). The coordinates of `u` give continuous orbitals, and one of them has no zero.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal ContDiff

@[expose] public section

namespace MolecularGround

variable {N : ℕ} {ρ v : R3 → ℝ} {γ : DensityMatrix ℝ N} {g : ℕ → Fin 3 → R3 → ℝ} {F : Finset ℕ}
  {ε : ℕ → ℝ} {μ T : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {e : ℕ → H} {U : R3 → H} {G : Fin 3 → R3 → H} {mol : Molecule}

theorem SolvesOrbitalEquations.potential_regular [TopologicalSpace.SeparableSpace H]
    (h : SolvesOrbitalEquations ρ v γ g F ε μ)
    (hU : IsOrbitalFactor γ g ρ T e U G) (h1N : 1 ≤ N) (hρ : IsRegularDensity mol N ρ)
    (h0 : ∀ x, 0 < ρ x) :
    (∃ v', v' =ᵐ[volume] v ∧ IsRegularPotential mol v') ∧
    (∀ i, γ.occupation i ≠ 0 → ∃ φ, Continuous φ ∧ φ =ᵐ[volume] γ.orbital i) ∧
    ∃ i, γ.occupation i ≠ 0 ∧ ∃ φ, Continuous φ ∧ φ =ᵐ[volume] γ.orbital i ∧ ∀ x, φ x ≠ 0 := by
  obtain ⟨D, u, du, ds, l, hu, hs, hl, hlb, hv, he1, hφ, i₀, hi₀, hm⟩ :=
    h.exists_unitSolution hU h1N hρ h0
  have hρc := hρ.locallyLipschitz.continuous
  have hsc : Continuous fun x => √(ρ x) := hρc.sqrt
  have hs0 : ∀ x, √(ρ x) ≠ 0 := fun x => (Real.sqrt_pos.2 (h0 x)).ne'
  have hss : ∀ x, √(ρ x) * √(ρ x) = ρ x := fun x => Real.mul_self_sqrt (h0 x).le
  -- the second derivatives
  choose ddu hddu using hu.exists_second_derivatives hρ.locallyLipschitz h0 fun R => by
    obtain ⟨m, m0, hp⟩ := hm R
    obtain ⟨θ, C, t1, t2, t3, t4⟩ := hu.exists_gradient_inequality (F := H) hρc h0 (he1 i₀) m0 hp
    exact ⟨θ, C, t1, t2, t3, fun f df f1 f2 f3 => (t4 f df f1 f2 f3).2⟩
  -- the gradient of the density
  have s1 : IsLocalH1 Set.univ (fun x => √(ρ x)) ds :=
    .of_hasH1Gradient hs (.of_continuousOn hsc.continuousOn)
  obtain ⟨dρ, r1, r2⟩ : ∃ dρ : Fin 3 → R3 → ℝ, IsLocalH1 Set.univ ρ dρ ∧
      ∀ a x, dρ a x = 2 * √(ρ x) * ds a x :=
    ⟨fun a x => √(ρ x) * ds a x + ds a x * √(ρ x), (s1.mul isOpen_univ s1).congr
      (ae_of_all _ fun x => (hss x).symm) fun a => .rfl, fun a x => by ring⟩
  have r3 : ∀ a, LocallyMemLp Set.univ (dρ a) ∞ := r1.weak.locallyMemLp_top hρ.locallyLipschitz
    fun a => (r1.gradient a).mono_exponent one_le_two
  have hinv : Continuous fun x => (ρ x)⁻¹ := hρc.inv₀ fun x => (h0 x).ne'
  -- the gradient of the unit vectors
  have d1 := hu.laplacian_eq h0 r1 (fun a => (hddu a).1) fun a => (hddu a).2
  have d2 : ∀ a, LocallyMemLp Set.univ (du a) ∞ := hu.locallyMemLp_top_gradient
    (fun a => (hddu a).1) (fun a => (hddu a).2)
    (fun a => (LocallyMemLp.of_continuousOn (p := ∞) hinv.neg.continuousOn).mul (r3 a)) d1
  have r4 : ∀ a, LocallyMemLp Set.univ (ds a) ∞ := fun a => by
    have t1 : ds a = fun x => (2 * √(ρ x))⁻¹ * dρ a x := funext fun x => by
      rw [r2, inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero (hs0 x))]
    rw [t1]
    exact (LocallyMemLp.of_continuousOn (p := ∞) ((continuous_const.mul hsc).inv₀ fun x =>
      mul_ne_zero two_ne_zero (hs0 x)).continuousOn).mul (r3 a)
  -- the orbitals
  have o1 : ∀ i, γ.occupation i ≠ 0 → ∃ φ, Continuous φ ∧ φ =ᵐ[volume] γ.orbital i ∧
      ∀ᵐ x, φ x = (√(γ.occupation i))⁻¹ * (√(ρ x) * ⟪e i, u x⟫_ℝ) := fun i hi => by
    have hn : 0 < √(γ.occupation i) :=
      Real.sqrt_pos.2 ((γ.occupation_nonneg i).lt_of_ne' hi)
    obtain ⟨φ, f1, f2⟩ := (s1.mul isOpen_univ
      (hu.isLocalH1.clm (innerSL ℝ (e i)))).exists_continuous fun a =>
        ((LocallyMemLp.of_continuousOn (p := ∞) hsc.continuousOn).mul
          ((d2 a).clm (innerSL ℝ (e i)))).add
        ((r4 a).mul (hu.isLocalH1.bounded.clm (innerSL ℝ (e i))))
    refine ⟨fun x => (√(γ.occupation i))⁻¹ * φ x, continuous_const.mul f1, ?_, ?_⟩
    · filter_upwards [f2, hφ] with x h1 h2
      rw [h1, innerSL_apply_apply, h2 i, inv_mul_cancel_left₀ hn.ne']
    · filter_upwards [f2] with x h1
      rw [h1, innerSL_apply_apply]
  refine ⟨?_, fun i hi => (o1 i hi).imp fun φ hφ => ⟨hφ.1, hφ.2.1⟩, i₀, hi₀, ?_⟩
  · -- the potential
    set Ω : Set R3 := (Set.range mol.position)ᶜ
    have hΩ : IsOpen Ω := (Set.finite_range mol.position).isClosed.isOpen_compl
    have hΩ' : ∀ᵐ x, x ∈ Ω := 
      compl_mem_ae_iff.2 ((Set.finite_range mol.position).measure_zero volume)
    have p1 := fun a => contDiffOn_partialDeriv hΩ hρ.smooth a
    have p2 := (r1.mono_set (Set.subset_univ Ω)).weak.ae_eq_partialDeriv hΩ
      (fun a => ((r1.gradient a).mono_exponent one_le_two).mono_set (Set.subset_univ Ω)) hρ.smooth
    have p3 := hl.ae_eq_sum_partialDeriv hΩ hρ.smooth
    have p4 : ContDiffOn ℝ ∞ (fun x => (ρ x)⁻¹) Ω := hρ.smooth.inv fun x _ => (h0 x).ne'
    obtain ⟨⟨W, w1, w2⟩, E, w3, w4⟩ := (hu.isLocalH1.mono_set (Set.subset_univ Ω)).exists_contDiffOn
      hΩ (fun a => ⟨(d2 a).mono_set (Set.subset_univ Ω),
        fun b => ((hddu a).2 b).mono_set (Set.subset_univ Ω),
        fun η hη _ => (hddu a).1 η hη (Set.subset_univ _)⟩) D
      (c := fun a x => -(ρ x)⁻¹ * partialDeriv a ρ x) (fun a => p4.neg.mul (p1 a)) (by
        filter_upwards [d1, ae_all_iff.2 p2] with x h1 h2 hx
        simp only [h1, h2 _ hx])
    have p5 : (fun x => (ρ x)⁻¹ * ((∑ a, partialDeriv a (partialDeriv a ρ) x) / 4 -
        1 / 2 * (ρ x * W x + ∑ a, (ρ x)⁻¹ * partialDeriv a ρ x ^ 2 / 4) + ρ x * E x)) =ᵐ[volume]
        v := by
      filter_upwards [hv, hΩ', ae_all_iff.2 p2, p3, w2, w4] with x h1 hx h2 h3 h4 h5
      have h6 : ∀ a, (ρ x)⁻¹ * partialDeriv a ρ x ^ 2 / 4 = ds a x ^ 2 := fun a => by
        rw [← h2 a hx, r2, mul_pow, mul_pow, Real.sq_sqrt (h0 x).le]
        field_simp [(h0 x).ne']
        ring
      simp only [h6, ← h3 hx, ← h4 hx, ← h5 hx, ← h1]
      rw [mul_comm (v x), inv_mul_cancel_left₀ (h0 x).ne']
    refine ⟨_, p5, ?_, ?_⟩
    · -- the bound
      have hc : ∀ {f : R3 → ℝ}, Continuous f → LocallyMemLp Set.univ f ∞ := fun hf =>
        .of_continuousOn hf.continuousOn
      have t1 : LocallyMemLp Set.univ (fun x => ∑ a, ‖du a x‖ * ‖du a x‖) ∞ :=
        .sum fun a _ => (d2 a).norm.mul (d2 a).norm
      have t2 : LocallyMemLp Set.univ (fun x => ∑ a, ds a x * ds a x) ∞ :=
        .sum fun a _ => (r4 a).mul (r4 a)
      have t3 : LocallyMemLp Set.univ (fun x => ⟪D (u x), u x⟫_ℝ) ∞ :=
        (hu.isLocalH1.bounded.clm D).inner hu.isLocalH1.bounded
      have t4 : LocallyMemLp Set.univ (fun x => ρ x * ∑ a, ‖du a x‖ * ‖du a x‖) ∞ :=
        (hc hρc).mul t1
      have t5 : LocallyMemLp Set.univ (fun x => ρ x * ⟪D (u x), u x⟫_ℝ) ∞ := (hc hρc).mul t3
      have q1 := (((t4.add t2).const_mul (-(1 / 2))).add t5).isLocallyBounded
      intro K hK
      obtain ⟨C₁, h1⟩ := q1 K hK
      obtain ⟨C₂, h2⟩ := hlb K hK
      obtain ⟨C₃, h3⟩ := (hc hinv).isLocallyBounded K hK
      refine ⟨C₃ * (C₂ / 4 + C₁), ?_⟩
      filter_upwards [p5, hv, h1, h2, h3] with x h4 h5 h1 h2 h3 hx
      have h6 : v x + mol.potential x = (ρ x)⁻¹ * ((l x + 4 * mol.potential x * ρ x) / 4 +
          (-(1 / 2) * (ρ x * ∑ a, ‖du a x‖ * ‖du a x‖ + ∑ a, ds a x * ds a x) +
            ρ x * ⟪D (u x), u x⟫_ℝ)) := by
        simp only [← pow_two]
        rw [eq_inv_mul_iff_mul_eq₀ (h0 x).ne']
        linear_combination h5
      simp only [h4, h6, abs_mul]
      refine mul_le_mul (h3 hx) ((abs_add_le _ _).trans (add_le_add ?_ (h1 hx))) (abs_nonneg _)
        ((abs_nonneg _).trans (h3 hx))
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [h2 hx]
    · have q2 := ContDiffOn.sum fun a (_ : a ∈ Finset.univ) => contDiffOn_partialDeriv hΩ (p1 a) a
      have q3 := ContDiffOn.sum fun a (_ : a ∈ Finset.univ) => (p4.mul ((p1 a).pow 2)).div_const 4
      exact p4.mul (((q2.div_const _).sub (contDiffOn_const.mul ((hρ.smooth.mul w1).add q3))).add
        (hρ.smooth.mul w3))
  · -- the orbital without zeros
    obtain ⟨φ, f1, f2, f3⟩ := o1 i₀ hi₀
    refine ⟨φ, f1, f2, fun x => ?_⟩
    obtain ⟨m, m0, hp⟩ := hm (‖x‖ + 1)
    have hn : 0 < √(γ.occupation i₀) :=
      Real.sqrt_pos.2 ((γ.occupation_nonneg i₀).lt_of_ne' hi₀)
    have h1 := le_of_ae_le_of_isOpen (isOpen_ball (x := (0 : R3)) (ε := ‖x‖ + 1))
      (continuous_const.mul (hsc.mul continuous_const)) f1.abs
      (f := fun x => (√(γ.occupation i₀))⁻¹ * (√(ρ x) * m)) (by
        filter_upwards [hp, f3] with y h1 h2 hy
        rw [h2, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hn), abs_of_nonneg (Real.sqrt_nonneg _)]
        gcongr
        exact h1 (by simpa using hy)) x (by simp)
    have h2 : 0 < (√(γ.occupation i₀))⁻¹ * (√(ρ x) * m) :=
      mul_pos (inv_pos.2 hn) (mul_pos (Real.sqrt_pos.2 (h0 x)) m0)
    exact abs_pos.1 (h2.trans_le h1)

/-- **Regularity of the potential.** -/
theorem potentialRegular : PotentialRegular := by
  intro mol N ρ v γ g F ε μ h1N hρ h0 h
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨e, U, G, hU⟩ := h.density.exists_orbitalFactor h.gradient
    (T := ∑' i, γ.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) (by
      simpa only [Real.norm_eq_abs, sq_abs] using h.kinetic.hasSum)
  exact h.potential_regular hU h1N hρ h0

end MolecularGround
