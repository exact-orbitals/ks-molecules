module

public import MolecularGround.Analysis.BoundedGradient
public import MolecularGround.Analysis.GradientIdentity
public import MolecularGround.Analysis.OnePoint
public import MolecularGround.Statements.Density

/-!
# The density of a solution near the nuclei

Let `u` be in `H²` with `Δu = 2 (V - E) u`, where `V` is the Coulomb energy. Its density `ρ` is the
integral of `|u|²` over the other electrons. The gradient and the regular part of the Laplacian of
`ρ` are integrals of ball bounded functions, so both are bounded. Hence `ρ` has a Lipschitz
representative, `√ρ` is in `H¹`, and `Δρ + 4 V ρ` is bounded, where `V` is now the attraction of the
nuclei (`HasH2Laplacian.exists_lipschitz_density`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {mol : Molecule} {E : ℝ} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] {u : Config (n + 1) → F}
  {g : Fin (n + 1) × Fin 3 → Config (n + 1) → F}

/-- The density of `u`. -/
def densityOf (u : Config (n + 1) → F) : R3 → ℝ := onePoint fun _ x => ‖u x‖ ^ 2

/-- The gradient of the density. -/
def densityGradient (u : Config (n + 1) → F) (g : Fin (n + 1) × Fin 3 → Config (n + 1) → F)
    (c : Fin 3) : R3 → ℝ := onePoint fun j x => 2 * ⟪g (j, c) x, u x⟫_ℝ

/-- The Laplacian of the density without the attraction of the nuclei. -/
def densitySource (mol : Molecule) (E : ℝ) (u : Config (n + 1) → F)
    (g : Fin (n + 1) × Fin 3 → Config (n + 1) → F) : R3 → ℝ :=
  onePoint fun j x => 4 * (mol.restEnergy j x * ‖u x‖ ^ 2) +
    (-(4 * E) * ‖u x‖ ^ 2 + 2 * ∑ q, ‖g q x‖ ^ 2)

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
lemma densityOf_nonneg (y : R3) : 0 ≤ densityOf u y := by
  unfold densityOf onePoint
  exact Finset.sum_nonneg fun j _ => integral_nonneg fun z => sq_nonneg ‖u (putAt j y z)‖

lemma partialDeriv_partialDeriv_comp_pos {η : R3 → ℝ} (hη : ContDiff ℝ ∞ η) (j : Fin (n + 1))
    (q : Fin (n + 1) × Fin 3) :
    partialDeriv q (partialDeriv q fun x : Config (n + 1) => η (pos x j)) =
      fun x => if q.1 = j then partialDeriv q.2 (partialDeriv q.2 η) (pos x j) else 0 := by
  rw [partialDeriv_comp_pos hη]
  by_cases hq : q.1 = j
  · simp only [hq, ite_true]
    rw [partialDeriv_comp_pos (contDiff_partialDeriv hη _)]
    simp only [hq, ite_true]
  · simp only [hq, ite_false]
    funext x
    simp [partialDeriv]

section Weak

variable (h : HasH1Gradient u g)

include h

omit [CompleteSpace F] in
lemma HasH1Gradient.integrable_densityOf : Integrable (densityOf u) :=
  integrable_onePoint fun _ => h.memLp.integrable_norm_pow two_ne_zero

/-- The gradient of the density in the sense of distributions. -/
lemma HasH1Gradient.density_weak : HasWeakGradient (densityOf u) (densityGradient u g) := by
  intro η hη c
  have hb := hη.isBoundedSmooth_comp_pos (n := n + 1)
  have hu2 := h.memLp.integrable_norm_pow two_ne_zero
  have hgu := fun j => (integrable_inner_of_memLp (h.memLp_gradient (j, c)) h.memLp).const_mul 2
  obtain ⟨C, hC⟩ := hη.compact.exists_bound_of_continuous hη.smooth.continuous
  obtain ⟨C', hC'⟩ := (hη.partialDeriv c).compact.exists_bound_of_continuous
    (hη.partialDeriv c).smooth.continuous
  have i1 := fun j => integrable_pos_mul (j := j) (hη.partialDeriv c).smooth.continuous.measurable
    hC' hu2
  have i2 := fun j => integrable_pos_mul (j := j) hη.smooth.continuous.measurable hC (hgu j)
  simp only [smul_eq_mul]
  rw [densityOf, densityGradient, (integral_mul_onePoint i1).2, (integral_mul_onePoint i2).2,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := h.integral_partialDeriv_mul_sq (hη.smooth.comp (posL j).contDiff) (j, c)
    (C := max C C') fun x _ => ⟨(hC _).trans (le_max_left _ _), by
      change |partialDeriv (j, c) (fun x : Config (n + 1) => η (pos x j)) x| ≤ _
      rw [partialDeriv_comp_pos hη.smooth]
      simpa using (hC' _).trans (le_max_right _ _)⟩
  change ∫ x, partialDeriv (j, c) (fun x : Config (n + 1) => η (pos x j)) x * ‖u x‖ ^ 2 = _ at h1
  rw [partialDeriv_comp_pos hη.smooth] at h1
  simp only [ite_true] at h1
  rw [h1, ← integral_const_mul]
  refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => ?_))
  change 2 * (η (pos x j) * _) = _
  ring

omit [CompleteSpace F] in
/-- The square of the gradient of the density, by Schwarz' inequality. -/
lemma HasH1Gradient.densityGradient_sq_le (c : Fin 3) : ∀ᵐ y,
    densityGradient u g c y ^ 2 ≤
      4 * (densityOf u y * onePoint (fun j x => ‖g (j, c) x‖ ^ 2) y) := by
  have hu2 := h.memLp.integrable_norm_pow two_ne_zero
  have hg2 := fun j => (h.memLp_gradient (j, c)).integrable_norm_pow two_ne_zero
  have hgu := fun j => (integrable_inner_of_memLp (h.memLp_gradient (j, c)) h.memLp).const_mul 2
  filter_upwards [ae_integrable_putAt (f := fun _ x => ‖u x‖ ^ 2) fun _ => hu2,
    ae_integrable_putAt hg2, ae_integrable_putAt hgu] with y h1 h2 h3
  have h4 : ∀ r : ℝ, 0 ≤ onePoint (fun j x => ‖g (j, c) x‖ ^ 2) y * (r * r) +
      densityGradient u g c y * r + densityOf u y := fun r => by
    have h5 : onePoint (fun j x => ‖g (j, c) x‖ ^ 2) y * (r * r) +
        densityGradient u g c y * r + densityOf u y =
          ∑ j, ∫ z, ‖r • g (j, c) (putAt j y z) + u (putAt j y z)‖ ^ 2 := by
      simp only [onePoint, densityGradient, densityOf, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have i1 := (h2 j).mul_const (r * r)
      have i2 := (h3 j).mul_const r
      have i3 : Integrable fun z => ‖g (j, c) (putAt j y z)‖ ^ 2 * (r * r) +
        2 * ⟪g (j, c) (putAt j y z), u (putAt j y z)⟫_ℝ * r := i1.add i2
      rw [← integral_mul_const, ← integral_mul_const, ← integral_add i1 i2,
        ← integral_add i3 (h1 j)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [norm_add_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [h5]
    exact Finset.sum_nonneg fun j _ => integral_nonneg fun z => sq_nonneg _
  have h6 := discrim_le_zero h4
  rw [discrim] at h6
  linarith

end Weak

/-- The Laplacian of the density in the sense of distributions. -/
lemma HasH2Laplacian.density_laplacian
    (h : HasH2Laplacian u g fun x => (2 * (mol.coulombEnergy x - E)) • u x) {η : R3 → ℝ}
    (hη : IsTest η) :
    ∫ y, densityOf u y * Δ η y =
      ∫ y, (densitySource mol E u g y - 4 * mol.potential y * densityOf u y) * η y := by
  have hu2 := h.hasH1Gradient.memLp.integrable_norm_pow two_ne_zero
  have hg2 := fun q => (h.hasH1Gradient.memLp_gradient q).integrable_norm_pow two_ne_zero
  have hS : ∀ j, Integrable fun x => 4 * (mol.restEnergy j x * ‖u x‖ ^ 2) +
      (-(4 * E) * ‖u x‖ ^ 2 + 2 * ∑ q, ‖g q x‖ ^ 2) := fun j =>
    ((h.isBallBounded_restEnergy j).integrable.const_mul 4).add ((hu2.const_mul _).add
      ((integrable_finsetSum _ fun q _ => hg2 q).const_mul 2))
  have hV := h.hasH1Gradient.integrable_potential mol
  obtain ⟨C, hC⟩ := hη.compact.exists_bound_of_continuous hη.smooth.continuous
  obtain ⟨C', hC'⟩ := hη.laplacian.compact.exists_bound_of_continuous
    hη.laplacian.smooth.continuous
  have hm := hη.smooth.continuous.measurable
  have i1 := fun j => integrable_pos_mul (j := j) hη.laplacian.smooth.continuous.measurable hC' hu2
  have i2 := fun j => integrable_pos_mul (j := j) hm hC (hS j)
  have i3 := fun j => integrable_pos_mul (j := j) hm hC ((hV j).const_mul 4)
  have i3' : ∀ j, Integrable fun x => (4 * mol.potential (pos x j) * η (pos x j)) * ‖u x‖ ^ 2 :=
    fun j => (i3 j).congr (ae_of_all _ fun x => by simp only; ring)
  have e1 : ∀ y, (densitySource mol E u g y - 4 * mol.potential y * densityOf u y) * η y =
      η y * densitySource mol E u g y - (4 * mol.potential y * η y) * densityOf u y := fun y => by
    ring
  simp only [e1, fun y => mul_comm (densityOf u y) (Δ η y)]
  obtain ⟨j1, k1⟩ := integral_mul_onePoint i1
  obtain ⟨j2, k2⟩ := integral_mul_onePoint i2
  obtain ⟨j3, k3⟩ := integral_mul_onePoint (φ := fun y => 4 * mol.potential y * η y) i3'
  refine k1.trans (Eq.trans ?_ ((integral_sub j2 j3).trans (congrArg₂ (· - ·) k2 k3)).symm)
  beta_reduce
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_sub (i2 j) (i3' j)]
  -- the identity for one electron
  obtain ⟨v, H, hv, hl⟩ := h.exists_testLimit
  have hG := hη.isBoundedSmooth_comp_pos j
  choose C₂ hC₂ using fun a => ((hη.partialDeriv a).partialDeriv a).compact
    |>.exists_bound_of_continuous ((hη.partialDeriv a).partialDeriv a).smooth.continuous
  have hC₂' : ∀ a, |C₂ a| ≤ ∑ a, |C₂ a| := fun a =>
    Finset.single_le_sum (f := fun a => |C₂ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have h1 := hv.integral_laplacian_mul_sq hG.smooth (C := max C (∑ a, |C₂ a|))
    (fun x => (hC _).trans (le_max_left _ _)) fun q x => by
      rw [partialDeriv_partialDeriv_comp_pos hη.smooth]
      split_ifs
      · exact ((hC₂ q.2 _).trans (le_abs_self _)).trans ((hC₂' q.2).trans (le_max_right _ _))
      · rw [abs_zero]
        exact (Finset.sum_nonneg fun a _ => abs_nonneg _).trans (le_max_right _ _)
  have i4 := fun q => integrable_pos_mul (j := j) hm hC (hg2 q)
  have i5 := fun q : Fin (n + 1) × Fin 3 => integrable_inner_of_memLp
    ((((hη.partialDeriv q.2).partialDeriv q.2).isBoundedSmooth_comp_pos j).memLp
      h.hasH1Gradient.memLp) h.hasH1Gradient.memLp
  have e2 : ∑ q, ∫ x, ⟪partialDeriv q (partialDeriv q fun x : Config (n + 1) => η (pos x j)) x •
      u x, u x⟫_ℝ = ∫ x, Δ η (pos x j) * ‖u x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun q _ => ?_]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [partialDeriv_partialDeriv_comp_pos hη.smooth, laplacian_eq_sum_partialDeriv
        hη.smooth, real_inner_smul_left, real_inner_self_eq_norm_sq, Fintype.sum_prod_type,
        ← Finset.sum_mul]
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
      simp
    · by_cases hq : q.1 = j
      · simpa [partialDeriv_partialDeriv_comp_pos hη.smooth, hq] using i5 q
      · simp [partialDeriv_partialDeriv_comp_pos hη.smooth, hq]
  rw [e2] at h1
  rw [h1]
  have i6 : Integrable fun x => ⟪η (pos x j) • u x, ∑ i, H i i x⟫_ℝ :=
    integrable_inner_of_memLp (hG.memLp h.hasH1Gradient.memLp) hv.laplacian.memLp_limit
  have e3 : ∀ q, ∫ x, ⟪η (pos x j) • g q x, g q x⟫_ℝ = ∫ x, η (pos x j) * ‖g q x‖ ^ 2 := fun q => by
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [e3]
  rw [← integral_finsetSum _ fun q _ => i4 q, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i6.const_mul 2) ((integrable_finsetSum _ fun q _ => i4 q).const_mul 2)]
  refine integral_congr_ae ?_
  filter_upwards [hl] with x hx
  rw [← hx, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ← Finset.mul_sum, Molecule.restEnergy]
  ring

/-- **The density of a solution.** -/
theorem HasH2Laplacian.exists_lipschitz_density
    (h : HasH2Laplacian u g fun x => (2 * (mol.coulombEnergy x - E)) • u x) :
    ∃ ρ K, ρ =ᵐ[volume] densityOf u ∧ LipschitzWith K ρ ∧ (∀ y, 0 ≤ ρ y) ∧
      (∃ G, HasH1Gradient (fun y => √(ρ y)) G) ∧
      ∃ l, IsWeakLaplacian ρ l ∧ IsLocallyBounded fun y => l y + 4 * mol.potential y * ρ y := by
  have hu2 := h.hasH1Gradient.memLp.integrable_norm_pow two_ne_zero
  have hB := h.isBallBounded
  have hu : ∀ j, IsBallBounded j fun x => ‖u x‖ ^ 2 := fun j =>
    (hB j).mono hu2.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => sq_nonneg _))
  have hg2 := fun q => (h.hasH1Gradient.memLp_gradient q).integrable_norm_pow two_ne_zero
  have hle : ∀ q x, ‖g q x‖ ^ 2 ≤ ∑ q, ‖g q x‖ ^ 2 := fun q x =>
    Finset.single_le_sum (f := fun q => ‖g q x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ q)
  have hgu := fun q => (integrable_inner_of_memLp
    (h.hasH1Gradient.memLp_gradient q) h.hasH1Gradient.memLp).const_mul 2
  obtain ⟨C₀, hC₀⟩ := IsBallBounded.exists_onePoint_le hu
  choose C₁ hC₁ using fun c : Fin 3 => IsBallBounded.exists_onePoint_le
    (f := fun j x => 2 * ⟪g (j, c) x, u x⟫_ℝ) fun j =>
      (hB j).mono (hgu (j, c)).aestronglyMeasurable (ae_of_all _ fun x => by
        have h1 := abs_real_inner_le_norm (g (j, c) x) (u x)
        have h2 := hle (j, c) x
        rw [abs_mul, abs_two]
        nlinarith [sq_nonneg (‖g (j, c) x‖ - ‖u x‖)])
  obtain ⟨C₂, hC₂⟩ := IsBallBounded.exists_onePoint_le
    (f := fun j x => 4 * (mol.restEnergy j x * ‖u x‖ ^ 2) +
      (-(4 * E) * ‖u x‖ ^ 2 + 2 * ∑ q, ‖g q x‖ ^ 2)) fun j => by
    refine ((h.isBallBounded_restEnergy j).const_mul 4).add
      (((hu j).const_mul _).add (IsBallBounded.const_mul ?_ 2))
    refine (hB j).mono (integrable_finsetSum _ fun q _ => hg2 q).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [abs_of_nonneg (Finset.sum_nonneg fun q _ => sq_nonneg _)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hρi := h.hasH1Gradient.integrable_densityOf
  have hγi : ∀ c, Integrable (densityGradient u g c) := fun c =>
    integrable_onePoint fun j => hgu (j, c)
  have hbdd : ∀ {f : R3 → ℝ} {C : ℝ}, Integrable f → (∀ᵐ y, |f y| ≤ C) → MemLp f 2 volume :=
    fun {f C} hf hfC => (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 <| by
      simpa only [sq] using hf.bdd_mul (c := C) hf.aestronglyMeasurable hfC
  have hH : HasH1Gradient (densityOf u) (densityGradient u g) :=
    ⟨hbdd hρi hC₀, fun c => hbdd (hγi c) (hC₁ c), h.hasH1Gradient.density_weak⟩
  obtain ⟨ρ', K, hρ', hK⟩ := hH.exists_lipschitz fun c => ⟨_, hC₁ c⟩
  have hρ : (fun y => max (ρ' y) 0) =ᵐ[volume] densityOf u := hρ'.mono fun y hy => by
    simp only [hy, max_eq_left (densityOf_nonneg y)]
  refine ⟨_, K, hρ, hK.max_const 0, fun y => le_max_right _ _,
    ⟨_, (hH.sqrt hρi (ae_of_all _ densityOf_nonneg) (fun c => integrable_onePoint fun j =>
    hg2 (j, c)) fun c => h.hasH1Gradient.densityGradient_sq_le c).congr_ae ?_⟩,
    fun y => densitySource mol E u g y - 4 * mol.potential y * densityOf u y, ⟨?_, fun η hη => ?_⟩,
    fun S _ => ⟨C₂, ?_⟩⟩
  · filter_upwards [hρ] with y hy
    rw [hy]
  · refine Integrable.locallyIntegrable ?_
    have h2 := (integral_mul_onePoint (φ := fun y => 4 * mol.potential y)
      (f := fun _ x => ‖u x‖ ^ 2) fun j =>
        ((h.hasH1Gradient.integrable_potential mol j).const_mul 4).congr
          (ae_of_all _ fun x => by simp only; ring)).1
    refine Integrable.sub (integrable_onePoint fun j => ?_) h2
    exact ((h.isBallBounded_restEnergy j).integrable.const_mul 4).add ((hu2.const_mul _).add
      ((integrable_finsetSum _ fun q _ => hg2 q).const_mul 2))
  · rw [← h.density_laplacian hη]
    exact integral_congr_ae (hρ.mono fun y hy => by simp only [hy])
  · filter_upwards [hρ, hC₂] with y hy hy2 _
    rw [hy, sub_add_cancel]
    exact hy2

end MolecularGround
