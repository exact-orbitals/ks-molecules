module

public import MolecularGround.Fractional.TrimerPhysicalIonicExterior
public import MolecularGround.Analysis.DensityEquations
public import MolecularGround.Analysis.SmoothDensity
public import MolecularGround.Analysis.LocalRepresentatives
public import MolecularGround.Analysis.StateLength

/-! The actual fixed-tag spectator floor in the neutral density equation. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The tagged part of the spin-summed kinetic density. -/
def neutralTaggedKinetic {n : ℕ} {mol : Molecule} (s : State mol (n + 1)) (y : R3) : ℝ :=
  onePoint (fun j x => ∑ i, ‖s.spinorGradient (j, i) x‖ ^ 2) y

/-- The exact weak Laplacian source of the physical spin-summed density. -/
def neutralDensityLaplacian {n : ℕ} {mol : Molecule} (s : State mol (n + 1)) (y : R3) : ℝ :=
  densitySource mol s.energy s.spinor s.spinorGradient y -
    4 * mol.potential y * densityOf s.spinor y

theorem neutralSpinor_groundH2 {n : ℕ} {mol : Molecule} {s : State mol n} (hs : s.IsGround) :
    HasH2Laplacian s.spinor s.spinorGradient
      (fun x => (2 * (mol.coulombEnergy x - s.energy)) • s.spinor x) := by
  let l := fun x => (2 * (mol.coulombEnergy x - s.energy)) • s.spinor x
  have h (σ : Spins n) : HasH2Laplacian (s.ψ σ) (s.grad σ)
      (fun x => (2 * (mol.coulombEnergy x - s.energy)) • s.ψ σ x) :=
    (s.hasH1Gradient σ).hasH2Laplacian_of_equation fun _ hη =>
      s.equation hs.2.le hs.excess_eq_zero σ hη
  have hL : MemLp l 2 volume := MemLp.of_eval_piLp fun σ => (h σ).memLp_laplacian
  have h₂ : HasH2Laplacian s.spinor s.spinorGradient l :=
    ⟨s.hasH1Gradient_spinor, hL, fun η hη => by
      ext σ
      rw [eval_integral_piLp, eval_integral_piLp]
      · exact (h σ).weak η hη
      · exact fun σ => L2Limit.integrable_smul hη.memLp (h σ).memLp_laplacian
      · exact fun σ => L2Limit.integrable_smul hη.laplacian.memLp (s.hasH1Gradient σ).memLp⟩
  exact h₂

private theorem sum_tagged_kinetic_split {n : ℕ} {mol : Molecule} (s : State mol (n + 1))
    (j : Fin (n + 1)) (x : Config (n + 1)) :
    (∑ q, ‖s.spinorGradient q x‖ ^ 2) =
      (∑ i, ‖s.spinorGradient (j, i) x‖ ^ 2) +
        ∑ p : Fin n × Fin 3, ∑ σ, ‖s.grad σ ((oneLeaves j) (.inr p.1), p.2) x‖ ^ 2 := by
  rw [(oneLeaves j).sum_coordinates]
  simp only [oneLeaves_inl, Fintype.sum_prod_type, Fintype.sum_unique,
    State.spinorGradient, EuclideanSpace.norm_sq_eq]

def stayingFormDensity {n : ℕ} {mol : Molecule} (s : State mol (n + 1))
    (j : Fin (n + 1)) (x : Config (n + 1)) : ℝ :=
  (1/2) * (∑ p : Fin n × Fin 3, ∑ σ, ‖s.grad σ ((oneLeaves j) (.inr p.1), p.2) x‖ ^ 2) +
    (mol.coulombEnergy x - s.energy) * ‖s.spinor x‖ ^ 2

private theorem stayingFormDensity_integrable {n : ℕ} {mol : Molecule} (s : State mol (n + 1)) (j : Fin (n + 1)) :
    Integrable (stayingFormDensity s j) := by
  have hk := integrable_finsetSum Finset.univ fun p : Fin n × Fin 3 => fun _ =>
    integrable_finsetSum Finset.univ fun σ _ =>
      (s.hasH1Gradient σ).integrable_gradient_sq ((oneLeaves j) (.inr p.1), p.2)
  have hp : Integrable (fun x => mol.coulombEnergy x * ‖s.spinor x‖ ^ 2) :=
    (integrable_inner_of_memLp (s.hasH1Gradient_spinor.memLp_coulombEnergy_smul (mol := mol))
      s.hasH1Gradient_spinor.memLp).congr
      (ae_of_all _ fun x => by simp only [real_inner_smul_left, real_inner_self_eq_norm_sq])
  have hm := s.hasH1Gradient_spinor.integrable_sq.const_mul s.energy
  refine ((hk.const_mul (1/2 : ℝ)).add (hp.sub hm)).congr (ae_of_all _ fun x => ?_)
  simp only [stayingFormDensity, Pi.add_apply, Pi.sub_apply]
  ring

/-- The tagged kinetic term separates from the actual spectator form in
the exact weak Laplacian of the neutral density. -/
theorem neutralDensityLaplacian_tagSplit {n : ℕ} {mol : Molecule} (s : State mol (n + 1)) :
    ∀ᵐ y, neutralDensityLaplacian s y =
      4 * onePoint (stayingFormDensity s) y + 2 * neutralTaggedKinetic s y := by
  let F := fun x : Config (n + 1) => ‖s.spinor x‖ ^ 2
  let K := fun j (x : Config (n + 1)) => ∑ i, ‖s.spinorGradient (j, i) x‖ ^ 2
  let A := fun j (x : Config (n + 1)) =>
    4 * (mol.restEnergy j x * F x) + (-(4 * s.energy) * F x +
      2 * ∑ q, ‖s.spinorGradient q x‖ ^ 2)
  have hF := s.hasH1Gradient_spinor.integrable_sq
  have hK (j : Fin (n + 1)) : Integrable (K j) := integrable_finsetSum _ fun i _ =>
    s.hasH1Gradient_spinor.integrable_gradient_sq (j, i)
  have hRest (j : Fin (n + 1)) : Integrable (fun x => mol.restEnergy j x * F x) := by
    have hC : Integrable (fun x => mol.coulombEnergy x * F x) :=
      (integrable_inner_of_memLp (s.hasH1Gradient_spinor.memLp_coulombEnergy_smul (mol := mol))
        s.hasH1Gradient_spinor.memLp).congr
        (ae_of_all _ fun x => by simp only [F, real_inner_smul_left, real_inner_self_eq_norm_sq])
    refine (hC.add (s.hasH1Gradient_spinor.integrable_potential mol j)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Molecule.restEnergy, F, add_mul]
  have hA (j : Fin (n + 1)) : Integrable (A j) := ((hRest j).const_mul 4).add
    ((hF.const_mul _).add ((integrable_finsetSum _ fun q _ =>
      s.hasH1Gradient_spinor.integrable_gradient_sq q).const_mul 2))
  filter_upwards [ae_integrable_putAt (f := fun _ => F) (fun _ => hF),
    ae_integrable_putAt hK, ae_integrable_putAt hA,
    ae_integrable_putAt (stayingFormDensity_integrable s)] with y hYF hYK hYA hYS
  change onePoint A y - 4 * mol.potential y * onePoint (fun _ => F) y = _
  change _ = 4 * onePoint (stayingFormDensity s) y + 2 * onePoint K y
  simp only [onePoint, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul, ← integral_sub (hYA j) ((hYF j).const_mul _),
    ← integral_const_mul, ← integral_const_mul, ← integral_add ((hYS j).const_mul 4) ((hYK j).const_mul 2)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [A, stayingFormDensity, F, K, Molecule.restEnergy, pos_putAt]
  rw [sum_tagged_kinetic_split s j (putAt j y z)]
  ring


private theorem tagForm_integrable {n : ℕ} {mol : Molecule} (X : Config 1)
    {U : Config n → ℂ} {G : Fin n × Fin 3 → Config n → ℂ} (h : HasH1Gradient U G) :
    Integrable fun y => mol.tagEnergy X y * ‖U y‖ ^ 2 := by
  let R (j : Fin n) : Config n → ℂ := fun y => ‖pos y j - pos X 0‖⁻¹ • U y
  let a : ℝ := -(∑ i, mol.charge i * (1 / ‖pos X 0 - mol.position i‖))
  have hR (j : Fin n) : MemLp (R j) 2 volume :=
    by simpa only [R, posL_apply] using (h.hardy (isRelative_posL j) (pos X 0)).1
  have hh : MemLp (fun y => mol.tagEnergy X y • U y) 2 volume := by
    refine ((memLp_finsetSum Finset.univ (fun j _ => hR j)).add (h.memLp.const_smul a)).ae_eq (ae_of_all _ fun y => ?_)
    simp only [R, a, Molecule.tagEnergy, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, lt_self_iff_false, ite_false, add_zero,
      one_div, Pi.add_apply, Pi.smul_apply]
    simp_rw [norm_sub_rev (pos y _) (pos X 0)]
    rw [← Finset.sum_smul, ← add_smul, sub_eq_add_neg]
  exact (integrable_inner_of_memLp hh h.memLp).congr
    (ae_of_all _ fun y => by simp only [real_inner_smul_left, real_inner_self_eq_norm_sq])

private theorem sliceForm_density_split {n : ℕ} {mol : Molecule}
    (s : State mol (n + 1)) (e : Division (n + 1) 1 n) (X : Config 1)
    (τ : Spins 1) (σ : Spins n)
    (h : HasH1Gradient (fun y => s.ψ (e.joinSpin (τ, σ)) (e.join X y))
      (fun p y => s.grad (e.joinSpin (τ, σ)) (e (.inr p.1),p.2) (e.join X y))) :
    let U := fun y => s.ψ (e.joinSpin (τ, σ)) (e.join X y)
    let G := fun p y => s.grad (e.joinSpin (τ, σ)) (e (.inr p.1), p.2) (e.join X y)
    let F := fun y => (1 / 2) * (∑ p, ‖G p y‖ ^ 2) +
      (mol.coulombEnergy (e.join X y) - s.energy) * ‖U y‖ ^ 2
    Integrable F ∧
    (∫ y, F y) = energyForm mol U G + (∫ y, mol.tagEnergy X y * ‖U y‖ ^ 2) -
      s.energy * ∫ y, ‖U y‖ ^ 2 := by
  intro U G F
  have hV := tagForm_integrable (mol := mol) X h
  have hK := h.integrable_kinetic.add (h.integrable_coulomb mol)
  have hE := h.integrable_sq.const_mul s.energy
  have he : F = fun y => (1 / 2 * ∑ p, ‖G p y‖ ^ 2 + mol.coulombEnergy y * ‖U y‖ ^ 2) +
      mol.tagEnergy X y * ‖U y‖ ^ 2 - s.energy * ‖U y‖ ^ 2 := by
    funext y
    dsimp only [F]
    rw [coulombEnergy_join]
    ring
  refine ⟨he.symm ▸ ((hK.add hV).sub hE), ?_⟩
  have hKV : Integrable (fun y => (1/2) * (∑ p, ‖G p y‖^2) +
      mol.coulombEnergy y * ‖U y‖ ^ 2 + mol.tagEnergy X y * ‖U y‖ ^ 2) := (hK.add hV)
  have hKF : Integrable (fun y => (1/2) * (∑ p, ‖G p y‖^2) +
      mol.coulombEnergy y * ‖U y‖ ^ 2) := hK
  rw [he, integral_sub hKV hE, integral_add hKF hV, integral_const_mul]
  rfl

theorem taggedForm_sum_spin {n : ℕ} {mol : Molecule}
    (s : State mol (n + 1)) (j : Fin (n + 1)) (X : Config 1)
    (hSlice : ∀ τ : Spins 1, ∃ t : State mol n,
      (∀ σ y, t.ψ σ y = s.ψ ((oneLeaves j).joinSpin (τ, σ)) ((oneLeaves j).join X y)) ∧
      ∀ σ p y, t.grad σ p y = s.grad ((oneLeaves j).joinSpin (τ, σ))
        ((oneLeaves j) (.inr p.1),p.2) ((oneLeaves j).join X y))
    (B : ℝ)
    (hFloor : ∀ τ : Spins 1,
      let e := oneLeaves j
      let U := fun σ y => s.ψ (e.joinSpin (τ, σ)) (e.join X y)
      let G := fun σ p y => s.grad (e.joinSpin (τ, σ)) (e (.inr p.1),p.2) (e.join X y)
      let N := ∑ σ, ∫ y, ‖U σ y‖ ^ 2
      B * N ≤ ((∑ σ, energyForm mol (U σ) (G σ)) +
        ∑ σ, ∫ y, mol.tagEnergy X y * ‖U σ y‖ ^ 2) - s.energy * N) :
    B * (∫ z, ‖s.spinor ((oneLeaves j).join X z)‖ ^ 2) ≤
      ∫ z, stayingFormDensity s j ((oneLeaves j).join X z) := by
  let e := oneLeaves j
  let U := fun σ z => s.ψ σ (e.join X z)
  let G := fun (σ : Spins (n + 1)) (p : Fin n × Fin 3) (z : Config n) => s.grad σ (e (.inr p.1), p.2) (e.join X z)
  let Q := fun σ z => (1 / 2) * (∑ p, ‖G σ p z‖ ^ 2) +
      (mol.coulombEnergy (e.join X z) - s.energy) * ‖U σ z‖ ^ 2
  have hH (τ : Spins 1) (σ : Spins n) : HasH1Gradient (U (e.joinSpin (τ, σ)))
      (G (e.joinSpin (τ, σ))) := by
    obtain ⟨t, hT, hG⟩ := hSlice τ
    have he : U (e.joinSpin (τ, σ)) = t.ψ σ := funext fun y => (hT σ y).symm
    have hg : G (e.joinSpin (τ, σ)) = t.grad σ :=
      funext fun p => funext fun y => (hG σ p y).symm
    rw [he, hg]
    exact t.hasH1Gradient σ
  have hInt (σ : Spins (n + 1)) : Integrable (Q σ) ∧ Integrable (fun y => ‖U σ y‖ ^ 2) := by
    obtain ⟨⟨τ, ς⟩, rfl⟩ := e.joinSpin.surjective σ
    exact ⟨(sliceForm_density_split s e X τ ς (hH τ ς)).1,
      (hH τ ς).integrable_sq⟩
  have hF (τ : Spins 1) : B * (∑ σ, ∫ z, ‖U (e.joinSpin (τ, σ)) z‖ ^ 2) ≤
      ∑ σ, ∫ z, Q (e.joinSpin (τ, σ)) z := by
    have h := hFloor τ
    change B * (∑ σ, ∫ z, ‖U (e.joinSpin (τ, σ)) z‖ ^ 2) ≤ _ at h
    have he (σ : Spins n) : (∫ y, Q (e.joinSpin (τ, σ)) y) =
        energyForm mol (U (e.joinSpin (τ, σ))) (G (e.joinSpin (τ, σ))) +
        (∫ y, mol.tagEnergy X y * ‖U (e.joinSpin (τ, σ)) y‖ ^ 2) -
        s.energy * ∫ y, ‖U (e.joinSpin (τ, σ)) y‖ ^ 2 :=
      (sliceForm_density_split s e X τ σ (hH τ σ)).2
    simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact h
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun τ _ => hF τ
  have hIdx (f : Spins (n + 1) → ℝ) :
      (∑ τ : Spins 1, ∑ σ : Spins n, f (e.joinSpin (τ, σ))) = ∑ σ, f σ := by
    rw [← e.joinSpin.sum_comp f, Fintype.sum_prod_type]
  rw [← Finset.mul_sum,
    hIdx (fun σ => ∫ z, ‖U σ z‖ ^ 2), hIdx (fun σ => ∫ z, Q σ z)] at hSum
  rw [← integral_finsetSum _ (fun σ _ => (hInt σ).1),
    ← integral_finsetSum _ (fun σ _ => (hInt σ).2)] at hSum
  change B * (∫ z, ‖s.spinor (e.join X z)‖ ^ 2) ≤ _
  rw [show (fun z => ‖s.spinor (e.join X z)‖ ^ 2) = fun z => ∑ σ, ‖U σ z‖ ^ 2 by
    funext z; exact s.length_sq (e.join X z)]
  refine hSum.trans_eq (integral_congr_ae (ae_of_all _ fun z => ?_))
  simp only [Q, U, G, stayingFormDensity, Finset.sum_add_distrib, ← Finset.mul_sum,
    State.spinor, EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm (f := fun σ (p : Fin n × Fin 3) =>
    ‖s.grad σ ((oneLeaves j) (.inr p.1), p.2) ((oneLeaves j).join X z)‖ ^ 2)]


/-- The automatic physical exterior floor gives the signed Laplacian lower
bound on the actual neutral spinor density. The tagged kinetic term stays
on the favorable side for taking the square root. -/
theorem eventually_neutralDensityLaplacian_lower :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), (∀ k, ‖g.position k‖ ≤ D) →
      ∀ (s : State g.molecule 3) (ion : State g.molecule 2), ion.IsGround →
      ∀ᵐ y : R3, 2 * D ≤ ‖y‖ → 4 / ‖y‖ ≤ δ →
        let W := ion.energy - s.energy - 1 / ‖y‖ - ((6 + 2 * C) * D) / ‖y‖ ^ 2
        4 * W * densityOf s.spinor y + 2 * neutralTaggedKinetic s y ≤ neutralDensityLaplacian s y := by
  obtain ⟨C, δ, hC, hδ, hFloor⟩ := eventually_actualTaggedExteriorIonicForm
  refine ⟨C, δ, hC, hδ, ?_⟩
  filter_upwards [hFloor] with D hFloor g hNuc s ion hi
  let W := fun r : ℝ => ion.energy - s.energy - 1 / r - ((6 + 2 * C) * D) / r ^ 2
  have hZ (j : Fin 3) : ∀ᵐ y : R3, 2 * D ≤ ‖y‖ → 4 / ‖y‖ ≤ δ →
      W ‖y‖ * (∫ z, ‖s.spinor (putAt j y z)‖ ^ 2) ≤
        ∫ z, stayingFormDensity s j (putAt j y z) := by
    have hX : ∀ᵐ X : Config 1, 2 * D ≤ ‖pos X 0‖ → 4 / ‖pos X 0‖ ≤ δ →
        W ‖pos X 0‖ * (∫ z, ‖s.spinor ((oneLeaves j).join X z)‖ ^ 2) ≤
          ∫ z, stayingFormDensity s j ((oneLeaves j).join X z) := by
      filter_upwards [s.exists_slice (oneLeaves j), hFloor g hNuc (oneLeaves j) s ion hi]
        with X hS hF
      intro hR hGap
      exact taggedForm_sum_spin s j X hS (W ‖pos X 0‖) (hF hR hGap)
    have hY := measurePreserving_oneAt.quasiMeasurePreserving.ae hX
    filter_upwards [hY] with y hy
    have hp : pos (oneAt y) 0 = y := by ext i; rfl
    simpa only [Function.comp_apply, hp, putAt] using hy
  have hAll := ae_all_iff.2 hZ
  filter_upwards [hAll, neutralDensityLaplacian_tagSplit s] with y hy hs
  intro hR hGap
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hy j hR hGap
  rw [← Finset.mul_sum] at hSum
  change W ‖y‖ * densityOf s.spinor y ≤ onePoint (stayingFormDensity s) y at hSum
  change 4 * W ‖y‖ * densityOf s.spinor y + 2 * neutralTaggedKinetic s y ≤ _
  rw [hs]
  linarith only [hSum]


/-- A continuous density representative from the actual neutral spinor,
smooth off the nuclei, with the exact weak Laplacian and the classical
gradient bound needed for taking the tagged norm. -/
theorem neutralSmoothDensityData {n : ℕ} {mol : Molecule} {s : State mol (n + 1)} (hs : s.IsGround) :
    ∃ ρ : R3 → ℝ, (ρ =ᵐ[volume] densityOf s.spinor) ∧ Continuous ρ ∧ (∀ y, 0 ≤ ρ y) ∧
      ContDiffOn ℝ ∞ ρ (range mol.position)ᶜ ∧ IsWeakLaplacian ρ (neutralDensityLaplacian s) ∧
      (∀ᵐ y, y ∈ (range mol.position)ᶜ →
        (∑ i, partialDeriv i ρ y ^ 2) ≤ 4 * ρ y * neutralTaggedKinetic s y) := by
  let Ω : Set R3 := (range mol.position)ᶜ
  have ho : IsOpen Ω := (finite_range mol.position).isClosed.isOpen_compl
  have h := neutralSpinor_groundH2 hs
  obtain ⟨ρ, K, hρ, hLip, hNonneg, _, l, hl, hlB⟩ := h.exists_lipschitz_density
  have hSmooth := h.contDiffOn_density hLip.continuous hρ
  refine ⟨ρ, hρ, hLip.continuous, hNonneg, hSmooth, ?_, ?_⟩
  · refine ⟨?_, fun η hη => ?_⟩
    · have hu2 := h.hasH1Gradient.memLp.integrable_norm_pow two_ne_zero
      have hg2 := fun q => (h.hasH1Gradient.memLp_gradient q).integrable_norm_pow two_ne_zero
      have h2 := (integral_mul_onePoint (φ := fun y => 4 * mol.potential y)
        (f := fun _ x => ‖s.spinor x‖ ^ 2) fun j =>
          ((h.hasH1Gradient.integrable_potential mol j).const_mul 4).congr
            (ae_of_all _ fun x => by simp only; ring)).1
      refine (Integrable.sub (integrable_onePoint fun j => ?_) h2).locallyIntegrable
      exact ((h.isBallBounded_restEnergy j).integrable.const_mul 4).add
        ((hu2.const_mul _).add ((integrable_finsetSum Finset.univ fun q _ => hg2 q).const_mul 2))
    · exact (integral_congr_ae (hρ.mono fun y hy => congrArg (fun z => z * Δ η y) hy)).trans
        (h.density_laplacian hη)
  · let d := densityGradient s.spinor s.spinorGradient
    have hg (i : Fin 3) : Integrable (d i) :=
      integrable_onePoint fun j =>
        (integrable_inner_of_memLp (s.hasH1Gradient_spinor.memLp_gradient (j, i))
          s.hasH1Gradient_spinor.memLp).const_mul 2
    have hWeak : HasWeakGradientOn Ω ρ d := by
      intro η hη hs i
      exact (integral_congr_ae (hρ.mono fun y hy =>
        congrArg (fun z : ℝ => partialDeriv i η y • z) hy)).trans
        (s.hasH1Gradient_spinor.density_weak η hη i)
    have hAE : ∀ᵐ y, ∀ i, y ∈ Ω → d i y = partialDeriv i ρ y :=
      ae_all_iff.2 fun i => hWeak.ae_eq_partialDeriv ho
        (fun i => (hg i).locallyIntegrable |> LocallyMemLp.of_locallyIntegrable) hSmooth i
    have hD : ∀ᵐ y, ∀ i, d i y ^ 2 ≤ 4 * (densityOf s.spinor y *
        onePoint (fun j x => ‖s.spinorGradient (j, i) x‖ ^ 2) y) :=
      ae_all_iff.2 fun i => s.hasH1Gradient_spinor.densityGradient_sq_le i
    have hInt : ∀ᵐ y, ∀ (i : Fin 3) (j : Fin (n + 1)),
        Integrable (fun z => ‖s.spinorGradient (j, i) (putAt j y z)‖ ^ 2) :=
      ae_all_iff.2 fun i => ae_integrable_putAt fun j =>
        s.hasH1Gradient_spinor.integrable_gradient_sq (j, i)
    filter_upwards [hρ, hAE, hD, hInt] with y hRy hAy hDy hIy hy
    have hK : (∑ i, onePoint (fun j x => ‖s.spinorGradient (j, i) x‖ ^ 2) y) =
        neutralTaggedKinetic s y := by
      simp only [onePoint, neutralTaggedKinetic]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (integral_finsetSum Finset.univ fun i _ => hIy i j).symm
    have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hDy i
    simp_rw [hAy _ hy, ← hRy, ← mul_assoc, ← Finset.mul_sum, hK] at hSum
    exact hSum

end MolecularGround.Fractional.ReciprocalCrossing
