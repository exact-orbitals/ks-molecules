module

public import MolecularGround.Fractional.TrimerIonNodalMinimizers
public import MolecularGround.Fractional.TrimerIonFixedGap

/-! Scalar ground-line simplicity for the same actual physical ion. -/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.PhysicalPair

open ReciprocalCrossing

variable {D : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)

private theorem ionMode_hasH2 : ∃ df, IsH2Solution g.molecule P.ion.energy P.ionMode df := by
  let σ : Spins 2 := ![0,1]
  have h : IsH2Solution g.molecule P.ion.energy (P.ion.ψ σ) (P.ion.grad σ) :=
    (P.ion.hasH1Gradient σ).hasH2Laplacian_of_equation
      fun _ hη => P.ion.equation P.hi.1.2.le P.hi.1.excess_eq_zero σ hη
  have h₂ := (show HasH2Laplacian _ _ _ from h).const_smul (Real.sqrt 2)
  have hF := P.ionMode_ae
  let c := fun x : Config 2 => 2 * (g.molecule.coulombEnergy x-P.ion.energy)
  have hL : (fun x => c x • P.ionMode x) =ᵐ[volume] fun x => Real.sqrt 2 • (c x • P.ion.ψ σ x) := by
    filter_upwards [hF] with x hx
    rw [hx]
    module
  refine ⟨_,⟨h₂.hasH1Gradient.congr_ae hF, h₂.memLp_laplacian.ae_eq hL.symm, fun η hη => ?_⟩⟩
  exact (integral_congr_ae (hF.mono fun x hx => congrArg (fun t : ℂ => Δ η x • t) hx)).trans
    ((h₂.weak η hη).trans (integral_congr_ae (hL.symm.mono fun x hx =>
      congrArg (fun t : ℂ => η x • t) hx)))

private theorem nonzero_realGround_inner {mol : Molecule} {ion : State mol 2} (hi : ion.IsGround)
    {u v : Config 2 → ℝ} {du dv : Fin 2 × Fin 3 → Config 2 → ℝ}
    (hu : HasH2Laplacian u du (fun x => (2*(mol.coulombEnergy x-ion.energy))*u x))
    (hv : HasH2Laplacian v dv (fun x => (2*(mol.coulombEnergy x-ion.energy))*v x))
    (hun : ¬ u =ᵐ[volume] 0) (hvn : ¬ v =ᵐ[volume] 0) :
    (∫ x, u x * v x) ≠ 0 := by
  have hU := (realIonicGround_sign hi hu).resolve_left hun
  have hV := (realIonicGround_sign hi hv).resolve_left hvn
  have hsign : (∀ᵐ x, 0 < u x * v x) ∨ (∀ᵐ x, u x * v x < 0) := by
    obtain hup | hum := hU <;> obtain hvp | hvm := hV
    · exact Or.inl (hup.mp (hvp.mono fun _ h₂ h₁ => mul_pos h₁ h₂))
    · exact Or.inr (hup.mp (hvm.mono fun _ h₂ h₁ => mul_neg_of_pos_of_neg h₁ h₂))
    · exact Or.inr (hum.mp (hvp.mono fun _ h₂ h₁ => mul_neg_of_neg_of_pos h₁ h₂))
    · exact Or.inl (hum.mp (hvm.mono fun _ h₂ h₁ => mul_pos_of_neg_of_neg h₁ h₂))
  have hI : Integrable (fun x => u x * v x) :=
    L2Limit.integrable_smul hu.hasH1Gradient.memLp hv.hasH1Gradient.memLp
  intro hz
  obtain hp | hm := hsign
  · have h := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ hx => hx.le) hI).mp hz
    obtain ⟨x,hpx,h0⟩ := (hp.and h).exists
    exact hpx.ne' h0
  · have h' : (∫ x, -(u x*v x)) = 0 := by rw [integral_neg,hz,neg_zero]
    have h := (integral_eq_zero_iff_of_nonneg_ae (hm.mono fun _ hx => neg_nonneg.mpr hx.le) hI.neg).mp h'
    obtain ⟨x,hmx,h0⟩ := (hm.and h).exists
    exact hmx.ne (neg_eq_zero.mp h0)

private theorem realGround_proportional {mol : Molecule} {ion : State mol 2} (hi : ion.IsGround)
    {u v : Config 2 → ℝ} {du dv : Fin 2 × Fin 3 → Config 2 → ℝ}
    (hu : HasH2Laplacian u du (fun x => (2*(mol.coulombEnergy x-ion.energy))*u x))
    (hv : HasH2Laplacian v dv (fun x => (2*(mol.coulombEnergy x-ion.energy))*v x))
    (hV : (∫ x, v x^2) = 1) :
    ∃ c : ℝ, u =ᵐ[volume] fun x => c * v x := by
  let c := ∫ x, v x*u x
  let w := fun x => u x-c*v x
  have hVn : ¬ v =ᵐ[volume] 0 := by
    intro hn
    have hz : (∫ x,v x^2) = 0 := integral_eq_zero_of_ae (hn.mono fun x hx => by simp [hx])
    exact zero_ne_one (hz.symm.trans hV)
  have hw : HasH2Laplacian w (fun i x => du i x-c*dv i x)
      (fun x => (2*(mol.coulombEnergy x-ion.energy))*w x) := by
    convert hu.sub (hv.const_smul c) using 1
    funext x
    simp only [w,smul_eq_mul]
    ring
  have hDot : (∫ x, v x*w x) = 0 := by
    have hIv : Integrable (fun x => v x^2) := by
      simpa only [Real.norm_eq_abs,sq_abs] using hv.hasH1Gradient.integrable_sq
    have hI : Integrable (fun x => v x*u x) :=
      L2Limit.integrable_smul hv.hasH1Gradient.memLp hu.hasH1Gradient.memLp
    have hE (x : Config 2) : v x*w x = v x*u x-c*v x^2 := by dsimp [w]; ring
    simp_rw [hE]
    rw [integral_sub hI (hIv.const_mul c), integral_const_mul,hV,mul_one,show (∫ x, v x*u x) = c from rfl,sub_self]
  have hwz : w =ᵐ[volume] 0 := by
    by_contra hn
    exact (nonzero_realGround_inner hi hv hw hVn hn) hDot
  exact ⟨c,hwz.mono fun x hx => sub_eq_zero.mp hx⟩

/-- The scalar ground space of the actual physical ionic singlet is a
single complex line. The proof uses form positivity and the exact ionic energy. -/
theorem scalarIonGroundLine : P.ScalarIonGroundLine := by
  intro u du hU
  obtain ⟨dφ,hφ⟩ := P.ionMode_hasH2
  let e := fun x : Config 2 => 2*(g.molecule.coulombEnergy x-P.ion.energy)
  have hReal {q : Config 2 → ℂ} {dq : Fin 2 × Fin 3 → Config 2 → ℂ}
      (hq : IsH2Solution g.molecule P.ion.energy q dq) :
      HasH2Laplacian (fun x => (q x).re) (fun i x => (dq i x).re) (fun x => e x * (q x).re) := by
    simpa only [IsH2Solution,Complex.reCLM_apply,map_smul,smul_eq_mul,e] using
      (show HasH2Laplacian _ _ _ from hq).clm Complex.reCLM
  have hImag {q : Config 2 → ℂ} {dq : Fin 2 × Fin 3 → Config 2 → ℂ}
      (hq : IsH2Solution g.molecule P.ion.energy q dq) :
      HasH2Laplacian (fun x => (q x).im) (fun i x => (dq i x).im) (fun x => e x * (q x).im) := by
    simpa only [IsH2Solution,Complex.imCLM_apply,map_smul,smul_eq_mul,e] using
      (show HasH2Laplacian _ _ _ from hq).clm Complex.imCLM
  have hφmass : (∫ x, (P.ionMode x).re^2) = 1 := by
    have hN : (∫ x, ‖P.ionMode x‖^2) = 1 := by
      rw [← toReal_eLpNorm_sq (Lp.memLp P.ionMode),← Lp.norm_def,P.ionMode_norm,one_pow]
    refine (integral_congr_ae ?_).trans hN
    filter_upwards [P.ionMode_real] with x hx
    have he : (P.ionMode x : ℂ) = ((P.ionMode x).re : ℂ) :=
      Complex.ext (by simp) (by simpa using hx)
    rw [he]
    simp [Complex.norm_real]
  obtain ⟨a,ha⟩ := realGround_proportional P.hi.1 (hReal hU) (hReal hφ) hφmass
  obtain ⟨b,hb⟩ := realGround_proportional P.hi.1 (hImag hU) (hReal hφ) hφmass
  let c := (a:ℂ) + (b:ℂ) * Complex.I
  refine ⟨c,Lp.ext ?_⟩
  filter_upwards [ha,hb,P.ionMode_real,Lp.coeFn_smul c P.ionMode] with x hx hy hr hs
  change (u x).re = a * (P.ionMode x).re at hx
  change (u x).im = b * (P.ionMode x).re at hy
  rw [hs]
  change u x = c * P.ionMode x
  apply Complex.ext
  · simp [c,Complex.mul_re,hr,hx]
  · simp [c,Complex.mul_im,hr,hy]


/-- The unconditional fixed-molecule form gap after removing the actual
scalar ionic mode. No positive lower bound uniform in separation is claimed. -/
theorem eventually_fixedScalarIonGap (G : IonProductGap) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : PhysicalPair g),
      ∃ δ > 0, ∀ {u : Config 2 → ℂ} {du : Fin 2 × Fin 3 → Config 2 → ℂ}
        (hu : HasH1Gradient u du), ⟪P.ionMode, hu.memLp.toLp u⟫_ℂ = 0 →
        (P.ion.energy + δ) * (∫ y, ‖u y‖^2) ≤ energyForm g.molecule u du := by
  filter_upwards [eventually_scalarIonGap G] with D h g P
  exact h g P P.scalarIonGroundLine

end MolecularGround.Fractional.Trimer.PhysicalPair
