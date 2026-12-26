module
public import MolecularGround.Analysis.LocalTagLinearity
open Filter Topology
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {m : ℕ} {C : Set (Config m)} {X : Config m}

/-- After division by the scalar amplitude, a derivative acts by an
ordinary derivative plus multiplication by the derivative of its log. -/
lemma partialDeriv_exp_smul_normalized (g : Config m→ℝ) (f : Config m→ℂ)
    (hg : DifferentiableAt ℝ g X) (hf : DifferentiableAt ℝ f X)
    (a : Fin m × Fin 3) :
    partialDeriv a (fun Y=>Real.exp (g Y) • f Y) X =
      Real.exp (g X) • (partialDeriv a f X+partialDeriv a g X • f X) := by
  rw [partialDeriv_smul hg.exp hf,partialDeriv_exp hg,smul_add,smul_smul]

/-- A second derivative introduces at most two logarithmic factors when
the log amplitude depends linearly on the log parameter. -/
lemma partialDeriv_twice_exp_smul_normalized (g : Config m→ℝ) (f : Config m→ℂ)
    (hC : IsOpen C) (hX : X∈C)
    (hg : ContDiffOn ℝ ∞ g C) (hf : ContDiffOn ℝ ∞ f C)
    (a b : Fin m × Fin 3) :
    partialDeriv a (partialDeriv b (fun Y=>Real.exp (g Y) • f Y)) X =
      Real.exp (g X) •
        (partialDeriv a (partialDeriv b f) X+
         partialDeriv a (partialDeriv b g) X • f X+
         partialDeriv b g X • partialDeriv a f X+
         partialDeriv a g X • partialDeriv b f X+
         (partialDeriv a g X*partialDeriv b g X) • f X) := by
  have hd (Y : Config m) (hY : Y∈C) :
      partialDeriv b (fun Y=>Real.exp (g Y) • f Y) Y=
        Real.exp (g Y) • (partialDeriv b f Y+partialDeriv b g Y • f Y) :=
    partialDeriv_exp_smul_normalized g f
      ((hg.contDiffAt (hC.mem_nhds hY)).differentiableAt (by simp))
      ((hf.contDiffAt (hC.mem_nhds hY)).differentiableAt (by simp)) b
  have hnear : partialDeriv b (fun Y=>Real.exp (g Y) • f Y) =ᶠ[𝓝 X]
      fun Y=>Real.exp (g Y) • (partialDeriv b f Y+partialDeriv b g Y • f Y) := by
    filter_upwards [hC.mem_nhds hX] with Y hY
    exact hd Y hY
  rw [partialDeriv,hnear.fderiv_eq]
  change partialDeriv a (fun Y=>Real.exp (g Y) • (partialDeriv b f Y+partialDeriv b g Y • f Y)) X=_
  have hg' := (hg.contDiffAt (hC.mem_nhds hX)).differentiableAt (by simp)
  have hf' := (hf.contDiffAt (hC.mem_nhds hX)).differentiableAt (by simp)
  have hdg := ((contDiffOn_partialDeriv hC hg b).contDiffAt (hC.mem_nhds hX)).differentiableAt (by simp)
  have hdf := ((contDiffOn_partialDeriv hC hf b).contDiffAt (hC.mem_nhds hX)).differentiableAt (by simp)
  have hdf' : DifferentiableAt ℝ (fun Y=>partialDeriv b f Y+partialDeriv b g Y • f Y) X := hdf.add (hdg.smul hf')
  rw [partialDeriv_exp_smul_normalized g _ hg' hdf' a]
  have hs : DifferentiableAt ℝ (fun Y=>partialDeriv b g Y • f Y) X := hdg.smul hf'
  rw [partialDeriv_add hdf hs a,partialDeriv_smul hdg hf' a]
  simp only [smul_add,smul_smul]
  abel

lemma laplacian_exp_smul_normalized (g : Config m→ℝ) (f : Config m→ℂ)
    (hC : IsOpen C) (hX : X∈C)
    (hg : ContDiffOn ℝ ∞ g C) (hf : ContDiffOn ℝ ∞ f C) :
    Δ (fun Y=>Real.exp (g Y) • f Y) X =
      Real.exp (g X) •
        (Δ f X + ∑ a : Fin m × Fin 3,
          ((2*partialDeriv a g X) • partialDeriv a f X+
          (partialDeriv a (partialDeriv a g) X+(partialDeriv a g X)^2) • f X)) := by
  have hs : ContDiffAt ℝ ∞ (fun Y=>Real.exp (g Y) • f Y) X := (hg.exp.smul hf).contDiffAt (hC.mem_nhds hX)
  rw [laplacian_eq_sum_partialDeriv_at hs,laplacian_eq_sum_partialDeriv_at (hf.contDiffAt (hC.mem_nhds hX))]
  simp_rw [partialDeriv_twice_exp_smul_normalized g f hC hX hg hf]
  rw [←Finset.smul_sum,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [pow_two,add_smul,show (2:ℝ)*partialDeriv a g X=partialDeriv a g X+partialDeriv a g X by ring,add_smul]
  abel

/-- The exact log of the amplitude in a physical tag coefficient.
It is affine in the two scalar parameters (power and log). -/
def seriesLogAmplitude (γ : Config m→ℝ) (p l : ℝ) (X : Config m) : ℝ :=
  p*Real.log ‖X‖ - γ X*Real.log ‖X‖ - l*γ X

lemma seriesLogAmplitude_smooth {γ : Config m→ℝ}
    (hγ : IsConeExponent C γ) (p l : ℝ) :
    ContDiffOn ℝ ∞ (seriesLogAmplitude γ p l) C :=
  ((contDiffOn_const.mul hγ.cone.contDiffOn_log_norm).sub hγ.contDiffOn_logPower).sub
    (contDiffOn_const.mul hγ.smooth)

lemma seriesLogAmplitude_exp {γ : Config m→ℝ} (p l : ℝ) {X : Config m}
    (hX : X≠0) :
    Real.exp (seriesLogAmplitude γ p l X) =
      Real.exp (-(l*γ X))*‖X‖^(p-γ X) := by
  unfold seriesLogAmplitude
  rw [Real.rpow_def_of_pos (norm_pos_iff.2 hX),←Real.exp_add]
  congr 1
  ring

end MolecularGround
