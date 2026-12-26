module

public import MolecularGround.Analysis.Compactness
public import MolecularGround.Analysis.H2Continuity
public import MolecularGround.Analysis.MinimizerEquation
public import MolecularGround.FormalSolutions

/-!
# One electron: configurations and points

A configuration of one electron is a point of `ℝ³`. A localized solution for one electron has a
continuous representative, which solves the equation of a bound state.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround

lemma partialDeriv_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : ι ≃ κ) {f : EuclideanSpace ℝ κ → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : ι) (x : EuclideanSpace ℝ ι) :
    partialDeriv i (fun x => f (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s x)) x =
      partialDeriv (s i) f (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s x) := by
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s
  have h := ((hf.differentiable (by simp) (T x)).hasFDerivAt.comp x
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ).hasFDerivAt)
  change partialDeriv i (f ∘ T) x = partialDeriv (s i) f (T x)
  rw [partialDeriv,h.fderiv,partialDeriv]
  change fderiv ℝ f (T x) (T (EuclideanSpace.single i 1)) = _
  rw [EuclideanSpace.piLpCongrLeft_single]

lemma laplacian_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : ι ≃ κ) {f : EuclideanSpace ℝ κ → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : EuclideanSpace ℝ ι) :
    Δ (fun x => f (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s x)) x =
      Δ f (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s x) := by
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s
  change Δ (f ∘ T) x = Δ f (T x)
  rw [laplacian_eq_sum_partialDeriv (hf.comp T.contDiff),laplacian_eq_sum_partialDeriv hf]
  change ∑ i, partialDeriv i (partialDeriv i (fun x => f (T x))) x = _
  have h (i : ι) : partialDeriv i (fun x => f (T x)) =
      fun x => partialDeriv (s i) f (T x) := funext (partialDeriv_reindex s hf i)
  calc
    _ = (∑ i, partialDeriv (s i) (partialDeriv (s i) f) (T x)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [h i]
      exact partialDeriv_reindex s (contDiff_partialDeriv hf (s i)) i x
    _ = _ := Equiv.sum_comp s (fun i : κ => partialDeriv i (partialDeriv i f) (T x))

def oneCoord : Fin 3 ≃ Fin 1 × Fin 3 where
  toFun i := (0,i)
  invFun i := i.2
  left_inv i := rfl
  right_inv i := by rcases i with ⟨a,i⟩; exact Prod.ext (Subsingleton.elim (0 : Fin 1) a) rfl

abbrev oneConfig : R3 ≃ₗᵢ[ℝ] Config 1 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ oneCoord

lemma pos_oneConfig (x : R3) (j : Fin 1) : pos (oneConfig x) j = x := by
  ext a
  have hj : j = 0 := Subsingleton.elim _ _
  simp [pos,oneConfig,oneCoord,hj,LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft'_apply]

lemma coulombEnergy_oneConfig (mol : Molecule) (x : R3) :
    mol.coulombEnergy (oneConfig x) = -mol.potential x := by
  simp [Molecule.coulombEnergy,pos_oneConfig]

/-- A localized solution of one electron that is not zero is a bound state in its continuous
representative. -/
theorem IsLocalizedSolution.to_boundState {mol : Molecule} {b : ℝ}
    {w : Config 1 → ℂ} (hw : IsLocalizedSolution mol b w) (hn : ¬ w =ᵐ[volume] 0) :
    ∃ u : R3 → ℂ, IsBoundState mol b u ∧ u =ᵐ[volume] fun x => w (oneConfig x) := by
  obtain ⟨g,hg⟩ := hw.exists_isH2Solution
  let f := fun x => w (oneConfig x)
  let dg := fun i x => g (oneCoord i) (oneConfig x)
  let l := fun x => (-2*(mol.potential x+b)) • f x
  have hf := hg.hasH1Gradient.reindex oneCoord
  have hl : MemLp l 2 volume := by
    have h := hg.memLp_laplacian.comp_measurePreserving oneConfig.measurePreserving
    have he : (fun x => (2*(mol.coulombEnergy x-b)) • w x) ∘ oneConfig = l := by
      funext x
      simp only [l,f,Function.comp_apply,coulombEnergy_oneConfig]
      congr 1
      ring
    rwa [he] at h
  have h2 : HasH2Laplacian f dg l := by
    refine ⟨hf,hl,fun η hη => ?_⟩
    have hζ : IsTest (fun y => η (oneConfig.symm y)) :=
      ⟨hη.smooth.comp oneConfig.symm.contDiff,hη.compact.comp_homeomorph oneConfig.symm.toHomeomorph⟩
    have h := hg.weak _ hζ
    rw [← oneConfig.measurePreserving.integral_comp oneConfig.toHomeomorph.measurableEmbedding,
      ← oneConfig.measurePreserving.integral_comp oneConfig.toHomeomorph.measurableEmbedding] at h
    have hLap (x : R3) : Δ (fun y => η (oneConfig.symm y)) (oneConfig x) = Δ η x := by
      rw [show oneConfig.symm = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ oneCoord.symm from LinearIsometryEquiv.piLpCongrLeft_symm oneCoord,
        laplacian_reindex oneCoord.symm hη.smooth]
      exact congrArg (Δ η) (oneConfig.symm_apply_apply x)
    simp only [Function.comp_apply,oneConfig.symm_apply_apply,hLap,coulombEnergy_oneConfig] at h
    rw [h]
    apply integral_congr_ae
    filter_upwards with x
    change η x • (2*(-mol.potential x-b)) • w (oneConfig x) = η x • l x
    dsimp [l,f]
    congr 2
    ring
  obtain ⟨u,huc,huf⟩ := h2.exists_continuous_representative
  have huLp := hf.memLp.ae_eq huf.symm
  have hne : u ≠ 0 := by
    intro hz
    have hh : f =ᵐ[volume] 0 := huf.symm.trans (.of_eq hz)
    have hh' := oneConfig.symm.measurePreserving.quasiMeasurePreserving.ae hh
    apply hn
    filter_upwards [hh'] with y hy
    simpa only [f,Function.comp_apply,oneConfig.apply_symm_apply,Pi.zero_apply] using hy
  refine ⟨u,⟨hne,huc,huLp,fun η hη => ?_⟩,huf⟩
  have hζ : IsTest (fun y => η (oneConfig.symm y)) :=
    ⟨hη.smooth.comp oneConfig.symm.contDiff,hη.compact.comp_homeomorph oneConfig.symm.toHomeomorph⟩
  have hh := hw.equation _ hζ
  rw [← oneConfig.measurePreserving.integral_comp oneConfig.toHomeomorph.measurableEmbedding] at hh
  have he (x : R3) : mol.hamiltonian (fun y => η (oneConfig.symm y)) (oneConfig x) =
      mol.oneElectron η x := by
    rw [Molecule.hamiltonian,Molecule.oneElectron,coulombEnergy_oneConfig]
    have hLap : Δ (fun y => η (oneConfig.symm y)) (oneConfig x) = Δ η x := by
      rw [show oneConfig.symm = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ oneCoord.symm from LinearIsometryEquiv.piLpCongrLeft_symm oneCoord,
        laplacian_reindex oneCoord.symm hη.smooth]
      exact congrArg (Δ η) (oneConfig.symm_apply_apply x)
    rw [hLap,oneConfig.symm_apply_apply]
    ring
  rw [← hh]
  exact integral_congr_ae (huf.mono fun x hx => by
    change (mol.oneElectron η x-b*η x) • u x =
      (mol.hamiltonian (fun y => η (oneConfig.symm y)) (oneConfig x)-b*η (oneConfig.symm (oneConfig x))) • f x
    rw [hx,he,oneConfig.symm_apply_apply])

end MolecularGround
