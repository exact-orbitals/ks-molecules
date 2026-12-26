module

public import MolecularGround.Analysis.CartesianLogCoefficient
public import MolecularGround.Analysis.FreeConeSystem

/-!
# The formal solution if one electron stays

The coefficients of the expansion at `l - λ` in place of `l` form a formal solution whose phase is
the exponent of the electrons that leave.
-/

open MeasureTheory Filter Topology Metric
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {m : ℕ}

/-- With the factor `e^{λγ}` and `l - λ` in the coefficient, a term of the series at `l` is the term
at `l - λ`. -/
lemma group_seriesTerm_shift {A : Config m → ℝ} {p : ℤ}
    (b : ℝ → Config m → ℂ) (l lam : ℝ) :
    seriesTerm A p (fun l X => Real.exp (lam*A X) • b (l-lam) X) l =
      seriesTerm A p b (l-lam) := by
  funext X
  simp only [seriesTerm,smul_smul]
  have he : l+Real.log ‖X‖-lam = l-lam+Real.log ‖X‖ := by ring
  rw [he,mul_right_comm,← Real.exp_add]
  congr 2
  ring

/-- The formal equation for the coefficients at `l - λ`, with the electron that stays at a point of
`ℝ³`. -/
lemma freeCone_formal_equation {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
    {ι : Type} {F : ι → ℕ → LogCoefficient m 1} (σ : ι)
    (hSolve : SolvesFormally mol 1 D L C (fun _ => 0) (fun _ => ∅) (fun _ _ _ _ _ => 0) F)
    (G : ∀ s, CartesianLogCoefficient (F σ s)) :
    ∀ (J : ℕ) (l lam : ℝ) (η : R3 → ℝ), IsTest η → ∀ X ∈ C,
    let term (i : ℕ) (y : R3) : Config m → ℂ :=
      seriesTerm (tagExponent mol 1 D) (-i) (fun l X => Real.exp (lam * tagExponent mol 1 D X) •
        (G i).value (l-lam) X y) l
    ∫ y, ((mol.oneElectron η y - L * η y) • term J y X +
      η y • ∑ i ∈ Finset.range J, mol.tagOperator D (J - i) (fun _ : Fin 1 => y) (term i y) X) = 0 := by
  intro J l lam η hη X hX
  let ζ := fun y => η (oneConfig.symm y)
  have hζ : IsTest ζ := ⟨hη.smooth.comp oneConfig.symm.contDiff,
    hη.compact.comp_homeomorph oneConfig.symm.toHomeomorph⟩
  have h := hSolve σ J (l-lam) ζ hζ X hX
  have he (x : R3) : mol.hamiltonian ζ (oneConfig x) = mol.oneElectron η x := by
    rw [Molecule.hamiltonian,Molecule.oneElectron,coulombEnergy_oneConfig]
    have hLap : Δ ζ (oneConfig x) = Δ η x := by
      change Δ (fun y => η (oneConfig.symm y)) (oneConfig x) = _
      rw [show oneConfig.symm = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ oneCoord.symm
        from LinearIsometryEquiv.piLpCongrLeft_symm oneCoord,laplacian_reindex oneCoord.symm hη.smooth]
      exact congrArg (Δ η) (oneConfig.symm_apply_apply x)
    have hζx : ζ (oneConfig x)=η x := by
      change η (oneConfig.symm (oneConfig x)) = η x
      rw [oneConfig.symm_apply_apply]
    rw [hLap,hζx]
    ring
  have hz (y : R3) : ζ (oneConfig y) = η y := by
    change η (oneConfig.symm (oneConfig y)) = η y
    rw [oneConfig.symm_apply_apply]
  dsimp only at h
  simp only [Finset.sum_empty,sub_zero,Int.ofNat_zero,zero_sub] at h
  rw [← oneConfig.measurePreserving.integral_comp oneConfig.toHomeomorph.measurableEmbedding] at h
  rw [← h]
  apply integral_congr_ae
  have hvalues : ∀ᵐ y : R3, ∀ s l X, (G s).value l X y = (F σ s).value l X (oneConfig y) :=
    ae_all_iff.2 fun s => (G s).ae_value_eq
  filter_upwards [hvalues] with y hy
  have hterm (i : ℕ) :
      seriesTerm (tagExponent mol 1 D) (-i) (fun l X => Real.exp (lam * tagExponent mol 1 D X) •
        (G i).value (l-lam) X y) l =
      seriesTerm (tagExponent mol 1 D) (-i) (fun l X => (F σ i).value l X (oneConfig y)) (l-lam) := by
    have hh := group_seriesTerm_shift (A:=tagExponent mol 1 D) (p:=-(i:ℤ))
      (fun t X => (G i).value t X y) l lam
    rw [hh]
    have hEq : (fun t X => (G i).value t X y) = fun t X => (F σ i).value t X (oneConfig y) :=
      funext fun t => funext fun X => hy i t X
    rw [hEq]
  have hpos : (pos (oneConfig y)) = fun _ : Fin 1 => y := funext (pos_oneConfig y)
  simp only [Function.comp_apply,Finset.sum_empty,sub_zero,Nat.cast_zero,zero_sub,he,hz,hpos,hterm]

/-- A first coefficient that is not zero is a bound state. -/
lemma CartesianLogCoefficient.boundState_of_localized {F : LogCoefficient m 1}
    (G : CartesianLogCoefficient F) {mol : Molecule} {L : ℝ} {X : Config m}
    (hLoc : IsLocalizedSolution mol L (F.value 0 X)) (hne : G.value 0 X ≠ 0) :
    IsBoundState mol L (G.value 0 X) := by
  have hae : G.value 0 X =ᵐ[volume] fun y => F.value 0 X (oneConfig y) :=
    G.ae_value_eq.mono fun y hy => hy 0 X
  have hFne : ¬ F.value 0 X =ᵐ[volume] 0 := by
    intro h
    have h1 := oneConfig.measurePreserving.quasiMeasurePreserving.ae h
    have h2 : G.value 0 X =ᵐ[volume] 0 := hae.trans h1
    have h3 : G.value 0 X = 0 := by
      funext y
      change G.value 0 X y = (0:ℂ)
      have hc : ContinuousOn (fun _ : R3 => (0:ℂ)) Set.univ := continuousOn_const
      have hh : G.value 0 X =ᵐ[volume] (fun _ => (0:ℂ)) := h2
      exact Measure.eqOn_open_of_ae_eq (μ:=volume) (U:=Set.univ)
        (by simpa only [Measure.restrict_univ] using hh) isOpen_univ (G.continuous_value 0 X).continuousOn hc (Set.mem_univ y)
    exact hne h3
  obtain ⟨u,hu,hue⟩ := hLoc.to_boundState hFne
  have h : G.value 0 X = u := by
    funext y
    exact Measure.eqOn_open_of_ae_eq (μ:=volume) (U:=Set.univ)
      (by simpa using hae.trans hue.symm) isOpen_univ (G.continuous_value 0 X).continuousOn hu.continuous.continuousOn (Set.mem_univ y)
  rwa [h]

lemma CartesianLogCoefficient.log_free_of_localized {F : LogCoefficient m 1}
    (G : CartesianLogCoefficient F) {X : Config m} (h : ∀ l, F.value l X = F.value 0 X)
    (l : ℝ) : G.value l X = G.value 0 X := by
  have h1 : G.value l X =ᵐ[volume] G.value 0 X := by
    filter_upwards [G.ae_value_eq] with y hy
    rw [hy l X,hy 0 X,h l]
  funext y
  exact Measure.eqOn_open_of_ae_eq (μ:=volume) (U:=Set.univ)
    (by simpa using h1) isOpen_univ (G.continuous_value l X).continuousOn
    (G.continuous_value 0 X).continuousOn (Set.mem_univ y)

lemma CartesianLogCoefficient.zero_at_origin {F : LogCoefficient m 1} (G : CartesianLogCoefficient F)
    (h : ∀ j, VanishesWhen (0:Fin 1) 0 (F.space j)) (l : ℝ) (X : Config m) :
    G.value l X 0 = 0 := by
  have hu (j : Fin F.size) : G.u j 0=0 := by
    obtain ⟨w,hw,hspace⟩ := G.weight
    obtain ⟨_,g,l,h2,_⟩ := hspace j
    exact (h j).oneConfig_zero (G.continuous j) (G.ae_eq j) h2.hasH1Gradient.memLp
  simp [CartesianLogCoefficient.value,hu]

/-- The first coefficient is not zero on a smaller open cone, because it is continuous and
homogeneous. -/
lemma CartesianLogCoefficient.nonzero_cone {F : LogCoefficient m 1} (G : CartesianLogCoefficient F)
    {C : Set (Config m)} (hC : IsDirectionCone C) (hF : F.IsRegular C)
    {X₀ : Config m} (hx : X₀ ∈ C) (hne : G.value 0 X₀ ≠ 0) :
    ∃ C' ⊆ C, IsDirectionCone C' ∧ ∀ X ∈ C', G.value 0 X ≠ 0 := by
  obtain ⟨y₀,hy₀⟩ : ∃ y, G.value 0 X₀ y ≠ 0 := by
    contrapose! hne
    exact funext hne
  let C' := C ∩ {X | G.value 0 X y₀ ≠ 0}
  have hsub : C' ⊆ C := Set.inter_subset_left
  have hnon : C'.Nonempty := ⟨X₀,hx,hy₀⟩
  have hopen : IsOpen C' := by
    have hcont := G.value_continuousOn hF 0 y₀
    apply isOpen_iff_mem_nhds.2
    intro X hX
    have hCX := hC.isOpen.mem_nhds hX.1
    have hct := hcont.continuousAt hCX
    have hn : {z : ℂ | z ≠ 0} ∈ 𝓝 (G.value 0 X y₀) :=
      isClosed_singleton.isOpen_compl.mem_nhds hX.2
    filter_upwards [hCX,hct.eventually hn] with Y hY hYn using And.intro hY hYn
  have hcone : IsDirectionCone C' :=
    ⟨hopen,hnon,fun t ht X hX =>
      ⟨hC.smul_mem t ht X hX.1,by simpa [G.value_homogeneous hF 0 y₀ t ht X hX.1] using hX.2⟩,
      fun X hX => hC.separated X hX.1⟩
  exact ⟨C',hsub,hcone,fun X hX hzero => hX.2 (congrFun hzero y₀)⟩

end MolecularGround

namespace MolecularGround

open MeasureTheory Filter Topology Metric
open scoped ContDiff Laplacian

variable {m : ℕ}

lemma group_formal_of_cone {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
    {ι : Type} {F : ι → ℕ → LogCoefficient m 1} (σ : ι)
    (hm : 2 ≤ m) (hD : 0 < D) (hC : IsDirectionCone C)
    (hreg : ∀ s, (F σ s).IsRegular C)
    (hsolve : SolvesFormally mol 1 D L C (fun _ => 0) (fun _ => ∅) (fun _ _ _ _ _ => 0) F)
    (hzero : ∀ s j, VanishesWhen (0:Fin 1) 0 ((F σ s).space j))
    (hlead : ∀ X ∈ C, IsLocalizedSolution mol L ((F σ 0).value 0 X) ∧
      ∀ l, (F σ 0).value l X = (F σ 0).value 0 X)
    (hnonzero : ∃ X ∈ C, ¬ (F σ 0).value 0 X =ᵐ[volume] 0) :
    HasGroupSolution mol L := by
  let G : ∀ s, CartesianLogCoefficient (F σ s) :=
    fun s => Classical.choice ((hreg s).exists_cartesian)
  obtain ⟨X₀,hX₀,hFn⟩ := hnonzero
  have hGn : (G 0).value 0 X₀ ≠ 0 := by
    intro hz
    have h1 : (fun y => (F σ 0).value 0 X₀ (oneConfig y)) =ᵐ[volume] 0 := by
      filter_upwards [(G 0).ae_value_eq] with y hy
      simpa [hz] using (hy 0 X₀).symm
    have h2 := oneConfig.symm.measurePreserving.quasiMeasurePreserving.ae h1
    exact hFn (h2.mono fun y hy => by change (F σ 0).value 0 X₀ (oneConfig (oneConfig.symm y)) = 0 at hy; simpa only [oneConfig.apply_symm_apply,Pi.zero_apply] using hy)
  obtain ⟨C',hsub,hC',hGn'⟩ := (G 0).nonzero_cone hC (hreg 0) hX₀ hGn
  let b := fun i l lam X y => (G i).value (l-lam) X y
  refine ⟨m,D,C',b,hm,hD,hC',?_⟩
  refine ⟨fun i => ?_,fun X hX => ?_,fun i l lam X hX => ?_,fun J l lam η hη X hX => ?_⟩
  · obtain ⟨w,hw,N,u,c,huc,hcc,he⟩ := (G i).shifted_finite (hreg i)
    refine ⟨w,hw,N,u,c,huc,fun j p q => ?_,fun l lam X hX y => he l lam X (hsub hX) y⟩
    exact ⟨(hcc j p q).1.mono hsub, fun t ht X hX => (hcc j p q).2 t ht X (hsub hX)⟩
  · have hl := hlead X (hsub hX)
    refine ⟨?_,fun l lam => ?_⟩
    · simpa [b] using (G 0).boundState_of_localized hl.1 (hGn' X hX)
    · simpa [b] using (G 0).log_free_of_localized hl.2 (l-lam)
  · exact (G i).zero_at_origin (hzero i) (l-lam) X
  · exact freeCone_formal_equation σ hsolve G J l lam η hη X (hsub hX)

end MolecularGround
