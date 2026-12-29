module

public import MolecularGround.Fractional.TrimerFieldTensor
public import MolecularGround.Fractional.TrimerProjectedLocalRegularity
public import MolecularGround.Fractional.TrimerTaggedConfigurationEmbedding
public import MolecularGround.Fractional.TrimerTaggedGroundSource

/-! The actual signed projected ground-state carrier is smooth off the nuclei.
Common-field regularity is applied to the tagged overlap by polarization. -/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem exists_complexTaggedFiber_continuous {n : ℕ} (j : Fin (n + 1))
    {f l : Config (n + 1) → ℂ} {g : Fin (n + 1) × Fin 3 → Config (n + 1) → ℂ}
    (hf : HasH2Laplacian f g l) :
    ∃ F : R3 → Lp ℂ 2 (volume : Measure (Config n)), Continuous F ∧
      ∀ᵐ x ∂volume, (F x : Config n → ℂ) =ᵐ[volume] fun z => f (putAt j x z) := by
  let I : ℂ →L[ℝ] EuclideanSpace ℂ Unit :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single () 1)).restrictScalars ℝ
  let P : EuclideanSpace ℂ Unit →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) ()).restrictScalars ℝ
  have hPI (c : ℂ) : P (I c) = c := by
    change (c • EuclideanSpace.single () (1 : ℂ)) () = c
    simp
  obtain ⟨C,-,hRep⟩ := exists_configurationTaggedFiber_continuous
  obtain ⟨U,hU,hU',-⟩ := hRep j (hf.clm I)
  let F := fun x => P.compLpL 2 volume (U x)
  refine ⟨F,(P.compLpL 2 volume).continuous.comp hU,?_⟩
  have hmem := measurePreserving_oneAt.quasiMeasurePreserving.ae
    ((oneLeaves j).memLp_join (hf.clm I).hasH1Gradient.memLp)
  filter_upwards [hU', hmem] with x hx hm
  change MemLp (fun z => I (f (putAt j x z))) 2 volume at hm
  have he : U x = hm.toLp _ := by
    rw [hx]
    simp only [configurationTaggedFiber, dite_eq_left hm]
  filter_upwards [P.coeFn_compLp (U x), hm.coeFn_toLp] with z hz hz'
  change P.compLp (U x) z = _
  rw [hz, he, hz', hPI]

private theorem ae_sq_taggedNorm {n : ℕ} (j : Fin (n + 1))
    {F : R3 → Lp ℂ 2 (volume : Measure (Config n))} {f : Config (n + 1) → ℂ}
    (hF : ∀ᵐ x ∂volume, (F x : Config n → ℂ) =ᵐ[volume] fun z => f (putAt j x z)) :
    (fun x => ‖F x‖ ^ 2) =ᵐ[volume] fun x => ∫ z, ‖f (putAt j x z)‖ ^ 2 := by
  filter_upwards [hF] with x hx
  have hm := Lp.memLp (F x)
  have hnorm := toReal_eLpNorm_sq hm
  rw [← Lp.norm_def] at hnorm
  refine hnorm.trans ?_
  exact integral_congr_ae (hx.mono fun z hz => congrArg (fun c : ℂ => ‖c‖ ^ 2) hz)

private theorem contDiffAt_tagged_pair {n : ℕ} (j : Fin (n + 1))
    {f : Config (n + 1) → ℂ} {a : Config n → ℂ}
    {F : R3 → Lp ℂ 2 (volume : Measure (Config n))}
    (hF : Continuous F)
    (hFe : ∀ᵐ x ∂volume, (F x : Config n → ℂ) =ᵐ[volume] fun z => f (putAt j x z))
    (ha : MemLp a 2 volume) {x₀ : R3} {ξ φ : R3 → ℝ}
    (hξ : IsTest ξ) (hφ : IsTest φ) (hφξ : ∀ y ∈ tsupport φ, ξ y = 1)
    (hφ₁ : φ =ᶠ[𝓝 x₀] fun _ => 1) (hf : ∀ m, IsFieldRegular ξ 1 m f)
    (hi : ∀ m, IsFieldRegular ξ 1 m a) :
    ContDiffAt ℝ ∞ (fun y => ⟪ha.toLp a, F y⟫_ℝ) x₀ := by
  let A := ha.toLp a
  let e := oneLeaves j
  let w : Config 1 → ℝ := fun X => φ (oneConfig.symm X)
  let g : Config (n + 1) → ℂ := fun x => w (e.leaving x) • a (e.staying x)
  have hw : IsTest w := ⟨hφ.smooth.comp oneConfig.symm.contDiff,
    hφ.compact.comp_homeomorph oneConfig.symm.toHomeomorph⟩
  have hgr (m : ℕ) : IsFieldRegular ξ 1 m g := e.isFieldRegular_tensor hξ hw (hi m)
  have hcont : Continuous (fun x => φ x • A) := hφ.smooth.continuous.smul continuous_const
  have htag (y : R3) (z : Config n) : g (putAt j y z) = φ y • a z := by
    have hOne : oneConfig y = oneAt y := by
      ext q
      have h := congrArg (fun b : R3 => b q.2) (pos_oneConfig y q.1)
      change oneConfig y q = y q.2 at h
      exact h
    change w (e.leaving (e.join (oneAt y) z)) • a (e.staying (e.join (oneAt y) z)) = _
    simp only [e.leaving_join, e.staying_join, w, ← hOne, LinearIsometryEquiv.symm_apply_apply]
  have hca (y : R3) : ((φ y • A : Lp ℂ 2 (volume : Measure (Config n))) : Config n → ℂ)
      =ᵐ[volume] fun z => g (putAt j y z) := by
    filter_upwards [Lp.coeFn_smul (φ y) A, ha.coeFn_toLp] with z hz hz'
    rw [hz, Pi.smul_apply, htag]
    exact congrArg (φ y • ·) hz'
  have hplus : ∀ᵐ y ∂volume,
      ((F y + φ y • A : Lp ℂ 2 (volume : Measure (Config n))) : Config n → ℂ) =ᵐ[volume]
        fun z => (f + g) (putAt j y z) := by
    filter_upwards [hFe] with y hy
    filter_upwards [Lp.coeFn_add (F y) (φ y • A), hy, hca y] with z hz hzf hzg
    simp only [hz, Pi.add_apply, hzf, hzg]
  have hminus : ∀ᵐ y ∂volume,
      ((F y - φ y • A : Lp ℂ 2 (volume : Measure (Config n))) : Config n → ℂ) =ᵐ[volume]
        fun z => (f - g) (putAt j y z) := by
    filter_upwards [hFe] with y hy
    filter_upwards [Lp.coeFn_sub (F y) (φ y • A), hy, hca y] with z hz hzf hzg
    simp only [hz, Pi.sub_apply, hzf, hzg]
  have hpol : (fun y => ⟪A, F y⟫_ℝ) =ᶠ[𝓝 x₀]
      fun y => (‖F y + φ y • A‖ ^ 2 - ‖F y - φ y • A‖ ^ 2) / 4 := by
    filter_upwards [hφ₁] with y hy
    rw [hy,one_smul,norm_add_sq_real,norm_sub_sq_real,real_inner_comm]
    ring
  exact contDiffAt_tagOverlap_of_fields j ((hF.add hcont).norm.pow 2)
    ((hF.sub hcont).norm.pow 2) hpol (ae_sq_taggedNorm j hplus)
    (ae_sq_taggedNorm j hminus) hξ hf hgr hφ hφξ hφ₁

private theorem groundH2 {mol : Molecule} {n : ℕ} {s : State mol n}
    (hs : s.IsGround) (σ : Spins n) :
    HasH2Laplacian (s.ψ σ) (s.grad σ)
      (fun x => (2 * (mol.coulombEnergy x - s.energy)) • s.ψ σ x) :=
  (s.hasH1Gradient σ).hasH2Laplacian_of_equation fun _ hη =>
    s.equation hs.2.le hs.excess_eq_zero σ hη

private theorem actual_tagged_spin_smooth {mol : Molecule} {neutral : State mol 3}
    {ion : State mol 2} (hn : neutral.IsGround) (hi : ion.IsGround)
    (j : Fin 3) (σ : Spins 2) :
    ∃ b : R3 → ℝ, Continuous b ∧ ContDiffOn ℝ ∞ b (range mol.position)ᶜ ∧
      b =ᵐ[volume] fun x => ((oneLeaves j).realComponent (fun z => (ion.ψ σ z).re)
        (neutral.ψ ((oneLeaves j).joinSpin (fun _ => 0,σ))) (oneConfig x)).re := by
  let e := oneLeaves j
  let f := neutral.ψ (e.joinSpin (fun _ => 0,σ))
  let a : Config 2 → ℂ := fun y => ((ion.ψ σ y).re : ℂ)
  let L := Complex.ofRealCLM.comp Complex.reCLM
  have hf2 := groundH2 hn (e.joinSpin (fun _ => 0,σ))
  have ha2 : HasH2Laplacian a (fun p y => L (ion.grad σ p y))
      (fun y => (2 * (mol.coulombEnergy y - ion.energy)) • a y) := by
    simpa only [a,L,ContinuousLinearMap.comp_apply,map_smul,Complex.ofRealCLM_apply,
      Complex.reCLM_apply] using (groundH2 hi σ).clm L
  have ha := ha2.hasH1Gradient.memLp
  obtain ⟨F,hF,hFe⟩ := exists_complexTaggedFiber_continuous j hf2
  let b := fun y => ⟪ha.toLp a, F y⟫_ℝ
  refine ⟨b,continuous_const.inner hF,fun x hx => ?_,?_⟩
  · obtain ⟨r, hr, hr'⟩ :=
      Metric.isOpen_iff.1 (Set.finite_range mol.position).isClosed.isOpen_compl x hx
    obtain ⟨ξ,hξ,-,hξ1,hξ0⟩ := exists_position_cutoff x (half_pos hr)
    obtain ⟨φ,hφ,-,hφ1,hφ0⟩ := exists_position_cutoff x (r := r / 8) (by positivity)
    have hξn (i : Fin mol.numNuclei) : ξ (mol.position i) = 0 := by
      by_contra h
      exact hr' (mem_ball_iff_norm.2 ((hξ0 _ h).trans_eq (by ring))) ⟨i,rfl⟩
    have hφξ (y : R3) (hy : y ∈ tsupport φ) : ξ y = 1 := by
      have hsub : tsupport φ ⊆ closedBall x (r / 4) :=
        closure_minimal (fun y hy => mem_closedBall_iff_norm.2
          ((hφ0 y hy).le.trans_eq (by ring))) isClosed_closedBall
      exact hξ1 y ((mem_closedBall_iff_norm.1 (hsub hy)).trans_lt (by linarith))
    have hφ₁ : φ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [ball_mem_nhds x (by positivity : 0 < r / 8)] with y hy
      exact hφ1 y (mem_ball_iff_norm.1 hy)
    exact (contDiffAt_tagged_pair j hF hFe ha hξ hφ hφξ hφ₁
      (fun m => (hf2.isFieldRegular hξ hξn m).of_succ_left)
      (fun m => (ha2.isFieldRegular hξ hξn m).of_succ_left)).contDiffWithinAt
  · filter_upwards [hFe] with x hx
    have hOne : oneConfig x = oneAt x := by
      ext q
      have h := congrArg (fun b : R3 => b q.2) (pos_oneConfig x q.1)
      change oneConfig x q = x q.2 at h
      exact h
    change (⟪ha.toLp a,F x⟫_ℝ) = _
    have hMem : MemLp (fun z => f (putAt j x z)) 2 volume := (Lp.memLp (F x)).ae_eq hx
    have hInt := L2Limit.integrable_smul ((ion.hasH1Gradient σ).memLp.re) hMem
    rw [L2.inner_def (𝕜 := ℝ)]
    change (∫ z, ⟪(ha.toLp a : Config 2 → ℂ) z,(F x : Config 2 → ℂ) z⟫_ℝ) =
      (∫ z, (ion.ψ σ z).re • f (e.join (oneConfig x) z)).re
    rw [hOne]
    change _ = (∫ z, (ion.ψ σ z).re • f (putAt j x z)).re
    rw [← RCLike.re_eq_complex_re, ← integral_re hInt]
    refine integral_congr_ae ?_
    filter_upwards [hx,ha.coeFn_toLp] with z hzf hza
    rw [hza,hzf,real_inner_eq_re_inner ℂ,RCLike.inner_apply']
    simp [a,f,e,Complex.real_smul]

/-- The same-ion real projection of the physical up-tag has a globally
continuous representative, smooth away from the nuclei. -/
theorem projectedUpGround_exists_smoothReal {mol : Molecule} {neutral : State mol 3}
    {ion : State mol 2} (hn : neutral.IsGround) (hi : ion.IsGround) (j : Fin 3) :
    ∃ b : R3 → ℝ, Continuous b ∧ ContDiffOn ℝ ∞ b (range mol.position)ᶜ ∧
      b =ᵐ[volume] fun x => (projectedUpGround (oneLeaves j)
        neutral ion (oneConfig x)).re := by
  choose b hb hbs hbe using fun σ => actual_tagged_spin_smooth hn hi j σ
  have hs : ContDiffOn ℝ ∞ (fun x => ∑ σ, b σ x) (range mol.position)ᶜ :=
    ContDiffOn.sum fun σ _ => hbs σ
  refine ⟨fun x => Real.sqrt 3 * ∑ σ, b σ x,
    (continuous_finsetSum _ fun σ _ => hb σ).const_mul _,
    contDiffOn_const.mul hs,?_⟩
  filter_upwards [ae_all_iff.2 hbe] with x hx
  simp [projectedUpGround,Complex.real_smul,Complex.mul_re,hx]

/-- The actual continuous signed projection used by exterior comparison
is already smooth away from the nuclei. -/
theorem physicalProjected_contDiffOn {mol : Molecule} {neutral : State mol 3}
    {ion : State mol 2} (hn : neutral.IsGround) (hi : ion.IsGround) (j : Fin 3)
    {b : R3 → ℝ} (hb : Continuous b)
    (hbEq : b =ᵐ[volume] fun x => (projectedUpGround (oneLeaves j) neutral ion (oneConfig x)).re) :
    ContDiffOn ℝ ∞ b (range mol.position)ᶜ := by
  obtain ⟨b',hb',hbs,hbe⟩ := projectedUpGround_exists_smoothReal hn hi j
  rwa [Measure.eq_of_ae_eq (hbEq.trans hbe.symm) hb hb']

end MolecularGround.Fractional.ReciprocalCrossing
