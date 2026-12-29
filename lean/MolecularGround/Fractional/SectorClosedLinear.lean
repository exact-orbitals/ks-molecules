module

public import MolecularGround.Fractional.SectorProbeClosure
public import MolecularGround.Fractional.SectorSliceClosedRecovery
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Linear and bounded-approximation properties of a sector form given by probes. -/

open Filter MeasureTheory Set Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional


/-- The physical image of a closed subspace is closed along sequences with
bounded Hilbert-space coordinates. Minimize their squared norms in shrinking
physical balls, and use the parallelogram law on midpoints. -/
private theorem mem_closedSubmodule_of_bounded_fst {H K : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (S : Submodule ℝ (H × K)) (hS : IsClosed (S : Set (H × K)))
    {u : ℕ → H × K} {x : H} (hu : ∀ k, u k ∈ S)
    (hx : Tendsto (fun k => (u k).1) atTop (𝓝 x)) {C : ℝ}
    (hC : ∀ k, ‖(u k).2‖ ^ 2 ≤ C) : ∃ z, (x, z) ∈ S := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by positivity
  have hrmono : Antitone r := fun k l hkl =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkl)
  have hrlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B (k : ℕ) : Set ℝ :=
    {e | ∃ p ∈ S, ‖p.1 - x‖ < r k ∧ ‖p.2‖ ^ 2 = e}
  have hBbdd (k : ℕ) : BddBelow (B k) := ⟨0, by rintro e ⟨p, -, -, rfl⟩; positivity⟩
  have hu0 : Tendsto (fun k => ‖(u k).1 - x‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hx.sub_const x).norm
  have htrial (k : ℕ) : ∃ e ∈ B k, e ≤ C := by
    obtain ⟨l, hl⟩ := (hu0.eventually (Iio_mem_nhds (hr k))).exists
    exact ⟨_, ⟨u l, hu l, hl, rfl⟩, hC l⟩
  have hBne (k : ℕ) : (B k).Nonempty := by
    obtain ⟨e, he, _⟩ := htrial k
    exact ⟨e, he⟩
  let m (k : ℕ) := sInf (B k)
  have hmmono : Monotone m := fun k l hkl =>
    csInf_le_csInf (hBbdd k) (hBne l) fun _ ⟨p, hp, hd, he⟩ =>
      ⟨p, hp, hd.trans_le (hrmono hkl), he⟩
  have hmC (k : ℕ) : m k ≤ C := by
    obtain ⟨e, he, hC⟩ := htrial k
    exact (csInf_le (hBbdd k) he).trans hC
  let M : ℝ := ⨆ k, m k
  have hmbdd : BddAbove (range m) := ⟨C, by rintro _ ⟨k, rfl⟩; exact hmC k⟩
  have hmlim : Tendsto m atTop (𝓝 M) := tendsto_atTop_ciSup hmmono hmbdd
  have hmM (k : ℕ) : m k ≤ M := le_ciSup hmbdd k
  have hp (k : ℕ) : ∃ p ∈ S, ‖p.1 - x‖ < r k ∧ ‖p.2‖ ^ 2 < m k + r k := by
    obtain ⟨_, ⟨p, hp, hdist, rfl⟩, hle⟩ :=
      exists_lt_of_csInf_lt (hBne k) (show sInf (B k) < m k + r k from lt_add_of_pos_right _ (hr k))
    exact ⟨p, hp, hdist, hle⟩
  choose p hp hdist hE using hp
  have hp₁ : Tendsto (fun k => (p k).1) atTop (𝓝 x) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => (hdist k).le) hrlim
  have hp₂ : CauchySeq (fun k => (p k).2) := by
    apply Metric.cauchySeq_iff.2
    intro δ hδ
    have hδs : 0 < δ ^ 2 / 16 := by positivity
    obtain ⟨k, hmk, hrk⟩ := ((hmlim.eventually (Ioi_mem_nhds (show
      M - δ ^ 2 / 16 < M by linarith))).and (hrlim.eventually (Iio_mem_nhds hδs))).exists
    refine ⟨k, fun i hi j hj => ?_⟩
    let mid := (1 / 2 : ℝ) • (p i + p j)
    have hmid : mid ∈ S := S.smul_mem _ (S.add_mem (hp i) (hp j))
    have hphysical : ‖mid.1 - x‖ < r k := by
      have hidentity : mid.1 - x = (1 / 2 : ℝ) • ((p i).1 - x + ((p j).1 - x)) := by
        change (1 / 2 : ℝ) • ((p i).1 + (p j).1) - x = _
        module
      rw [hidentity, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      have htri := norm_add_le ((p i).1 - x) ((p j).1 - x)
      linarith [(hdist i).trans_le (hrmono hi), (hdist j).trans_le (hrmono hj)]
    have hmMid : m k ≤ ‖mid.2‖ ^ 2 :=
      csInf_le (hBbdd k) ⟨mid, hmid, hphysical, rfl⟩
    have hmEnergy : 4 * ‖mid.2‖ ^ 2 = ‖(p i).2 + (p j).2‖ ^ 2 := by
      change 4 * ‖(1 / 2 : ℝ) • ((p i).2 + (p j).2)‖ ^ 2 = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      ring
    have hpar := parallelogram_law_with_norm ℝ (p i).2 (p j).2
    rw [← hmEnergy] at hpar
    rw [dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 hδ.le
    linarith [hE i, hE j, hmM i, hmM j, hrmono hi, hrmono hj]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hp₂
  exact ⟨z, hS.mem_of_tendsto (hp₁.prodMk_nhds hz) (Eventually.of_forall hp)⟩

section Sector

variable {n : ℕ} {v : R3 → ℝ} {s : ℝ}
  {ι : Type*} {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℂ (Y i)]
  (A : ∀ i, ProbeSectorL2 n →L[ℂ] Y i)
  (hcore : ∀ f : Spins n → Config n → ℂ, ∀ hf : IsSectorTest f,
      HasSum (fun i => ‖A i (sectorProbeEmbedding f fun σ => (hf.1 σ).memLp)‖ ^ 2)
        (noninteractingSectorCore v s f))

private theorem sector_test_zero : IsSectorTest (0 : Spins n → Config n → ℂ) := by
  refine ⟨fun σ => ⟨contDiff_const, HasCompactSupport.zero⟩, fun π σ => ?_⟩
  exact ae_of_all _ (fun _ => by simp)

private theorem sector_test_add {f g : Spins n → Config n → ℂ}
    (hf : IsSectorTest f) (hg : IsSectorTest g) : IsSectorTest (f + g) := by
  refine ⟨fun σ => ⟨(hf.1 σ).smooth.add (hg.1 σ).smooth,
    (hf.1 σ).compact.add (hg.1 σ).compact⟩, fun π σ => ?_⟩
  filter_upwards [hf.2 π σ, hg.2 π σ] with x hx hy
  simp only [Pi.add_apply, hx, hy, mul_add]

private theorem sector_test_smul (c : ℂ) {f : Spins n → Config n → ℂ}
    (hf : IsSectorTest f) : IsSectorTest (c • f) := by
  refine ⟨fun σ => ⟨(hf.1 σ).smooth.const_smul c, ?_⟩, fun π σ => ?_⟩
  · change HasCompactSupport ((fun _ : Config n => c) • f σ)
    exact (hf.1 σ).compact.smul_left
  · filter_upwards [hf.2 π σ] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx]
    ring

private theorem embed_zero : sectorProbeEmbedding (0 : Spins n → Config n → ℂ) (fun _ => MemLp.zero) = 0 := by
  funext σ
  exact MemLp.toLp_zero _

private theorem embed_add {f g : Spins n → Config n → ℂ}
    (hf : ∀ σ, MemLp (f σ) 2 volume) (hg : ∀ σ, MemLp (g σ) 2 volume) :
    sectorProbeEmbedding (f + g) (fun σ => (hf σ).add (hg σ)) =
      sectorProbeEmbedding f hf + sectorProbeEmbedding g hg := by
  funext σ
  exact MemLp.toLp_add (hf σ) (hg σ)

private theorem embed_smul (c : ℂ) {f : Spins n → Config n → ℂ}
    (hf : ∀ σ, MemLp (f σ) 2 volume) :
    sectorProbeEmbedding (c • f) (fun σ => (hf σ).const_smul c) = c • sectorProbeEmbedding f hf := by
  funext σ
  exact MemLp.toLp_const_smul c (hf σ)

private theorem embed_sub {f g : Spins n → Config n → ℂ}
    (hf : ∀ σ, MemLp (f σ) 2 volume) (hg : ∀ σ, MemLp (g σ) 2 volume) :
    sectorProbeEmbedding (f - g) (fun σ => (hf σ).sub (hg σ)) =
      sectorProbeEmbedding f hf - sectorProbeEmbedding g hg := by
  funext σ
  exact MemLp.toLp_sub (hf σ) (hg σ)

private theorem tendsto_embed_iff {f : ℕ → Spins n → Config n → ℂ}
    (hf : ∀ k σ, MemLp (f k σ) 2 volume) {ψ : Spins n → Config n → ℂ}
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) :
    Tendsto (fun k => sectorProbeEmbedding (f k) (hf k)) atTop (𝓝 (sectorProbeEmbedding ψ hψ)) ↔
      ∀ σ, Tendsto (fun k => eLpNorm (f k σ - ψ σ) 2 volume) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  exact forall_congr' fun σ => Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _

omit [∀ i, InnerProductSpace ℂ (Y i)] in
private theorem lp_norm_sq_hasSum (z : lp Y 2) :
    HasSum (fun i => ‖z i‖ ^ 2) (‖z‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z

private def coreCoefficients (f : Spins n → Config n → ℂ) (hf : IsSectorTest f) : lp Y 2 :=
  ⟨fun i => A i (sectorProbeEmbedding f fun σ => (hf.1 σ).memLp),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
      (by simpa using (hcore f hf).summable)⟩

private theorem coreCoefficients_energy (f : Spins n → Config n → ℂ) (hf : IsSectorTest f) :
    ‖coreCoefficients A hcore f hf‖ ^ 2 = noninteractingSectorCore v s f :=
  (lp_norm_sq_hasSum (coreCoefficients A hcore f hf)).unique (hcore f hf)

private theorem coreCoefficients_sub {f g : Spins n → Config n → ℂ}
    (hf : IsSectorTest f) (hg : IsSectorTest g) (hfg : IsSectorTest (f - g)) :
    coreCoefficients A hcore (f - g) hfg = coreCoefficients A hcore f hf - coreCoefficients A hcore g hg := by
  ext i
  change A i (sectorProbeEmbedding (f - g) fun σ => (hfg.1 σ).memLp) =
    A i (sectorProbeEmbedding f fun σ => (hf.1 σ).memLp) -
      A i (sectorProbeEmbedding g fun σ => (hg.1 σ).memLp)
  rw [embed_sub (fun σ => (hf.1 σ).memLp) (fun σ => (hg.1 σ).memLp), map_sub]

private theorem sector_test_sub {f g : Spins n → Config n → ℂ}
    (hf : IsSectorTest f) (hg : IsSectorTest g) : IsSectorTest (f - g) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using sector_test_add hf (sector_test_smul (-1) hg)

private def sectorCoreGraph : Submodule ℂ (ProbeSectorL2 n × lp Y 2) where
  carrier := {p | ∃ (f : Spins n → Config n → ℂ) (hf : IsSectorTest f),
    sectorProbeEmbedding f (fun σ => (hf.1 σ).memLp) = p.1 ∧ coreCoefficients A hcore f hf = p.2}
  zero_mem' := by
    refine ⟨0, sector_test_zero, embed_zero, ?_⟩
    ext i
    change A i (sectorProbeEmbedding 0 (fun _ => MemLp.zero)) = 0
    rw [embed_zero, map_zero]
  add_mem' := by
    rintro x y ⟨f, hf, hx, hxa⟩ ⟨g, hg, hy, hya⟩
    refine ⟨f + g, sector_test_add hf hg, ?_, ?_⟩
    · rw [embed_add (fun σ => (hf.1 σ).memLp) (fun σ => (hg.1 σ).memLp), hx, hy]
      rfl
    · ext i
      change A i (sectorProbeEmbedding (f + g) (fun σ => ((hf.1 σ).memLp).add (hg.1 σ).memLp)) =
        (x.2 + y.2) i
      rw [embed_add, map_add]
      change coreCoefficients A hcore f hf i + coreCoefficients A hcore g hg i = _
      rw [hxa, hya]
      rfl
  smul_mem' := by
    rintro c x ⟨f, hf, hx, hxa⟩
    refine ⟨c • f, sector_test_smul c hf, ?_, ?_⟩
    · rw [embed_smul c (fun σ => (hf.1 σ).memLp), hx]
      rfl
    · ext i
      change A i (sectorProbeEmbedding (c • f) (fun σ => ((hf.1 σ).memLp).const_smul c)) =
        (c • x.2) i
      rw [embed_smul, map_smul]
      change c • coreCoefficients A hcore f hf i = _
      rw [hxa]
      rfl

private theorem core_difference_energy {f g : Spins n → Config n → ℂ}
    (hf : IsSectorTest f) (hg : IsSectorTest g) :
    noninteractingSectorCore v s (f - g) =
      ‖coreCoefficients A hcore f hf - coreCoefficients A hcore g hg‖ ^ 2 := by
  rw [← coreCoefficients_sub A hcore hf hg (sector_test_sub hf hg), coreCoefficients_energy]

private theorem mem_graphClosure_of_closedValue [∀ i, CompleteSpace (Y i)]
    {ψ : Spins n → Config n → ℂ} (hψ : ∀ σ, MemLp (ψ σ) 2 volume) {e : ℝ}
    (he : HasClosedNoninteractingSectorValue v s ψ e) :
    ∃ z : lp Y 2, (sectorProbeEmbedding ψ hψ, z) ∈ (sectorCoreGraph A hcore).topologicalClosure ∧
      ‖z‖ ^ 2 = e := by
  obtain ⟨u, hu, hC, hphys, hE⟩ := he
  let z (k : ℕ) := coreCoefficients A hcore (u k) (hu k)
  have hzC : CauchySeq z := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.2
    have hsq : Tendsto (fun p : ℕ × ℕ => ‖z p.1 - z p.2‖ ^ 2) atTop (𝓝 0) :=
      hC.congr fun p => core_difference_energy A hcore (hu p.1) (hu p.2)
    have hroot := hsq.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm] using hroot
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete hzC
  refine ⟨Z, ?_, tendsto_nhds_unique (hZ.norm.pow 2)
    (hE.congr fun k => (coreCoefficients_energy A hcore (u k) (hu k)).symm)⟩
  apply mem_closure_iff_seq_limit.2
  refine ⟨fun k => (sectorProbeEmbedding (u k) (fun σ => ((hu k).1 σ).memLp), z k),
    fun k => ⟨u k, hu k, rfl, rfl⟩, ?_⟩
  exact ((tendsto_embed_iff (fun k σ => ((hu k).1 σ).memLp) hψ).2 hphys).prodMk_nhds hZ

private theorem closedValue_of_mem_graphClosure
    {ψ : Spins n → Config n → ℂ} (hψ : ∀ σ, MemLp (ψ σ) 2 volume) {z : lp Y 2}
    (hz : (sectorProbeEmbedding ψ hψ, z) ∈ (sectorCoreGraph A hcore).topologicalClosure) :
    HasClosedNoninteractingSectorValue v s ψ (‖z‖ ^ 2) := by
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.1 hz
  have hm (k : ℕ) : ∃ (f : Spins n → Config n → ℂ) (hf : IsSectorTest f),
      sectorProbeEmbedding f (fun σ => (hf.1 σ).memLp) = (p k).1 ∧
        coreCoefficients A hcore f hf = (p k).2 := hp k
  choose f hf hfp hzp using hm
  have hF : Tendsto (fun k => sectorProbeEmbedding (f k) (fun σ => ((hf k).1 σ).memLp))
      atTop (𝓝 (sectorProbeEmbedding ψ hψ)) := by
    simpa only [hfp, Function.comp_def] using continuous_fst.continuousAt.tendsto.comp hlim
  have hZ : Tendsto (fun k => coreCoefficients A hcore (f k) (hf k)) atTop (𝓝 z) := by
    simpa only [hzp, Function.comp_def] using continuous_snd.continuousAt.tendsto.comp hlim
  have hD := (cauchySeq_iff_tendsto_dist_atTop_0.1 hZ.cauchySeq).pow 2
  refine ⟨f, hf, ?_, (tendsto_embed_iff (fun k σ => ((hf k).1 σ).memLp) hψ).1 hF, ?_⟩
  · have hnorm : Tendsto (fun p : ℕ × ℕ =>
        ‖coreCoefficients A hcore (f p.1) (hf p.1) - coreCoefficients A hcore (f p.2) (hf p.2)‖ ^ 2)
        atTop (𝓝 0) := by simpa only [dist_eq_norm, zero_pow two_ne_zero] using hD
    exact hnorm.congr fun p => (core_difference_energy A hcore (hf p.1) (hf p.2)).symm
  · simpa only [coreCoefficients_energy A hcore] using hZ.norm.pow 2


include hcore in
/-- Finite complex linear combinations of physically square-integrable
closed sector waves have a finite closed sector value. -/
theorem exists_closedSectorValue_of_mem_span [∀ i, CompleteSpace (Y i)]
    {ψ : Spins n → Config n → ℂ} (hψ : ∀ σ, MemLp (ψ σ) 2 volume)
    (hspan : ψ ∈ Submodule.span ℂ {f : Spins n → Config n → ℂ |
      (∀ σ, MemLp (f σ) 2 volume) ∧ ∃ E, HasClosedNoninteractingSectorValue v s f E}) :
    ∃ E, HasClosedNoninteractingSectorValue v s ψ E := by
  let S := (sectorCoreGraph A hcore).topologicalClosure
  have h : ∃ (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (z : lp Y 2),
      (sectorProbeEmbedding ψ hψ, z) ∈ S := by
    refine Submodule.span_induction (p := fun f _ => ∃ (h : ∀ σ, MemLp (f σ) 2 volume) (z : lp Y 2),
      (sectorProbeEmbedding f h, z) ∈ S) ?_ ?_ ?_ ?_ hspan
    · rintro f ⟨hf, E, hE⟩
      obtain ⟨z, hz, _⟩ := mem_graphClosure_of_closedValue A hcore hf hE
      exact ⟨hf, z, hz⟩
    · refine ⟨fun _ => MemLp.zero, 0, ?_⟩
      rw [embed_zero]
      exact S.zero_mem
    · rintro f g _ _ ⟨hf, z, hz⟩ ⟨hg, w, hw⟩
      refine ⟨fun σ => (hf σ).add (hg σ), z + w, ?_⟩
      rw [embed_add hf hg]
      exact S.add_mem hz hw
    · rintro c f _ ⟨hf, z, hz⟩
      refine ⟨fun σ => (hf σ).const_smul c, c • z, ?_⟩
      rw [embed_smul c hf]
      exact S.smul_mem c hz
  obtain ⟨_, z, hz⟩ := h
  exact ⟨_, closedValue_of_mem_graphClosure A hcore hψ hz⟩

include hcore in
/-- Uniformly bounded closed sector energies and strong convergence of the
physical waves suffice for a finite closed value at the limiting wave. -/
theorem exists_closedSectorValue_of_bdd_approx
    [∀ i, CompleteSpace (Y i)]
    {ψ : Spins n → Config n → ℂ} (hψ : ∀ σ, MemLp (ψ σ) 2 volume)
    (u : ℕ → Spins n → Config n → ℂ) (hu : ∀ k σ, MemLp (u k σ) 2 volume)
    (ht : ∀ σ, Tendsto (fun k => eLpNorm (u k σ - ψ σ) 2 volume) atTop (𝓝 0))
    (hC : ∃ C : ℝ, ∀ k, ∃ E ≤ C, HasClosedNoninteractingSectorValue v s (u k) E) :
    ∃ E, HasClosedNoninteractingSectorValue v s ψ E := by
  let : InnerProductSpace ℝ (lp Y 2) := InnerProductSpace.rclikeToReal ℂ (lp Y 2)
  let S := (sectorCoreGraph A hcore).topologicalClosure
  obtain ⟨C, hC⟩ := hC
  have hZ (k : ℕ) :
      ∃ z : lp Y 2, (sectorProbeEmbedding (u k) (hu k), z) ∈ S ∧ ‖z‖ ^ 2 ≤ C := by
    obtain ⟨E, hE, hclosed⟩ := hC k
    obtain ⟨z, hz, heq⟩ := mem_graphClosure_of_closedValue A hcore (hu k) hclosed
    exact ⟨z, hz, heq.trans_le hE⟩
  choose z hz hzb using hZ
  let S' : Submodule ℝ (ProbeSectorL2 n × lp Y 2) := S.restrictScalars ℝ
  have hS' : IsClosed (S' : Set (ProbeSectorL2 n × lp Y 2)) :=
    (sectorCoreGraph A hcore).isClosed_topologicalClosure
  have hz' (k : ℕ) : (sectorProbeEmbedding (u k) (hu k), z k) ∈ S' := hz k
  obtain ⟨w, hw⟩ := mem_closedSubmodule_of_bounded_fst S' hS' (u := fun k =>
    (sectorProbeEmbedding (u k) (hu k), z k)) hz' ((tendsto_embed_iff hu hψ).2 ht) hzb
  exact ⟨_, closedValue_of_mem_graphClosure A hcore hψ hw⟩

end Sector


/-- A core probe expansion together with its exact extended slice trace
identity gives all three closure laws used by the sector recovery. -/
theorem SectorRecovery.ClosureLaws.of_probes {v : R3 → ℝ} {s : ℝ}
    {ι : ℕ → Type*} {Y : ∀ n, ι n → Type*}
    [∀ n i, NormedAddCommGroup (Y n i)] [∀ n i, InnerProductSpace ℂ (Y n i)]
    [∀ n i, CompleteSpace (Y n i)]
    (A : ∀ n i, ProbeSectorL2 (n + 1) →L[ℂ] Y n i)
    (hcore : ∀ n (f : Spins (n + 1) → Config (n + 1) → ℂ) (hf : IsSectorTest f),
      HasSum (fun i => ‖A n i (sectorProbeEmbedding f fun σ => (hf.1 σ).memLp)‖ ^ 2)
        (noninteractingSectorCore v s f))
    (hslice : ∀ n (f : Spins (n + 1) → Config (n + 1) → ℂ) (hf : ∀ σ, MemLp (f σ) 2 volume),
      (∑' i, ENNReal.ofReal (‖A n i (sectorProbeEmbedding f hf)‖ ^ 2)) = sectorSliceTrace v s f) :
    SectorRecovery.ClosureLaws v s where
  span := fun {n ψ} => exists_closedSectorValue_of_mem_span (A n) (hcore n)
  bounded := fun {n ψ} => exists_closedSectorValue_of_bdd_approx (A n) (hcore n)
  trace := fun {n ψ E} hψ he => by
    have hsum : HasSum (fun i => ‖A n i (sectorProbeEmbedding ψ hψ)‖ ^ 2) E :=
      he.hasSum_probes (fun i => (A n i).restrictScalars ℝ) hψ (hcore n)
    rw [← hslice n ψ hψ, ← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hsum.summable,
      hsum.tsum_eq]

end MolecularGround.Fractional
