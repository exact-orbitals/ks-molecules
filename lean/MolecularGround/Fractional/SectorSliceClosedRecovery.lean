module

public import MolecularGround.Fractional.SectorShiftedComparison
public import MolecularGround.Fractional.SectorReducedKineticConverse

/-!
# Spatial products for recovery of a closed sector wave

Products of a countable spatial Hilbert basis form a basis of the full
configuration space. Separating a distinguished particle slot makes
the coefficients of a wave into coefficients of its contracted slices.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround.Fractional.SectorRecovery

abbrev SectorL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Config n))

variable {ι : Type} (b : HilbertBasis ι ℂ SpatialL2) {n : ℕ}

def split (j : Fin (n+1)) : (Fin (n+1) → ι) ≃ ι × (Fin n → ι) where
  toFun I := (I j, fun i => I (oneLeaves j (.inr i)))
  invFun q i := Sum.elim (fun _ => q.1) q.2 ((oneLeaves j).symm i)
  left_inv I := by
    funext i
    obtain ⟨i,rfl⟩ := (oneLeaves j).surjective i
    cases i <;> simp [oneLeaves_inl, show (oneLeaves j).symm j = .inl 0 from
      (oneLeaves j).symm_apply_eq.mpr (oneLeaves_inl j 0).symm]
  right_inv q := by
    apply Prod.ext
    · simp [show (oneLeaves j).symm j = .inl 0 from
        (oneLeaves j).symm_apply_eq.mpr (oneLeaves_inl j 0).symm]
    · funext i
      simp

def atom (I : Fin n → ι) (x : Config n) : ℂ := ∏ j, b (I j) (pos x j)

lemma atom_memLp (I : Fin n → ι) : MemLp (atom b I) 2 volume :=
  memLp_pos_prod (f := fun j => ⇑(b (I j))) fun _ => Lp.memLp _

def atomL2 (I : Fin n → ι) : SectorL2 n := (atom_memLp b I).toLp _

lemma atom_join (j : Fin (n+1)) (I : Fin (n+1) → ι) (y : R3) (z : Config n) :
    atom b I (sectorSlotJoin j (y,z)) = b (I j) y * atom b ((split j I).2) z := by
  unfold atom
  rw [← Equiv.prod_comp (oneLeaves j), Fintype.prod_sum_type]
  simp only [oneLeaves_inl, Fintype.prod_unique, pos_sectorSlotJoin, split, Equiv.coe_fn_mk]
  simp only [sectorSlotJoin, Division.pos_join_inr]

lemma atom_orthonormal : Orthonormal ℂ (fun I : Fin n → ι => atomL2 b I) := by
  classical
  rw [orthonormal_iff_ite]
  intro I K
  rw [show inner ℂ (atomL2 b I) (atomL2 b K) = _ from
    inner_eq_integral_of_ae (𝕜 := ℂ) (atom_memLp b I).coeFn_toLp (atom_memLp b K).coeFn_toLp]
  have he (x : Config n) : inner ℂ (atom b I x) (atom b K x) =
      ∏ j, inner ℂ (b (I j) (pos x j)) (b (K j) (pos x j)) := by
    simp only [atom, RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]
  simp_rw [he]
  rw [integral_pos_prod (fun j y => inner ℂ (b (I j) y) (b (K j) y))]
  simp_rw [← L2.inner_def, orthonormal_iff_ite.mp b.orthonormal]
  by_cases h : I = K
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma atom_pair {f : Config (n+1) → ℂ} (hf : MemLp f 2 volume)
    (j : Fin (n+1)) (I : Fin (n+1) → ι) :
    (∫ x, inner ℂ (atom b I x) (f x)) =
      ∫ z, inner ℂ (atom b (split j I).2 z) (sliceOverlap (b (I j)) j f z) := by
  have hm : MeasurePreserving (sectorSlotJoin j) (volume.prod volume) volume :=
    measurePreserving_sectorSlotJoin j
  have hi : Integrable (fun x => inner ℂ (atom b I x) (f x)) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (atomL2 b I) (hf.toLp _)).congr ?_
    filter_upwards [(atom_memLp b I).coeFn_toLp,hf.coeFn_toLp] with x hx hy
    unfold atomL2
    rw [hx,hy]
  rw [← hm.integral_comp (sectorSlotJoin_embedding j)]
  erw [integral_prod_symm _ (hm.integrable_comp_of_integrable hi)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply, atom_join, RCLike.inner_apply, map_mul, ← mul_assoc]
  rw [integral_mul_const]
  rfl

lemma split_fst (j : Fin (n+1)) (i : ι) (K : Fin n → ι) :
    (split j).symm (i,K) j = i := congrArg Prod.fst ((split j).apply_symm_apply (i,K))

lemma atom_trace {f : Config n → ℂ} (hf : MemLp f 2 volume) :
    (∑' I : Fin n → ι, ENNReal.ofReal (‖∫ x, inner ℂ (atom b I x) (f x)‖ ^ 2)) =
      ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  have : Countable ι := ReducedProbe.basis_countable b
  induction n with
  | zero =>
    rw [tsum_fintype, Fintype.sum_unique, volume_euclideanSpace_eq_dirac]
    simp [atom, RCLike.inner_apply]
  | succ n ih =>
    let j : Fin (n+1) := 0
    rw [← (split (ι := ι) j).symm.tsum_eq, tsum_prod', ← sliceOverlap_trace b hf j]
    refine tsum_congr fun i => ?_
    rw [← ih (memLp_sliceOverlap (Lp.memLp (b i)) hf j)]
    refine tsum_congr fun K => ?_
    rw [atom_pair b hf j, split_fst, Equiv.apply_symm_apply]

lemma atom_total :
    (Submodule.span ℂ (Set.range (fun I : Fin n → ι => atomL2 b I)))ᗮ = ⊥ := by
  refine bot_unique fun f hf => ?_
  have hh (I : Fin n → ι) : (∫ x, inner ℂ (atom b I x) (f x)) = 0 := by
    exact (inner_eq_integral_of_ae (𝕜 := ℂ) (atom_memLp b I).coeFn_toLp
      (Filter.EventuallyEq.rfl : ⇑f =ᵐ[volume] ⇑f)).symm.trans
        (hf (atomL2 b I) (Submodule.subset_span ⟨I,rfl⟩))
  have h := atom_trace b (Lp.memLp f)
  rw [← toReal_eLpNorm_sq (Lp.memLp f), ← Lp.norm_toLp _ (Lp.memLp f), Lp.toLp_coeFn] at h
  simp only [hh, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, tsum_zero] at h
  have hn := ENNReal.ofReal_eq_zero.mp h.symm
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg f])

def productBasis (n : ℕ) : HilbertBasis (Fin n → ι) ℂ (SectorL2 n) :=
  HilbertBasis.mkOfOrthogonalEqBot (atom_orthonormal b) (atom_total b)

lemma productBasis_apply (I : Fin n → ι) : productBasis b n I = atomL2 b I := by
  rw [productBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

def tagged (j : Fin (n+1)) (K : Fin n → ι) (u : SpatialL2) (x : Config (n+1)) : ℂ :=
  u (pos x j) * atom b K ((oneLeaves j).staying x)

lemma tagged_join (j : Fin (n+1)) (K : Fin n → ι) (u : SpatialL2) (y : R3) (z : Config n) :
    tagged b j K u (sectorSlotJoin j (y,z)) = u y * atom b K z := by
  rw [tagged, pos_sectorSlotJoin]
  simp [sectorSlotJoin, Division.staying_join]

lemma tagged_memLp (j : Fin (n+1)) (K : Fin n → ι) (u : SpatialL2) :
    MemLp (tagged b j K u) 2 volume := by
  have hm : MeasurePreserving (sectorSlotJoin j) (volume.prod volume) volume :=
    measurePreserving_sectorSlotJoin j
  rw [← hm.map_eq, (sectorSlotJoin_embedding j).memLp_map_measure_iff]
  have he : tagged b j K u ∘ sectorSlotJoin j =
      fun p => u p.1 * atom b K p.2 := funext fun _ => tagged_join b j K u _ _
  rw [he]
  erw [memLp_two_iff_integrable_sq_norm
    ((Lp.memLp u).aestronglyMeasurable.comp_fst.mul
      (atom_memLp b K).aestronglyMeasurable.comp_snd)]
  simp only [Pi.mul_apply, norm_mul, mul_pow]
  exact ((Lp.memLp u).integrable_norm_pow two_ne_zero).mul_prod
    ((atom_memLp b K).integrable_norm_pow two_ne_zero)

def taggedL2 (j : Fin (n+1)) (K : Fin n → ι) (u : SpatialL2) : SectorL2 (n+1) :=
  (tagged_memLp b j K u).toLp _

lemma tagged_pair {f : Config (n+1) → ℂ} (hf : MemLp f 2 volume)
    (j : Fin (n+1)) (K : Fin n → ι) (u : SpatialL2) :
    inner ℂ (taggedL2 b j K u) (hf.toLp _) =
      ∫ z, inner ℂ (atom b K z) (sliceOverlap u j f z) := by
  have hm : MeasurePreserving (sectorSlotJoin j) (volume.prod volume) volume :=
    measurePreserving_sectorSlotJoin j
  have hi : Integrable (fun x => inner ℂ (tagged b j K u x) (f x)) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (taggedL2 b j K u) (hf.toLp _)).congr ?_
    filter_upwards [(tagged_memLp b j K u).coeFn_toLp,hf.coeFn_toLp] with x hx hy
    unfold taggedL2
    rw [hx,hy]
  unfold taggedL2
  rw [inner_eq_integral_of_ae (tagged_memLp b j K u).coeFn_toLp hf.coeFn_toLp,
    ← hm.integral_comp (sectorSlotJoin_embedding j)]
  erw [integral_prod_symm _ (hm.integrable_comp_of_integrable hi)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply, tagged_join, RCLike.inner_apply, map_mul, ← mul_assoc]
  rw [integral_mul_const]
  rfl

lemma atom_tagged [DecidableEq ι] (j : Fin (n+1)) (I : Fin (n+1) → ι) (K : Fin n → ι)
    (u : SpatialL2) :
    inner ℂ (atomL2 b I) (taggedL2 b j K u) =
      inner ℂ (b (I j)) u * (if (split j I).2 = K then 1 else 0) := by
  have he : (if (split j I).2 = K then (1 : ℂ) else 0) =
      ∫ z, inner ℂ (atom b (split j I).2 z) (atom b K z) :=
    ((orthonormal_iff_ite.mp (atom_orthonormal b)) _ _).symm.trans
      (inner_eq_integral_of_ae (atom_memLp b _).coeFn_toLp (atom_memLp b K).coeFn_toLp)
  have hm : MeasurePreserving (sectorSlotJoin j) (volume.prod volume) volume :=
    measurePreserving_sectorSlotJoin j
  unfold atomL2 taggedL2
  rw [inner_eq_integral_of_ae (atom_memLp b I).coeFn_toLp (tagged_memLp b j K u).coeFn_toLp,
    ← hm.integral_comp (sectorSlotJoin_embedding j), he, L2.inner_def, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  rcases p with ⟨y,z⟩
  simp only [atom_join, tagged_join, RCLike.inner_apply, map_mul]
  ring

section Projection

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def project (e : HilbertBasis ι ℂ E) (s : Finset ι) (x : E) : E :=
  ∑ i ∈ s, inner ℂ (e i) x • e i

lemma project_symm (e : HilbertBasis ι ℂ E) (s : Finset ι) (x y : E) :
    inner ℂ x (project e s y) = inner ℂ (project e s x) y := by
  simp only [project, inner_sum, sum_inner, inner_smul_left, inner_smul_right, inner_conj_symm,
    mul_comm]

lemma project_coeff [DecidableEq ι] (e : HilbertBasis ι ℂ E) (s : Finset ι) (x : E) (i : ι) :
    inner ℂ (e i) (project e s x) = if i ∈ s then inner ℂ (e i) x else 0 := by
  simp only [project, inner_sum, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

lemma project_limit (e : HilbertBasis ι ℂ E) (x : E) :
    Tendsto (fun s => project e s x) atTop (𝓝 x) := by
  have h := e.hasSum_repr x
  simp only [e.repr_apply_apply] at h
  exact h

end Projection

def box (s : Finset ι) (n : ℕ) := Fintype.piFinset (fun _ : Fin n => s)

lemma box_split (s : Finset ι) (j : Fin (n+1)) (I : Fin (n+1) → ι) :
    I ∈ box s (n+1) ↔ I j ∈ s ∧ (split j I).2 ∈ box s n := by
  simp only [box, Fintype.mem_piFinset]
  refine ⟨fun h => ⟨h j, fun i => h _⟩, fun h i => ?_⟩
  obtain ⟨k,rfl⟩ := (oneLeaves j).surjective i
  cases k with
  | inl k => rw [oneLeaves_inl]; exact h.1
  | inr k => exact h.2 k

lemma box_tendsto (n : ℕ) : Tendsto (fun s : Finset ι => box s n) atTop atTop := by
  classical
  refine tendsto_atTop.2 fun S => ?_
  filter_upwards [eventually_ge_atTop (S.biUnion (fun I => Finset.univ.image I))]
    with s hs I hI
  exact Fintype.mem_piFinset.mpr fun i =>
    hs (Finset.mem_biUnion.mpr ⟨I,hI,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)

def truncate (s : Finset ι) (f : SectorL2 n) :=
  project (productBasis b n) (box s n) f

lemma truncate_limit (f : SectorL2 n) :
    Tendsto (fun s => truncate b s f) atTop (𝓝 f) :=
  (project_limit (productBasis b n) f).comp (box_tendsto n)

lemma truncate_tagged [DecidableEq ι] (s : Finset ι) (j : Fin (n+1)) (K : Fin n → ι)
    (u : SpatialL2) :
    truncate b s (taggedL2 b j K u) =
      if K ∈ box s n then taggedL2 b j K (project b s u) else 0 := by
  apply (productBasis b (n+1)).repr.injective
  ext I
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, truncate, project_coeff,
    productBasis_apply, atom_tagged]
  simp only [box_split s j I]
  by_cases h : (split j I).2 = K
  · by_cases hk : K ∈ box s n
    · simp [h, hk, atom_tagged, project_coeff]
    · simp [h, hk]
  by_cases hk : K ∈ box s n <;> simp [h, hk, atom_tagged]

lemma slot_le (s : Finset ι) (j : Fin (n+1)) {f : Config (n+1) → ℂ}
    (hf : MemLp f 2 volume) (u : SpatialL2) :
    (∫ z, ‖sliceOverlap u j (truncate b s (hf.toLp _)) z‖ ^ 2) ≤
      ∫ z, ‖sliceOverlap ⇑(project b s u) j f z‖ ^ 2 := by
  classical
  have ht := Lp.memLp (truncate b s (hf.toLp _))
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp
  rw [← atom_trace b (memLp_sliceOverlap (Lp.memLp u) ht j),
    ← atom_trace b (memLp_sliceOverlap (Lp.memLp _) hf j)]
  refine tsum_le_tsum fun K => ?_
  rw [← tagged_pair b ht j K u, ← tagged_pair b hf j K (project b s u), Lp.toLp_coeFn]
  have he : inner ℂ (taggedL2 b j K u) (truncate b s (hf.toLp _)) =
      inner ℂ (truncate b s (taggedL2 b j K u)) (hf.toLp _) := project_symm _ _ _ _
  rw [he, truncate_tagged]
  split <;> simp

def truncateWave (s : Finset ι) {ψ : Spins n → Config n → ℂ}
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (σ : Spins n) : Config n → ℂ :=
  truncate b s ((hψ σ).toLp _)

lemma truncateWave_memLp (s : Finset ι) {ψ : Spins n → Config n → ℂ}
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (σ : Spins n) :
    MemLp (truncateWave b s hψ σ) 2 volume := Lp.memLp _

lemma sectorProbe_truncate_le (s : Finset ι) {ψ : Spins (n+1) → Config (n+1) → ℂ}
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (u : SpatialL2) :
    (sectorProbe u (truncateWave b s hψ)).re ≤ (sectorProbe ⇑(project b s u) ψ).re := by
  rw [sectorProbe_eq_sliceOverlap (Lp.memLp u) (truncateWave_memLp b s hψ),
    sectorProbe_eq_sliceOverlap (Lp.memLp _) hψ, Complex.ofReal_re, Complex.ofReal_re]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ => slot_le b s j (hψ σ) u

lemma sectorProbe_congr {ψ : Spins (n+1) → Config (n+1) → ℂ}
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) {u : R3 → ℂ} (hu : MemLp u 2 volume) :
    sectorProbe u ψ = sectorProbe (hu.toLp _) ψ := by
  rw [sectorProbe_eq_sliceOverlap hu hψ, sectorProbe_eq_sliceOverlap (Lp.memLp _) hψ]
  refine congrArg Complex.ofReal (Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun σ _ => integral_congr_ae (ae_of_all _ fun z => ?_))
  exact congrArg (fun w : ℂ => ‖w‖ ^ 2)
    (integral_congr_ae (hu.coeFn_toLp.symm.mono fun y hy => by simp only [hy]))

variable {Γ : FockEnsemble} {N : ℝ} {Y : DensityMatrix ℂ N}

structure Diagonal (Γ : FockEnsemble) (Y : DensityMatrix ℂ N) (b : HilbertBasis ι ℂ SpatialL2)
    (e : ι → ℕ) : Prop where
  injective : Function.Injective e
  orbital : ∀ i, Y.orbital (e i) = b i
  eigen : ∀ i, Γ.reducedOperator (b i) = (Y.occupation (e i) : ℂ) • b i
  outside : ∀ j ∉ Set.range e, Y.occupation j = 0

variable {b} {e : ι → ℕ}

lemma Diagonal.natural (d : Diagonal Γ Y b e) : Γ.IsNaturalMatrix Y :=
  ⟨ι,b,e,d.injective,d.orbital,d.eigen,d.outside⟩

lemma Diagonal.project_probe_le (d : Diagonal Γ Y b e) (hΓ : Γ.HasMean N) (s : Finset ι)
    {u : R3 → ℂ} (hu : MemLp u 2 volume) :
    Γ.rankOneExpectation ⇑(project b s (hu.toLp u)) ≤ Γ.rankOneExpectation u := by
  classical
  rw [d.natural.rankOneExpectation hΓ (Lp.memLp _), d.natural.rankOneExpectation hΓ hu]
  refine tsum_le_tsum fun i => ?_
  by_cases hi : i ∈ Set.range e
  · obtain ⟨l,rfl⟩ := hi
    rw [d.orbital, ← L2.inner_def, ← inner_eq_integral_of_ae hu.coeFn_toLp Filter.EventuallyEq.rfl,
      norm_inner_symm, norm_inner_symm (𝕜 := ℂ) (hu.toLp _) (b l), project_coeff]
    by_cases hl : l ∈ s <;> simp [hl]
  · simp [d.outside i hi]

lemma Diagonal.truncate_probe_le (d : Diagonal Γ Y b e) (hΓ : Γ.HasMean N) (s : Finset ι)
    (k : ℕ) (n : ℕ) {u : R3 → ℂ} (hu : MemLp u 2 volume) :
    (Γ.weight k : ℝ≥0∞) * ENNReal.ofReal
      (sectorProbe u (truncateWave b s ((Γ.vector k).memLp (n+1)))).re ≤
        Γ.rankOneExpectation u := by
  rw [sectorProbe_congr (truncateWave_memLp b s ((Γ.vector k).memLp (n+1))) hu]
  refine le_trans ?_ (d.project_probe_le hΓ s hu)
  unfold FockEnsemble.rankOneExpectation
  refine le_trans ?_ (le_tsum _ k)
  refine mul_le_mul_right (le_trans ?_ (le_tsum _ (n+1))) _
  exact ENNReal.ofReal_le_ofReal (sectorProbe_truncate_le b s ((Γ.vector k).memLp (n+1)) _)

lemma Diagonal.truncate_energy_le (d : Diagonal Γ Y b e) (hΓ : Γ.HasMean N)
    {v : R3 → ℝ} {r : ℝ} (P : FormProbeExpansion v r) (s : Finset ι) (k n : ℕ) :
    (Γ.weight k : ℝ≥0∞) *
      sectorSliceTrace v r (truncateWave b s ((Γ.vector k).memLp (n+1))) ≤
      Y.shiftedEnergy v r := by
  rw [← P.sector_trace (truncateWave_memLp b s ((Γ.vector k).memLp (n+1))),
    ← ENNReal.tsum_mul_left, P.matrix_trace d.natural hΓ]
  exact tsum_le_tsum fun i => d.truncate_probe_le hΓ s k n (P.memLp i)

variable (b) {ψ : Spins n → Config n → ℂ}

def coeff (ψ : Spins n → Config n → ℂ) (σ : Spins n) (I : Fin n → ι) :=
  ∫ x, inner ℂ (atom b I x) (ψ σ x)

lemma truncateWave_ae (s : Finset ι) (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (σ : Spins n) :
    truncateWave b s hψ σ =ᵐ[volume] fun x =>
      ∑ I ∈ box s n, coeff b ψ σ I * atom b I x := by
  have he (I) : inner ℂ (productBasis b n I) ((hψ σ).toLp _) = coeff b ψ σ I := by
    rw [productBasis_apply]
    exact inner_eq_integral_of_ae (atom_memLp b I).coeFn_toLp (hψ σ).coeFn_toLp
  simp_rw [truncateWave, truncate, project, he, productBasis_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  rw [show (fun x => ∑ I ∈ box s n, coeff b ψ σ I * atom b I x) =
      ∑ I ∈ box s n, coeff b ψ σ I • atom b I from by ext; simp]
  refine eventuallyEq_sum fun I _ => ?_
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [(atom_memLp b I).coeFn_toLp] with x hx
  simp only [atomL2, Pi.smul_apply, hx]

open Equiv in
lemma coeff_permute (ha : IsAntisymmetric ψ) (π : Perm (Fin n)) (σ : Spins n)
    (I : Fin n → ι) :
    coeff b ψ (σ ∘ π) (I ∘ π) = ((Perm.sign π : ℤ) : ℂ) * coeff b ψ σ I := by
  unfold coeff
  rw [← (measurePreserving_permute π).integral_comp (by
      rw [← funext (permuteL_apply π)]
      exact (permuteL π).toHomeomorph.measurableEmbedding), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ha π σ] with x hx
  have he : atom b (I ∘ π) (permute π x) = atom b I x :=
    Equiv.prod_comp π (fun i => b (I i) (pos x i))
  simp only [he, hx, RCLike.inner_apply, mul_assoc]

open Equiv in
lemma coeff_injective (ha : IsAntisymmetric ψ) (σ : Spins n) (I : Fin n → ι)
    (hc : coeff b ψ σ I ≠ 0) : Function.Injective (fun i => (I i, σ i)) := by
  intro i j hij
  by_contra h
  obtain ⟨hi,hσ⟩ := Prod.mk.inj hij
  have he := coeff_permute b ha (swap i j) σ I
  have hs {α : Type} (u : Fin n → α) (hu : u i = u j) : u ∘ swap i j = u := by
    funext a
    by_cases h1 : a = i
    · simp [h1,hu]
    by_cases h2 : a = j
    · simp [h2,hu]
    simp [swap_apply_of_ne_of_ne h1 h2]
  simp only [hs σ hσ, hs I hi, Perm.sign_swap h, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_mul, one_mul] at he
  exact hc (by linear_combination he / 2)

variable {b}

lemma Diagonal.coeff_occupied (d : Diagonal Γ Y b e) (hΓ : Γ.HasMean N) (k : ℕ)
    (hk : Γ.weight k ≠ 0) (σ : Spins (n+1)) (I : Fin (n+1) → ι)
    (hc : coeff b ((Γ.vector k).wave (n+1)) σ I ≠ 0) (j : Fin (n+1)) :
    Y.occupation (e (I j)) ≠ 0 := by
  intro hi
  have h := Γ.reducedOperator_probe hΓ (Lp.memLp (b (I j)))
  rw [Lp.toLp_coeFn, d.eigen, hi, Complex.ofReal_zero, zero_smul, inner_zero_right] at h
  have hp := ENNReal.ofReal_toReal (Γ.rankOneExpectation_ne_top hΓ (Lp.memLp (b (I j))))
  rw [Complex.ofReal_eq_zero.mp h.symm, ENNReal.ofReal_zero] at hp
  symm at hp
  have hle := ReducedKinetic.single_slot_le Γ k σ j (Lp.memLp (b (I j)))
  rw [hp] at hle
  have hn := (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle)).resolve_left
    (show (Γ.weight k : ℝ≥0∞) ≠ 0 by exact_mod_cast hk)
  have hslot := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    ((memLp_sliceOverlap (Lp.memLp (b (I j))) ((Γ.vector k).memLp _ σ) j).integrable_norm_pow
      two_ne_zero)).mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hn)
        (integral_nonneg fun _ => sq_nonneg _))
  apply hc
  rw [coeff, atom_pair b ((Γ.vector k).memLp _ σ) j]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hslot] with z hz
  have hx := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz)
  simp [hx]

open Equiv

variable (b)

def alternant (I : Fin n → ι) (τ σ : Spins n) (x : Config n) : ℂ :=
  ∑ π : Perm (Fin n), SlaterFamily.coeff π *
    if σ = τ ∘ π then atom b (I ∘ π) x else 0

variable {b}

lemma Diagonal.alternant_eq (d : Diagonal Γ Y b e) (I : Fin n → ι) (τ : Spins n)
    (hin : Function.Injective (fun i => (e (I i), τ i)))
    (ho : ∀ i, Y.occupation (e (I i)) ≠ 0) :
    alternant b I τ =
      (SlaterFamily.ofOccupied Y ⟨fun i => (e (I i), τ i), hin⟩ ho).wave := by
  funext σ x
  rw [alternant, SlaterFamily.wave_eq_sum]
  refine Finset.sum_congr rfl fun π _ => congrArg (SlaterFamily.coeff π * ·) ?_
  by_cases h : σ = τ ∘ π
  · subst σ
    simp [SlaterFamily.term, SlaterFamily.ofOccupied, atom, d.orbital]
  rw [ite_eq_right h, SlaterFamily.term]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  symm
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    simp only [Function.comp_apply] at hi
    simp [SlaterFamily.ofOccupied, hi])

variable (b)

lemma coeff_reindex (ha : IsAntisymmetric ψ) (π : Perm (Fin n)) (σ : Spins n)
    (I : Fin n → ι) (x : Config n) :
    (∑ τ : Spins n, coeff b ψ τ I * (SlaterFamily.coeff π *
      if σ = τ ∘ π then atom b (I ∘ π) x else 0)) =
    (Real.sqrt n.factorial : ℂ)⁻¹ * (coeff b ψ σ (I ∘ π) * atom b (I ∘ π) x) := by
  have he : (σ ∘ π.symm) ∘ π = σ := funext fun i => by simp
  have hc := coeff_permute b ha π (σ ∘ π.symm) I
  rw [he] at hc
  rw [Fintype.sum_eq_single (σ ∘ π.symm), he, ite_eq_left rfl,
    hc, SlaterFamily.coeff]
  · ring
  intro τ hτ
  have h : σ ≠ τ ∘ π := by
    intro h
    apply hτ
    rw [h]
    funext i
    simp
  rw [ite_eq_right h, mul_zero, mul_zero]

lemma sum_reindex (s : Finset ι) (π : Perm (Fin n)) (f : (Fin n → ι) → ℂ) :
    ∑ I ∈ box s n, f (I ∘ π) = ∑ I ∈ box s n, f I := by
  refine Finset.sum_bij' (fun I _ => I ∘ π) (fun I _ => I ∘ π.symm) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ h => Fintype.mem_piFinset.mpr fun _ => Fintype.mem_piFinset.mp h _
  · exact fun _ h => Fintype.mem_piFinset.mpr fun _ => Fintype.mem_piFinset.mp h _
  · intro I _
    funext i
    simp
  · intro I _
    funext i
    simp

lemma alternant_sum (s : Finset ι) (ha : IsAntisymmetric ψ) (σ : Spins n) (x : Config n) :
    (∑ I ∈ box s n, ∑ τ, coeff b ψ τ I * alternant b I τ σ x) =
    (n.factorial : ℂ) * ((Real.sqrt n.factorial : ℂ)⁻¹ *
      ∑ I ∈ box s n, coeff b ψ σ I * atom b I x) := by
  simp_rw [alternant, Finset.mul_sum]
  have he (I : Fin n → ι) :
      (∑ τ : Spins n, ∑ π : Perm (Fin n), coeff b ψ τ I * (SlaterFamily.coeff π *
        if σ = τ ∘ π then atom b (I ∘ π) x else 0)) =
      ∑ π : Perm (Fin n), (Real.sqrt n.factorial : ℂ)⁻¹ *
        (coeff b ψ σ (I ∘ π) * atom b (I ∘ π) x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun π _ => coeff_reindex b ha π σ I x
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [sum_reindex s _ (fun I => (Real.sqrt n.factorial : ℂ)⁻¹ *
      (coeff b ψ σ I * atom b I x))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]

def finiteWave (s : Finset ι) (ψ : Spins n → Config n → ℂ) :=
  ∑ I ∈ box s n, ∑ τ, ((Real.sqrt n.factorial : ℂ)⁻¹ * coeff b ψ τ I) • alternant b I τ

lemma finiteWave_ae (s : Finset ι) (hψ : ∀ σ, MemLp (ψ σ) 2 volume)
    (ha : IsAntisymmetric ψ) (σ : Spins n) :
    finiteWave b s ψ σ =ᵐ[volume] truncateWave b s hψ σ := by
  filter_upwards [truncateWave_ae b s hψ σ] with x hx
  rw [hx]
  simp only [finiteWave, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, alternant_sum b s ha σ x]
  have hs : (Real.sqrt n.factorial : ℂ) ^ 2 = n.factorial := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n.factorial)
  rw [mul_left_comm, ← mul_assoc ((Real.sqrt n.factorial : ℂ)⁻¹),
    ← sq, inv_pow, hs, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n),
    one_mul]

variable {b} {v : R3 → ℝ} {r : ℝ}

lemma Diagonal.finiteWave_mem_span (d : Diagonal Γ Y b e) (hΓ : Γ.HasMean N)
    (hv : InClosableClass ℂ v) (hf : Y.shiftedEnergy v r ≠ ∞) (s : Finset ι)
    (k : ℕ) (hk : Γ.weight k ≠ 0) (n : ℕ) :
    finiteWave b s ((Γ.vector k).wave (n+1)) ∈
      Submodule.span ℂ {ψ : Spins (n+1) → Config (n+1) → ℂ |
        (∀ σ, MemLp (ψ σ) 2 volume) ∧ ∃ E, HasClosedNoninteractingSectorValue v r ψ E} := by
  choose! E hE using fun i hi => Y.exists_orbital_energy_of_shiftedEnergy_ne_top hf i hi
  unfold finiteWave
  refine Submodule.sum_mem _ fun I _ => Submodule.sum_mem _ fun τ _ => ?_
  by_cases hc : coeff b ((Γ.vector k).wave (n+1)) τ I = 0
  · simp [hc]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hin := coeff_injective b ((Γ.vector k).antisymmetric (n+1)) τ I hc
  have hi : Function.Injective (fun i => (e (I i), τ i)) := by
    intro i j hij
    obtain ⟨h1,h2⟩ := Prod.mk.inj hij
    exact hin (Prod.ext (d.injective h1) h2)
  have ho := d.coeff_occupied hΓ k hk τ I hc
  rw [d.alternant_eq I τ hi ho]
  exact ⟨SlaterFamily.memLp_wave _, _, SlaterFamily.closedValue_ofOccupied ⟨fun i => (e (I i), τ i), hi⟩ ho hE
    ((inClosableClass_complex_iff_real v).mp hv) r⟩

lemma truncateWave_limit (b : HilbertBasis ι ℂ SpatialL2)
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (σ : Spins n) :
    Tendsto (fun s => eLpNorm (truncateWave b s hψ σ - ψ σ) 2 volume) atTop (𝓝 0) := by
  rw [← Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun s => truncateWave_memLp b s hψ σ) _ (hψ σ)]
  exact (truncate_limit b ((hψ σ).toLp _)).congr fun s =>
    (Lp.ext (truncateWave_memLp b s hψ σ).coeFn_toLp).symm

theorem Diagonal.approximation (d : Diagonal Γ Y b e) (hΓ : Γ.HasMean N)
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v r) (hf : Y.shiftedEnergy v r ≠ ∞)
    (k : ℕ) (hk : Γ.weight k ≠ 0) (n : ℕ) :
    ∃ u : ℕ → Spins (n+1) → Config (n+1) → ℂ,
      (∀ l σ, MemLp (u l σ) 2 volume) ∧
      (∀ l, ∃ f ∈ Submodule.span ℂ {ψ : Spins (n+1) → Config (n+1) → ℂ |
        (∀ σ, MemLp (ψ σ) 2 volume) ∧ ∃ E, HasClosedNoninteractingSectorValue v r ψ E}, ∀ σ, f σ =ᵐ[volume] u l σ) ∧
      (∀ σ, Tendsto (fun l => eLpNorm (u l σ - (Γ.vector k).wave (n+1) σ) 2 volume)
        atTop (𝓝 0)) ∧
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ l, sectorSliceTrace v r (u l) ≤ C := by
  let := ReducedProbe.basis_countable b
  obtain ⟨s, ht⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  obtain ⟨P⟩ := FormProbeExpansion.exists_of_valid hv hs
  refine ⟨fun l => truncateWave b (s l) ((Γ.vector k).memLp (n+1)),
    fun l => truncateWave_memLp _ _ _, fun l =>
    ⟨_, d.finiteWave_mem_span hΓ hv hf (s l) k hk n,
      finiteWave_ae b (s l) ((Γ.vector k).memLp (n+1)) ((Γ.vector k).antisymmetric _)⟩,
    fun σ => (truncateWave_limit b ((Γ.vector k).memLp _) σ).comp ht,
    Y.shiftedEnergy v (r+1) / Γ.weight k, ?_, fun l => ?_⟩
  · rw [Y.shiftedEnergy_add_one hv hs]
    exact ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hf, ENNReal.ofReal_ne_top⟩)
      (by exact_mod_cast hk)
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hk)) (Or.inl ENNReal.coe_ne_top)).mpr
  rw [mul_comm]
  refine le_trans (mul_le_mul_right ?_ _) (d.truncate_energy_le hΓ P (s l) k n)
  rw [sectorSliceTrace_add_one hv hs (truncateWave_memLp _ _ _)]
  exact le_self_add

/-- The parts of the closed form argument independent of the
natural orbitals and the ensemble. -/
structure ClosureLaws (v : R3 → ℝ) (r : ℝ) : Prop where
  span : ∀ {n : ℕ} {ψ : Spins (n+1) → Config (n+1) → ℂ}, (∀ σ, MemLp (ψ σ) 2 volume) →
    ψ ∈ Submodule.span ℂ {f : Spins (n+1) → Config (n+1) → ℂ |
      (∀ σ, MemLp (f σ) 2 volume) ∧ ∃ E, HasClosedNoninteractingSectorValue v r f E} →
    ∃ E, HasClosedNoninteractingSectorValue v r ψ E
  bounded : ∀ {n : ℕ} {ψ : Spins (n+1) → Config (n+1) → ℂ}, (∀ σ, MemLp (ψ σ) 2 volume) →
    ∀ u : ℕ → Spins (n+1) → Config (n+1) → ℂ, (∀ l σ, MemLp (u l σ) 2 volume) →
    (∀ σ, Tendsto (fun l => eLpNorm (u l σ - ψ σ) 2 volume) atTop (𝓝 0)) →
    (∃ C : ℝ, ∀ l, ∃ E ≤ C, HasClosedNoninteractingSectorValue v r (u l) E) →
    ∃ E, HasClosedNoninteractingSectorValue v r ψ E
  trace : ∀ {n : ℕ} {ψ : Spins (n+1) → Config (n+1) → ℂ} {E : ℝ},
    (∀ σ, MemLp (ψ σ) 2 volume) → HasClosedNoninteractingSectorValue v r ψ E →
    sectorSliceTrace v r ψ = ENNReal.ofReal E

lemma closed_congr {f g : Spins n → Config n → ℂ} {E : ℝ}
    (h : HasClosedNoninteractingSectorValue v r f E) (he : ∀ σ, f σ =ᵐ[volume] g σ) :
    HasClosedNoninteractingSectorValue v r g E := by
  obtain ⟨u, hu, hc, ht, hE⟩ := h
  refine ⟨u, hu, hc, fun σ => (ht σ).congr fun l => eLpNorm_congr_ae ?_, hE⟩
  exact EventuallyEq.rfl.sub (he σ)

theorem Diagonal.closed (d : Diagonal Γ Y b e) (hΓ : Γ.HasMean N)
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v r) (hf : Y.shiftedEnergy v r ≠ ∞)
    (h : ClosureLaws v r) (k : ℕ) (hk : Γ.weight k ≠ 0) (n : ℕ) :
    ∃ E, HasClosedNoninteractingSectorValue v r ((Γ.vector k).wave (n+1)) E := by
  obtain ⟨u,hu,hspan,ht,C,hC,hb⟩ := d.approximation hΓ hv hs hf k hk n
  refine h.bounded ((Γ.vector k).memLp _) u hu ht ⟨C.toReal, fun l => ?_⟩
  obtain ⟨f,hf,he⟩ := hspan l
  obtain ⟨E,hE⟩ := h.span (fun σ => (hu l σ).ae_eq (he σ).symm) hf
  have hval := closed_congr hE he
  refine ⟨E, ?_, hval⟩
  have hp := hb l
  rw [h.trace (hu l) hval] at hp
  exact le_trans (by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _) (ENNReal.toReal_mono hC hp)

theorem shiftedEnergy_eq (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v r) (laws : ClosureLaws v r) :
    Y.shiftedEnergy v r = Γ.noninteractingShiftedEnergy v r := by
  obtain ⟨ι,b,e,hi,ho,he,hz⟩ := h
  have d : Diagonal Γ Y b e := ⟨hi,ho,he,hz⟩
  refine le_antisymm ?_ ?_
  · rw [← d.natural.sliceTrace hΓ hv hs, Γ.noninteractingShiftedEnergy_succ]
    refine tsum_le_tsum fun k => mul_le_mul_right (tsum_le_tsum fun n => ?_) _
    exact le_iInf fun E => (laws.trace ((Γ.vector k).memLp _) E.property).le
  by_cases hf : Y.shiftedEnergy v r = ∞
  · rw [hf]
    exact le_top
  rw [← d.natural.sliceTrace hΓ hv hs, Γ.noninteractingShiftedEnergy_succ]
  refine tsum_le_tsum fun k => ?_
  by_cases hk : Γ.weight k = 0
  · simp [hk]
  refine mul_le_mul_right (tsum_le_tsum fun n => ?_) _
  obtain ⟨E,hE⟩ := d.closed hΓ hv hs hf laws k hk n
  rw [laws.trace ((Γ.vector k).memLp _) hE]
  exact hE.shiftedEnergy_le

end MolecularGround.Fractional.SectorRecovery
