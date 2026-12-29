module

public import MolecularGround.Fractional.SlaterShiftedEnergy
public import MolecularGround.Fractional.NoninteractingSectorSlices

/-!
# Stationary Slater determinants

Use the real and imaginary completed form spaces to evaluate one-particle
form pairings on the finite linear combinations appearing in a determinant
slice. Spatial derivatives of the occupied orbitals are not required.
-/

open MeasureTheory UniformSpace Equiv
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {v : R3 → ℝ} {ε : ℝ}

namespace SlaterStationary

private def corePair (d : RealFormData) (y : Completion d.Test) (a : d.Test) : ℝ :=
  inner ℝ y (a : Completion d.Test) - d.shift * inner ℝ (d.formEmbed y) (d.testEmbedding a)

private def RealAction (d : RealFormData) (f h : R3 → ℝ) : Prop :=
  MemLp f 2 volume ∧ MemLp h 2 volume ∧ ∃ y : Completion d.Test,
    d.formEmbed y =ᵐ[volume] f ∧ ∀ a : d.Test, corePair d y a = ∫ x, d.fn a x * h x

private def Action (d : RealFormData) (f h : R3 → ℂ) : Prop :=
  RealAction d (fun x => (f x).re) (fun x => (h x).re) ∧
  RealAction d (fun x => (f x).im) (fun x => (h x).im)

variable {d : RealFormData}

private lemma RealAction.add {f g h k : R3 → ℝ} (hf : RealAction d f h)
    (hg : RealAction d g k) : RealAction d (fun x => f x + g x) (fun x => h x + k x) := by
  obtain ⟨hf, hh, y, hy, h1⟩ := hf
  obtain ⟨hg, hk, z, hz, h2⟩ := hg
  refine ⟨hf.add hg, hh.add hk, y + z, ?_, fun a => ?_⟩
  · rw [map_add]
    exact (Lp.coeFn_add _ _).trans (hy.add hz)
  · have hi : Integrable (fun x => d.fn a x * h x) := (d.fn_test a).memLp.integrable_mul hh
    have hj : Integrable (fun x => d.fn a x * k x) := (d.fn_test a).memLp.integrable_mul hk
    simp_rw [mul_add]
    rw [integral_add hi hj, ← h1 a, ← h2 a]
    simp only [corePair, map_add, inner_add_left]
    ring

private lemma RealAction.smul {f h : R3 → ℝ} (hf : RealAction d f h) (c : ℝ) :
    RealAction d (fun x => c * f x) (fun x => c * h x) := by
  obtain ⟨hf, hh, y, hy, h1⟩ := hf
  refine ⟨hf.const_mul c, hh.const_mul c, c • y, ?_, fun a => ?_⟩
  · rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans (hy.const_smul c)
  · simp_rw [mul_left_comm (d.fn a _) c, integral_const_mul, ← h1 a]
    simp only [corePair, map_smul, real_inner_smul_left]
    ring

private lemma Action.mul {f h : R3 → ℂ} (hf : Action d f h) (c : ℂ) :
    Action d (fun x => c * f x) (fun x => c * h x) := by
  constructor
  · simpa only [Complex.mul_re, sub_eq_add_neg, neg_mul] using
      (hf.1.smul c.re).add (hf.2.smul (-c.im))
  · simpa only [Complex.mul_im] using (hf.2.smul c.re).add (hf.1.smul c.im)

private lemma Action.sum {ι : Type} {f h : ι → R3 → ℂ} (t : Finset ι)
    (hf : ∀ i, Action d (f i) (h i)) :
    Action d (fun x => ∑ i ∈ t, f i x) (fun x => ∑ i ∈ t, h i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h0 : RealAction d (fun _ => 0) (fun _ => 0) := by
      refine ⟨MemLp.zero', MemLp.zero', 0, ?_, ?_⟩ <;> simp [corePair]
      exact Lp.coeFn_zero ℝ 2 (volume : Measure R3)
    simpa [Action] using And.intro h0 h0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(hf i).1.add ih.1, (hf i).2.add ih.2⟩

private lemma real_pair {f : R3 → ℝ} (hf : MemLp f 2 volume) (y : Completion d.Test)
    (hy : d.formEmbed y =ᵐ[volume] f) (a : d.Test) :
    ∃ P M, HasClosedFormValue d.v (f + d.fn a) P ∧ HasClosedFormValue d.v (f - d.fn a) M ∧
      P - M = 4 * corePair d y a := by
  have hy' : d.formEmbed y = hf.toLp f := Lp.ext (hy.trans hf.coeFn_toLp.symm)
  have ha := (d.fn_test a).memLp
  have hp := d.closureValue_of_domain (hf.add ha) (y := y + a) (by
    rw [map_add, hy', d.formEmbed_coe, hf.toLp_add ha]; rfl)
  have hm := d.closureValue_of_domain (hf.sub ha) (y := y - a) (by
    rw [map_sub, hy', d.formEmbed_coe, hf.toLp_sub ha]; rfl)
  refine ⟨_, _, hp, hm, ?_⟩
  unfold corePair
  rw [hy', hf.toLp_add ha, hf.toLp_sub ha, norm_add_sq_real, norm_sub_sq_real,
    norm_add_sq_real, norm_sub_sq_real]
  change _ = 4 * (_ - _ * inner ℝ _ (ha.toLp _))
  ring

private lemma complex_pair {f t : R3 → ℂ} (hf : MemLp f 2 volume) (ht : IsTest t)
    {y z : Completion d.Test} (hy : d.formEmbed y =ᵐ[volume] fun x => (f x).re)
    (hz : d.formEmbed z =ᵐ[volume] fun x => (f x).im)
    (a b : d.Test) (ha : d.fn a = fun x => (t x).re) (hb : d.fn b = fun x => (t x).im) :
    ∃ P M, HasClosedFormValue d.v (f + t) P ∧ HasClosedFormValue d.v (f - t) M ∧
      P - M = 4 * (corePair d y a + corePair d z b) := by
  obtain ⟨pr, mr, hpr, hmr, hr⟩ := real_pair (Complex.reCLM.comp_memLp' hf) y hy a
  obtain ⟨pi, mi, hpi, hmi, hi⟩ := real_pair (Complex.imCLM.comp_memLp' hf) z hz b
  rw [ha] at hpr hmr
  rw [hb] at hpi hmi
  refine ⟨pr + pi, mr + mi, closedFormValue_of_real_imaginary d.locallyIntegrable
    (hf.add ht.memLp) ?_ ?_, closedFormValue_of_real_imaginary d.locallyIntegrable
    (hf.sub ht.memLp) ?_ ?_, ?_⟩
  · simpa [Pi.add_def] using hpr
  · simpa [Pi.add_def] using hpi
  · simpa [Pi.sub_def] using hmr
  · simpa [Pi.sub_def] using hmi
  · linarith

private lemma of_eigen {f : R3 → ℂ} (hv : InClosableClass ℝ v) (hf : MemLp f 2 volume)
    (he : IsFormEigenvector v f ε) :
    Action (formDataOfInC2 v hv) f (fun x => ε • f x) := by
  let d := formDataOfInC2 v hv
  have hr := Complex.reCLM.comp_memLp' hf
  have hi := Complex.imCLM.comp_memLp' hf
  obtain ⟨_, _, hr', hi', -⟩ := he.1.re_im hv hf
  obtain ⟨y, hy', -⟩ := d.domain_of_closureValue hr hr'
  obtain ⟨z, hz', -⟩ := d.domain_of_closureValue hi hi'
  have hy : d.formEmbed y =ᵐ[volume] fun x => (f x).re := hy' ▸ hr.coeFn_toLp
  have hz : d.formEmbed z =ᵐ[volume] fun x => (f x).im := hz' ▸ hi.coeFn_toLp
  have hu := (inClosableClass_complex_iff_real v).mpr hv
  have hx (t : R3 → ℂ) (ht : IsTest t) (a b : d.Test)
      (ha : d.fn a = fun x => (t x).re) (hb : d.fn b = fun x => (t x).im) :
      corePair d y a + corePair d z b = ε * ∫ x, (inner ℂ (f x) (t x)).re := by
    obtain ⟨P,M,hp,hm,hval⟩ := complex_pair hf ht hy hz a b ha hb
    obtain ⟨p,m,hp',hm',hval'⟩ := he.2 t ht
    have h1 := closedFormValue_unique_complex hu (hf.add ht.memLp) hp hp'
    have h2 := closedFormValue_unique_complex hu (hf.sub ht.memLp) hm hm'
    linarith
  have h0 (u : Completion d.Test) : corePair d u 0 = 0 := by simp [corePair]
  constructor
  · refine ⟨hr, ?_, y, hy, fun a => ?_⟩
    · simpa [Complex.real_smul] using hr.const_mul ε
    have h := hx _ ((d.fn_test a).clm Complex.ofRealCLM) a 0 rfl (by
      change (fun _ => (0 : ℝ)) = _
      simp)
    simp only [h0, add_zero, Complex.ofRealCLM_apply, RCLike.inner_apply, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero] at h
    rw [h]
    simp [d, Complex.real_smul, mul_left_comm _ ε, integral_const_mul]
  · refine ⟨hi, ?_, z, hz, fun a => ?_⟩
    · simpa [Complex.real_smul] using hi.const_mul ε
    let T := Complex.I • Complex.ofRealCLM
    have h := hx _ ((d.fn_test a).clm T) 0 a (by
      change (fun _ => (0 : ℝ)) = _
      simp [T]) (by simp [T])
    simp [h0, T, Complex.mul_re] at h
    rw [h]
    simp [d, Complex.real_smul, mul_left_comm _ ε, integral_const_mul]

private lemma Action.polarization {f h : R3 → ℂ} (hf : MemLp f 2 volume)
    (ha : Action d f h) : HasTestAction d.v f h := by
  intro t ht
  obtain ⟨⟨-, hr, y, hy, h1⟩, ⟨-, hi, z, hz, h2⟩⟩ := ha
  let a : d.Test := ⟨_, ht.clm Complex.reCLM⟩
  let b : d.Test := ⟨_, ht.clm Complex.imCLM⟩
  obtain ⟨p,m,hp,hm,he⟩ := complex_pair hf ht hy hz a b rfl rfl
  refine ⟨p,m,hp,hm,he.trans ?_⟩
  have hR : Integrable (fun x => d.fn a x * (h x).re) := (d.fn_test a).memLp.integrable_mul hr
  have hI : Integrable (fun x => d.fn b x * (h x).im) := (d.fn_test b).memLp.integrable_mul hi
  rw [h1, h2, ← integral_add hR hI]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (t x).re * (h x).re + (t x).im * (h x).im = _
  simp [Complex.mul_re]

/-- Finite superpositions of closed-form eigenvectors have the expected
test action even when their eigenvalues differ. -/
lemma superposition {ι : Type} [Fintype ι] (hv : InClosableClass ℝ v)
    {f : ι → R3 → ℂ} {e : ι → ℝ} (hf : ∀ i, MemLp (f i) 2 volume)
    (he : ∀ i, IsFormEigenvector v (f i) (e i)) (c : ι → ℂ) :
    HasTestAction v (fun x => ∑ i, c i * f i x)
      (fun x => ∑ i, c i * (e i • f i x)) :=
  Action.polarization (memLp_finsetSum _ fun i _ => (hf i).const_mul _)
    (Action.sum _ fun i => (of_eigen hv (hf i) (he i)).mul (c i))

variable {n : ℕ} {N : ℝ} {Y : DensityMatrix ℂ N} {e : ℕ → ℝ}

variable (F : SlaterFamily n)

def image (b : Fin n → ℝ) (j : Fin n) (σ : Spins n) (x : Config n) :=
  ∑ π : Perm (Fin n), SlaterFamily.coeff π * (b (π j) • F.term π σ x)

lemma memLp_image (b : Fin n → ℝ) (j : Fin n) (σ : Spins n) :
    MemLp (image F b j σ) 2 volume :=
  memLp_finsetSum _ fun π _ => ((F.memLp_term π σ).const_smul (b (π j))).const_mul _

lemma sum_image (b : Fin n → ℝ) (σ : Spins n) (x : Config n) :
    (∑ j, image F b j σ x) = (∑ i, b i) • F.wave σ x := by
  unfold image
  rw [Finset.sum_comm, F.wave_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_smul, Equiv.sum_comp π b, mul_smul_comm]

lemma slot_action (hv : InClosableClass ℝ v) (l : Fin n ↪ ℕ × Fin 2)
    (h : ∀ i, Y.occupation (l i).1 ≠ 0)
    (he : ∀ i, Y.occupation i ≠ 0 → IsFormEigenvector v (Y.orbital i) (e i))
    (j : Fin n) (σ : Spins n) :
    HasSlotAction v j ((SlaterFamily.ofOccupied Y l h).wave σ)
      (image (SlaterFamily.ofOccupied Y l h) (fun i => e (l i).1) j σ) := by
  refine ⟨memLp_image _ _ _ _, fun x => ?_⟩
  let D := SlaterFamily.ofOccupied Y l h
  let r (π : Perm (Fin n)) := ∏ i ∈ Finset.univ.erase j, D.orbital (π i) (σ i) (pos x i)
  let c (π : Perm (Fin n)) := if σ j = (l (π j)).2 then r π else 0
  have ht (π : Perm (Fin n)) (y : R3) :
      D.term π σ (replacePos x j y) = c π * Y.orbital (l (π j)).1 y := by
    have hr : (∏ i ∈ Finset.univ.erase j,
        D.orbital (π i) (σ i) (pos (replacePos x j y) i)) = r π := by
      exact Finset.prod_congr rfl fun i hi => by
        rw [pos_replacePos, ite_eq_right (Finset.mem_erase.mp hi).1]
    unfold SlaterFamily.term
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hr, pos_replacePos, ite_eq_left rfl]
    by_cases hs : σ j = (l (π j)).2 <;> simp [D, SlaterFamily.ofOccupied, c, hs]
  have hw : (fun y => D.wave σ (replacePos x j y)) =
      fun y => ∑ π, (SlaterFamily.coeff π * c π) * Y.orbital (l (π j)).1 y := by
    funext y
    simp only [D.wave_eq_sum, ht, mul_assoc]
  have hg : (fun y => image D (fun i => e (l i).1) j σ (replacePos x j y)) =
      fun y => ∑ π, (SlaterFamily.coeff π * c π) *
        (e (l (π j)).1 • Y.orbital (l (π j)).1 y) := by
    funext y
    simp only [image, ht, Complex.real_smul]
    exact Finset.sum_congr rfl fun π _ => by ring
  change HasTestAction v (fun y => D.wave σ (replacePos x j y))
    (fun y => image D (fun i => e (l i).1) j σ (replacePos x j y))
  rw [hw, hg]
  exact superposition hv (f := fun π : Perm (Fin n) => Y.orbital (l (π j)).1)
    (e := fun π => e (l (π j)).1) (fun π => Y.memLp _ (h (π j)))
    (fun π => he _ (h (π j))) (fun π => SlaterFamily.coeff π * c π)

theorem ofOccupied (hv : InClosableClass ℝ v) (l : Fin n ↪ ℕ × Fin 2)
    (h : ∀ i, Y.occupation (l i).1 ≠ 0)
    (he : ∀ i, Y.occupation i ≠ 0 → IsFormEigenvector v (Y.orbital i) (e i)) :
    IsStationary v (SlaterFamily.ofOccupied Y l h).wave (∑ i, e (l i).1) :=
  ⟨_, slot_action hv l h he, sum_image _ _⟩

private lemma replace_join (j : Fin (n+1)) (z : Config n) (y : R3) :
    replacePos (sectorSlotJoin j (0,z)) j y = sectorSlotJoin j (y,z) := by
  apply ext_pos
  intro i
  rw [pos_replacePos]
  by_cases hi : i = j
  · subst i
    simp
  rw [ite_eq_right hi]
  obtain ⟨k, rfl⟩ := exists_oneLeaves_inr hi
  simp only [sectorSlotJoin, Division.pos_join_inr]

private lemma integrated_action {f g t : Config (n+1) → ℂ} {j : Fin (n+1)}
    (h : HasSlotAction v j f g) (ht : IsTest t) :
    ∃ D : Config n → ℝ, Integrable D ∧
      (∀ z, ∃ P M, HasClosedFormValue v (fun y => f (sectorSlotJoin j (y,z)) +
          t (sectorSlotJoin j (y,z))) P ∧
        HasClosedFormValue v (fun y => f (sectorSlotJoin j (y,z)) -
          t (sectorSlotJoin j (y,z))) M ∧ P - M = D z) ∧
      (∫ z, D z) = 4 * ∫ x, (inner ℂ (g x) (t x)).re := by
  let b (x : Config (n+1)) := (inner ℂ (g x) (t x)).re
  have hb : Integrable b := by
    refine (L2.integrable_inner (𝕜 := ℂ) (h.1.toLp _) (ht.memLp.toLp _)).re.congr ?_
    filter_upwards [h.1.coeFn_toLp, ht.memLp.coeFn_toLp] with x hx hy
    unfold b
    rw [hx, hy]
    rfl
  have hm := measurePreserving_sectorSlotJoin j
  have hi : Integrable (fun p => b (sectorSlotJoin j p)) (volume.prod volume) :=
    hm.integrable_comp_of_integrable hb
  refine ⟨fun z => 4 * ∫ y, b (sectorSlotJoin j (y,z)), hi.integral_prod_right.const_mul _,
    fun z => ?_, ?_⟩
  · have h0 := h.2 (sectorSlotJoin j (0,z)) _ (isTest_sectorSlotSlice ht j z)
    simp_rw [replace_join] at h0
    exact h0
  · rw [integral_const_mul, ← integral_prod_symm _ hi]
    have h0 := integral_map hm.aemeasurable (f := b)
      (by rw [hm.map_eq]; exact hb.aestronglyMeasurable)
    rw [hm.map_eq] at h0
    exact congrArg ((4 : ℝ) * ·) h0.symm

/-- The polarized one-body forms integrated over the spectator coordinates.
Only the difference of the two values enters the equation. -/
theorem IsStationary.test {ψ t : Spins (n+1) → Config (n+1) → ℂ} {E : ℝ}
    (h : IsStationary v ψ E) (ht : IsSectorTest t) :
    ∃ D : Fin (n+1) → Spins (n+1) → Config n → ℝ,
      (∀ j σ, Integrable (D j σ)) ∧
      (∀ j σ z, ∃ P M,
        HasClosedFormValue v (fun y => (ψ + t) σ (sectorSlotJoin j (y,z))) P ∧
        HasClosedFormValue v (fun y => (ψ - t) σ (sectorSlotJoin j (y,z))) M ∧
        P - M = D j σ z) ∧
      (∑ j, ∑ σ, ∫ z, D j σ z) =
        4 * E * ∑ σ, ∫ x, (inner ℂ (ψ σ x) (t σ x)).re := by
  obtain ⟨g, hg, hsum⟩ := h
  choose D hD hpair he using fun j σ => integrated_action (hg j σ) (ht.1 σ)
  refine ⟨D, hD, hpair, ?_⟩
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [he, ← Finset.mul_sum]
  have hi (j) : Integrable (fun x => (inner ℂ (g j σ x) (t σ x)).re) := by
    have hm := (hg j σ).1
    have hn := (ht.1 σ).memLp
    refine (L2.integrable_inner (𝕜 := ℂ) (hm.toLp _) (hn.toLp _)).re.congr ?_
    filter_upwards [hm.coeFn_toLp, hn.coeFn_toLp] with x hx hy
    rw [hx, hy]
    rfl
  rw [← integral_finsetSum _ fun j _ => hi j]
  simp_rw [← Complex.re_sum, ← sum_inner, hsum]
  rw [mul_assoc, ← integral_const_mul E]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [Complex.real_smul, Complex.mul_re]
  ring

end SlaterStationary

variable {N : ℝ} {Y : DensityMatrix ℂ N} {e : ℕ → ℝ}

theorem SlaterLaw.stationary_atom (L : SlaterLaw Y) (hv : InClosableClass ℝ v)
    (he : ∀ i, Y.occupation i ≠ 0 → IsFormEigenvector v (Y.orbital i) (e i))
    (k : ℕ) (hk : L.p k ≠ 0) :
    SlaterStationary.IsStationary v ((L.ensemble.vector k).wave (L.S k).card)
      (∑ b ∈ L.S k, e b.1) := by
  rw [L.vector_eq k hk, ← L.labels_sum k (fun b => e b.1)]
  simp only [SlaterFamily.vector, SlaterFamily.singleWave, dite_true]
  exact SlaterStationary.ofOccupied hv (L.labels k) (L.occupied k hk) he

/-- Realize the given stationary occupation law by normalized single-sector
waves. The stationarity and finite shifted sector value use the same labels. -/
theorem HasStationaryDeterminantMixture.realize (h : HasStationaryDeterminantMixture Y v)
    (hv : InClosableClass ℝ v) (s : ℝ) :
    ∃ (L : SlaterLaw Y) (ε : ℕ → ℝ), L.ensemble.HasMean N ∧
      (∀ ρ, Y.HasDensity ρ → L.ensemble.HasDensity ρ) ∧
      (∀ i, Y.occupation i ≠ 0 → IsFormEigenvector v (Y.orbital i) (ε i) ∧
        ε i ≤ 0 ∧ (Y.occupation i < 2 → ε i = 0)) ∧
      ∀ k, L.p k ≠ 0 →
        let ψ := (L.ensemble.vector k).wave (L.S k).card
        sectorNormSq ψ = 1 ∧ SlaterStationary.IsStationary v ψ (∑ b ∈ L.S k, ε b.1) ∧
        HasClosedNoninteractingSectorValue v s ψ (∑ b ∈ L.S k, (ε b.1 + s)) := by
  obtain ⟨S,p,ε,hn,ht,hc,hm,he⟩ := h.witness
  let L : SlaterLaw Y := ⟨S,p,hn,ht,hc,hm⟩
  refine ⟨L, ε, L.hasMean, fun _ => L.hasDensity, he, fun k hk => ?_⟩
  refine ⟨?_, L.stationary_atom hv (e := ε) (fun i hi => (he i hi).1) k hk, ?_⟩
  · rw [L.vector_eq k hk]
    simpa [SlaterFamily.vector, SlaterFamily.singleWave] using (L.family k hk).normalized
  · rw [L.vector_eq k hk, ← L.labels_sum k (fun b => ε b.1 + s)]
    simp only [SlaterFamily.vector, SlaterFamily.singleWave, dite_true]
    exact SlaterFamily.closedValue_ofOccupied (L.labels k) (L.occupied k hk)
      (e := ε) (fun i hi => (he i hi).1.1) hv s


namespace SlaterStationary

variable {n : ℕ}

/-- The slice representation needed to evaluate a sector value. The shift
contributes once for each particle, including for vectors of nonunit norm. -/
def HasSliceRepresentation (v : R3 → ℝ) (s : ℝ)
    (ψ : Spins (n+1) → Config (n+1) → ℂ) (E : ℝ) : Prop :=
  ∃ q : Fin (n+1) → Spins (n+1) → Config n → ℝ,
    (∀ j σ, Integrable (q j σ)) ∧
    (∀ j σ, ∀ᵐ z, HasClosedFormValue v (fun y => ψ σ (sectorSlotJoin j (y,z))) (q j σ z)) ∧
    E = (∑ j, ∑ σ, ∫ z, q j σ z) + (n+1 : ℕ) * s * sectorNormSq ψ

private lemma slice_memLp {f : Config (n+1) → ℂ} (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    ∀ᵐ z, MemLp (fun y => f (sectorSlotJoin j (y,z))) 2 volume := by
  have hm := (oneLeaves j).measurePreserving_join
  have h := (hf.comp_measurePreserving hm)
  have h' : MemLp (fun p : Config n × Config 1 => f ((oneLeaves j).join p.2 p.1))
      2 (volume.prod volume) := h.comp_measurePreserving Measure.measurePreserving_swap
  filter_upwards [(h'.integrable_norm_pow two_ne_zero).prod_right_ae,
    h'.aestronglyMeasurable.prodMk_left] with z h1 h2
  exact ((memLp_two_iff_integrable_sq_norm h2).2 h1).comp_measurePreserving
    oneConfig.measurePreserving

private lemma sector_polarization {ψ t : Spins n → Config n → ℂ}
    (hm : ∀ σ, MemLp (ψ σ) 2 volume) (ht : IsSectorTest t) :
    sectorNormSq (ψ + t) - sectorNormSq (ψ - t) =
      4 * ∑ σ, ∫ x, (inner ℂ (ψ σ x) (t σ x)).re := by
  unfold sectorNormSq
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp := ((hm σ).add (ht.1 σ).memLp).integrable_norm_pow two_ne_zero
  have hn := ((hm σ).sub (ht.1 σ).memLp).integrable_norm_pow two_ne_zero
  erw [← integral_sub hp hn, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  change _ - (_ - 2 * (inner ℂ (ψ σ x) (t σ x)).re + _) = _
  simp only [RCLike.re_to_complex]
  ring

/-- Transfer the integrated action to the sector polarization once the
two perturbed sector values have their slice representations. -/
theorem IsStationary.closed_test {ψ t : Spins (n+1) → Config (n+1) → ℂ} {E s : ℝ}
    (h : IsStationary v ψ E) (hv : InClosableClass ℝ v)
    (hm : ∀ σ, MemLp (ψ σ) 2 volume) (ht : IsSectorTest t)
    (hclosure : ∀ u : Spins (n+1) → Config (n+1) → ℂ, IsSectorTest u →
      ∃ a, HasClosedNoninteractingSectorValue v s (ψ + u) a ∧
        HasSliceRepresentation v s (ψ + u) a) :
    ∃ P M, HasClosedNoninteractingSectorValue v s (ψ + t) P ∧
      HasClosedNoninteractingSectorValue v s (ψ - t) M ∧
      P - M = 4 * (E + (n+1 : ℕ) * s) * ∑ σ, ∫ x, (inner ℂ (ψ σ x) (t σ x)).re := by
  have hn : IsSectorTest (-t) := by
    refine ⟨fun σ => ⟨(ht.1 σ).smooth.neg, (ht.1 σ).compact.neg⟩, fun π σ => ?_⟩
    filter_upwards [ht.2 π σ] with x hx
    simp [hx]
  obtain ⟨P,hP,p,hp,hpc,hpe⟩ := hclosure t ht
  have hminus := hclosure (-t) hn
  rw [← sub_eq_add_neg] at hminus
  obtain ⟨M,hM,m,hm',hmc,hme⟩ := hminus
  obtain ⟨D,hD,hd,hde⟩ := h.test ht
  refine ⟨P,M,hP,hM,?_⟩
  have hu := (inClosableClass_complex_iff_real v).mpr hv
  have he (j σ) : (∫ z, p j σ z) - (∫ z, m j σ z) = ∫ z, D j σ z := by
    rw [← integral_sub (hp j σ) (hm' j σ)]
    refine integral_congr_ae ?_
    filter_upwards [hpc j σ, hmc j σ, slice_memLp ((hm σ).add (ht.1 σ).memLp) j,
      slice_memLp ((hm σ).sub (ht.1 σ).memLp) j] with z hz hz' h1 h2
    obtain ⟨a,b,ha,hb,hab⟩ := hd j σ z
    exact (congrArg₂ (· - ·) (closedFormValue_unique_complex hu h1 hz ha)
      (closedFormValue_unique_complex hu h2 hz' hb)).trans hab
  have hsum : (∑ j, ∑ σ, ∫ z, p j σ z) - (∑ j, ∑ σ, ∫ z, m j σ z) =
      4 * E * ∑ σ, ∫ x, (inner ℂ (ψ σ x) (t σ x)).re := by
    simp_rw [← Finset.sum_sub_distrib, he]
    exact hde
  rw [hpe, hme]
  have hnorm := sector_polarization hm ht
  linear_combination hsum + ((n+1 : ℕ) : ℝ) * s * hnorm

end SlaterStationary
end MolecularGround.Fractional
