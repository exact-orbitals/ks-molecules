module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import MolecularGround.Fractional.NoninteractingFockForm
public import MolecularGround.Analysis.PartialDeriv

/-! Closure of nonnegative forms given by countably many bounded probes. -/

open Filter MeasureTheory Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

section Probes

variable {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  (A : ∀ i, H →L[ℝ] Y i) {u : ℕ → H} {x : H}

omit [∀ i, NormedSpace ℝ (Y i)] in
private theorem memℓp_two_of_summable_sq {z : ∀ i, Y i}
    (h : Summable fun i => ‖z i‖ ^ 2) : Memℓp z 2 :=
  (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 (by simpa using h)

omit [∀ i, NormedSpace ℝ (Y i)] in
private theorem lp_norm_sq_hasSum (z : lp Y 2) :
    HasSum (fun i => ‖z i‖ ^ 2) (‖z‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z

/-- Each finite partial sum passes to the physical limit, so a uniform
bound on the nonnegative probe energies survives convergence. -/
theorem probe_energy_bound_of_tendsto {y : H} {C : ℝ}
    (hu : Tendsto u atTop (𝓝 x))
    (hbound : ∀ᶠ k in atTop, ∃ e ≤ C, HasSum (fun i => ‖A i (y - u k)‖ ^ 2) e) :
    ∃ e ≤ C, HasSum (fun i => ‖A i (y - x)‖ ^ 2) e := by
  have hfin (S : Finset ι) : (∑ i ∈ S, ‖A i (y - x)‖ ^ 2) ≤ C := by
    have hlim : Tendsto (fun k => ∑ i ∈ S, ‖A i (y - u k)‖ ^ 2) atTop
        (𝓝 (∑ i ∈ S, ‖A i (y - x)‖ ^ 2)) :=
      tendsto_finsetSum S fun i _ => ((A i).continuous.tendsto (y - x) |>.comp
        (tendsto_const_nhds.sub hu)).norm.pow 2
    refine le_of_tendsto hlim (hbound.mono fun k hk => ?_)
    obtain ⟨e, he, hsum⟩ := hk
    exact (hsum.summable.sum_le_tsum S fun _ _ => sq_nonneg _).trans
      (hsum.tsum_eq.le.trans he)
  have hn (i : ι) : 0 ≤ ‖A i (y - x)‖ ^ 2 := sq_nonneg _
  have hsum := summable_of_sum_le hn hfin
  exact ⟨_, hsum.tsum_le_of_sum_le hfin, hsum.hasSum⟩

/-- Physically convergent, form-Cauchy sequences converge in probe norm.
Their form energies converge to the sum of squared probes of the limit. -/
theorem probe_energy_tendsto {E : ℕ → ℝ} {D : ℕ × ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x))
    (hE : ∀ k, HasSum (fun i => ‖A i (u k)‖ ^ 2) (E k))
    (hD : ∀ p, HasSum (fun i => ‖A i (u p.1 - u p.2)‖ ^ 2) (D p))
    (hC : Tendsto D atTop (𝓝 0)) :
    ∃ e, HasSum (fun i => ‖A i x‖ ^ 2) e ∧ Tendsto E atTop (𝓝 e) := by
  have htail (C : ℝ) (hC₀ : 0 < C) :
      ∀ᶠ k in atTop, ∃ e ≤ C, HasSum (fun i => ‖A i (u k - x)‖ ^ 2) e := by
    obtain ⟨M, hM⟩ := eventually_atTop_prod_self.1 (hC.eventually (Iio_mem_nhds hC₀))
    refine eventually_atTop.2 ⟨M, fun k hk => probe_energy_bound_of_tendsto A hu ?_⟩
    exact eventually_atTop.2 ⟨M, fun l hl => ⟨D (k, l), (hM k l hk hl).le, hD (k, l)⟩⟩
  let v (k : ℕ) : lp Y 2 := ⟨_, memℓp_two_of_summable_sq (hE k).summable⟩
  obtain ⟨k, e, _, hd⟩ := (htail 1 one_pos).exists
  let d : lp Y 2 := ⟨_, memℓp_two_of_summable_sq hd.summable⟩
  let z := v k - d
  have hz (i : ι) : z i = A i x := by
    change A i (u k) - A i (u k - x) = A i x
    rw [map_sub, sub_sub_cancel]
  have hZ : HasSum (fun i => ‖A i x‖ ^ 2) (‖z‖ ^ 2) :=
    (lp_norm_sq_hasSum z).congr_fun fun i => by rw [hz]
  have hnorm (k : ℕ) : ‖v k‖ ^ 2 = E k := (lp_norm_sq_hasSum (v k)).unique (hE k)
  have hv : Tendsto v atTop (𝓝 z) := by
    apply Metric.tendsto_atTop.2
    intro δ hδ
    obtain ⟨M, hM⟩ := eventually_atTop.1 (htail (δ ^ 2 / 2) (by positivity))
    refine ⟨M, fun k hk => ?_⟩
    obtain ⟨t, ht, hsum⟩ := hM k hk
    have hd : ‖v k - z‖ ^ 2 = t := by
      refine ((lp_norm_sq_hasSum (v k - z)).congr_fun fun i => ?_).unique hsum
      change ‖A i (u k - x)‖ ^ 2 = ‖A i (u k) - z i‖ ^ 2
      rw [hz, map_sub]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le
      (hd.trans_lt (ht.trans_lt (by nlinarith [sq_pos_of_pos hδ])))
  exact ⟨_, hZ, by simpa only [hnorm] using hv.norm.pow 2⟩

/-- The probe form is closable. -/
theorem probe_energy_tendsto_zero {E : ℕ → ℝ} {D : ℕ × ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 (0 : H)))
    (hE : ∀ k, HasSum (fun i => ‖A i (u k)‖ ^ 2) (E k))
    (hD : ∀ p, HasSum (fun i => ‖A i (u p.1 - u p.2)‖ ^ 2) (D p))
    (hC : Tendsto D atTop (𝓝 0)) :
    Tendsto E atTop (𝓝 0) := by
  obtain ⟨e, he, hlim⟩ := probe_energy_tendsto A hu hE hD hC
  have he' : HasSum (fun _ : ι => (0 : ℝ)) e := by
    simpa only [map_zero, norm_zero, zero_pow two_ne_zero] using he
  rwa [he'.unique hasSum_zero] at hlim

/-- The finite value of the closed form is the probe energy of its physical
limit. -/
theorem hasSum_probes_of_closedValue {E : ℕ → ℝ} {D : ℕ × ℕ → ℝ} {e : ℝ}
    (hu : Tendsto u atTop (𝓝 x))
    (hE : ∀ k, HasSum (fun i => ‖A i (u k)‖ ^ 2) (E k))
    (hD : ∀ p, HasSum (fun i => ‖A i (u p.1 - u p.2)‖ ^ 2) (D p))
    (hC : Tendsto D atTop (𝓝 0)) (he : Tendsto E atTop (𝓝 e)) :
    HasSum (fun i => ‖A i x‖ ^ 2) e := by
  obtain ⟨e', he', hlim⟩ := probe_energy_tendsto A hu hE hD hC
  exact (tendsto_nhds_unique hlim he) ▸ he'

end Probes


/-- A nonnegative real energy given as an extended sum of squared probes
also gives the corresponding convergent real series. -/
theorem hasSum_sq_of_ennreal_mass_eq {ι : Type*} {a : ι → ℝ} {e : ℝ}
    (he : 0 ≤ e) (ha : ∀ i, 0 ≤ a i)
    (h : (∑' i, ENNReal.ofReal (a i)) = ENNReal.ofReal e) : HasSum a e := by
  have ht := ENNReal.hasSum_toReal (h ▸ ENNReal.ofReal_ne_top :
    (∑' i, ENNReal.ofReal (a i)) ≠ ⊤)
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), h, ENNReal.toReal_ofReal he] at ht
  simpa only [ENNReal.toReal_ofReal (ha _)] using ht

/-- The physical sector space, with one square-integrable vector per spin
configuration. -/
abbrev ProbeSectorL2 (n : ℕ) := Spins n → Lp ℂ 2 (volume : Measure (Config n))

def sectorProbeEmbedding {n : ℕ} (ψ : Spins n → Config n → ℂ)
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) : ProbeSectorL2 n :=
  fun σ => (hψ σ).toLp (ψ σ)

private theorem isSectorTest_sub {n : ℕ} {f g : Spins n → Config n → ℂ}
    (hf : IsSectorTest f) (hg : IsSectorTest g) : IsSectorTest (f - g) := by
  refine ⟨fun σ => ⟨(hf.1 σ).smooth.sub (hg.1 σ).smooth,
    (hf.1 σ).compact.sub (hg.1 σ).compact⟩, fun π σ => ?_⟩
  filter_upwards [hf.2 π σ, hg.2 π σ] with x hx hy
  simp only [Pi.sub_apply, hx, hy, mul_sub]

private theorem sectorProbeEmbedding_sub {n : ℕ} {f g : Spins n → Config n → ℂ}
    (hf : ∀ σ, MemLp (f σ) 2 volume) (hg : ∀ σ, MemLp (g σ) 2 volume) :
    sectorProbeEmbedding (f - g) (fun σ => (hf σ).sub (hg σ)) =
      sectorProbeEmbedding f hf - sectorProbeEmbedding g hg := by
  funext σ
  exact MemLp.toLp_sub (hf σ) (hg σ)

variable {n : ℕ} {v : R3 → ℝ} {s : ℝ} {ψ : Spins n → Config n → ℂ}
  {ι : Type*} {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  (A : ∀ i, ProbeSectorL2 n →L[ℝ] Y i)

private theorem sectorProbes_tendsto
    {u : ℕ → Spins n → Config n → ℂ} (hu : ∀ k, IsSectorTest (u k))
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume)
    (hphys : ∀ σ, Tendsto (fun k => eLpNorm (u k σ - ψ σ) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => sectorProbeEmbedding (u k) (fun σ => ((hu k).1 σ).memLp)) atTop
      (𝓝 (sectorProbeEmbedding ψ hψ)) := by
  refine tendsto_pi_nhds.2 fun σ => ?_
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => u k σ)
    (fun k => ((hu k).1 σ).memLp) (ψ σ) (hψ σ)).2 (hphys σ)

private theorem sectorCore_sub_hasSum_probes
    (hcore : ∀ f : Spins n → Config n → ℂ, ∀ hf : IsSectorTest f,
      HasSum (fun i => ‖A i (sectorProbeEmbedding f fun σ => (hf.1 σ).memLp)‖ ^ 2)
        (noninteractingSectorCore v s f))
    {f g : Spins n → Config n → ℂ} (hf : IsSectorTest f) (hg : IsSectorTest g) :
    HasSum (fun i => ‖A i (sectorProbeEmbedding f (fun σ => (hf.1 σ).memLp) -
      sectorProbeEmbedding g (fun σ => (hg.1 σ).memLp))‖ ^ 2) (noninteractingSectorCore v s (f - g)) := by
  rw [← sectorProbeEmbedding_sub (fun σ => (hf.1 σ).memLp) (fun σ => (hg.1 σ).memLp)]
  exact hcore _ (isSectorTest_sub hf hg)

/-- An exact core probe expansion makes the sector core closable in the
spin-summed physical `L²` space. -/
theorem noninteractingSectorCore_closable_of_probeExpansion
    (hcore : ∀ f : Spins n → Config n → ℂ, ∀ hf : IsSectorTest f,
      HasSum (fun i => ‖A i (sectorProbeEmbedding f fun σ => (hf.1 σ).memLp)‖ ^ 2)
        (noninteractingSectorCore v s f))
    {u : ℕ → Spins n → Config n → ℂ} (hu : ∀ k, IsSectorTest (u k))
    (hphys : ∀ σ, Tendsto (fun k => eLpNorm (u k σ) 2 volume) atTop (𝓝 0))
    (hC : Tendsto (fun kl : ℕ × ℕ => noninteractingSectorCore v s (u kl.1 - u kl.2)) atTop (𝓝 0)) :
    Tendsto (fun k => noninteractingSectorCore v s (u k)) atTop (𝓝 0) := by
  have hz : sectorProbeEmbedding (0 : Spins n → Config n → ℂ) (fun _ => MemLp.zero) = 0 := by
    funext σ
    exact MemLp.toLp_zero _
  have hlim := sectorProbes_tendsto (ψ := (0 : Spins n → Config n → ℂ)) hu
    (fun _ => MemLp.zero) (by simpa only [Pi.zero_apply, sub_zero] using hphys)
  rw [hz] at hlim
  exact probe_energy_tendsto_zero A hlim (fun k => hcore (u k) (hu k))
    (fun p => sectorCore_sub_hasSum_probes A hcore (hu p.1) (hu p.2)) hC

/-- An exact probe expansion on the sector core identifies every finite
closed sector value with the probes of its physical wave. -/
theorem HasClosedNoninteractingSectorValue.hasSum_probes {e : ℝ}
    (he : HasClosedNoninteractingSectorValue v s ψ e)
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume)
    (hcore : ∀ f : Spins n → Config n → ℂ, ∀ hf : IsSectorTest f,
      HasSum (fun i => ‖A i (sectorProbeEmbedding f fun σ => (hf.1 σ).memLp)‖ ^ 2)
        (noninteractingSectorCore v s f)) :
    HasSum (fun i => ‖A i (sectorProbeEmbedding ψ hψ)‖ ^ 2) e := by
  obtain ⟨u, hu, hC, hphys, hE⟩ := he
  exact hasSum_probes_of_closedValue A (sectorProbes_tendsto hu hψ hphys)
    (fun k => hcore (u k) (hu k))
    (fun p => sectorCore_sub_hasSum_probes A hcore (hu p.1) (hu p.2)) hC hE

/-- Under an exact core probe expansion, two finite closed sector values of
the same physical wave are equal. -/
theorem HasClosedNoninteractingSectorValue.unique_of_probeExpansion {a b : ℝ}
    (ha : HasClosedNoninteractingSectorValue v s ψ a) (hb : HasClosedNoninteractingSectorValue v s ψ b)
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume)
    (hcore : ∀ f : Spins n → Config n → ℂ, ∀ hf : IsSectorTest f,
      HasSum (fun i => ‖A i (sectorProbeEmbedding f fun σ => (hf.1 σ).memLp)‖ ^ 2)
        (noninteractingSectorCore v s f)) :
    a = b :=
  (ha.hasSum_probes A hψ hcore).unique (hb.hasSum_probes A hψ hcore)

end MolecularGround.Fractional
