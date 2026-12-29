module

public import MolecularGround.Fractional.TrimerOneElectronBound

/-!
# Signed lower estimates for the two- and three-electron sectors

Inside the union of radius R balls, every pair has distance at most
D + 2R. If some electron is exterior, the one-body penalty instead pays
for every pair in either low sector. The cutoff error is shared by the
two sectors.
-/

open MeasureTheory
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D R C : ℝ} {g : EquilateralTrimer D} {n : ℕ}

lemma refined_penalized_shift (g : EquilateralTrimer D) (hR : 13 ≤ R) (hD : R < D) (hC : 0 ≤ C)
    (hcut : ∀ z : R3, ∃ θ : R3 → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ x, dist x z ≤ R/2 → θ x = 0) ∧ (∀ x, R ≤ dist x z → θ x = Real.pi/2) ∧
      ∀ x, ∑ a, (partialDeriv a θ x)^2 ≤ R⁻¹ ^ 2 * C) :
    ValidFormShift ℂ (penalizedPotential g R (1/(2*R))) (1/2 + 2/(D-R) + 3*(R⁻¹ ^ 2 * C/2)) := by
  have hv := penalized_locallyIntegrable g R (1/(2*R))
  have hcost : 0 ≤ 2/(D-R) := div_nonneg (by norm_num) (sub_nonneg.mpr hD.le)
  apply complex_shift hv
  intro f hf
  rw [← density_integral hv hf]
  rw [show (3 : ℝ) = ((Finset.univ : Finset (Fin 3)).card : ℝ) by simp]
  refine localize_sites hv (by positivity) (fun i => hcut (g.position i)) ?_ ?_
    Finset.univ hf (by simp)
  · intro i u hu hz
    refine (atomic_lower (g.position i) u hu).trans (integral_mono
      (density_integrable (atomic_locallyIntegrable _) hu _) (density_integrable hv hu _) ?_)
    intro x
    by_cases hx : R ≤ dist x (g.position i)
    · simp [localDensity,hz x hx]
    have hc := remote_attraction g hD i (lt_of_not_ge hx)
    have ho : x ∉ exterior g R := fun h => hx (h i)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [penalizedPotential, Set.indicator_of_notMem ho]
    linarith
  · intro u _ hz
    apply integral_nonneg
    intro x
    apply add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    by_cases hx : ∃ i, dist x (g.position i) ≤ R/2
    · obtain ⟨i,hi⟩ := hx
      simp [hz i x hi]
    push Not at hx
    exact mul_nonneg (by linarith [far_nuclei g hR hx]) (sq_nonneg _)

lemma near_distance (hD : 0 ≤ D) {x y : R3}
    (hx : x ∉ exterior g R) (hy : y ∉ exterior g R) : dist x y ≤ D + 2*R := by
  simp only [exterior, Set.mem_ofPred_eq, not_forall, not_le] at hx hy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have hij : dist (g.position i) (g.position j) ≤ D := by
    by_cases h : i = j
    · simpa [h] using hD
    exact (g.equilateral i j h).le
  linarith [dist_triangle x (g.position i) (g.position j),
    dist_triangle_right x y (g.position j)]

lemma low_pair_cost (g : EquilateralTrimer D) (hR : 0 < R) (hD : 0 ≤ D) {P : ℝ}
    (hP : P = ∑ j : Fin n, ∑ k : Fin n, if j < k then 1/(D + 2*R) else 0)
    (he : P ≤ 1/(2*R)) :
    ∀ᵐ x : Config n, P ≤
      (∑ j, (exterior g R).indicator (fun _ => 1/(2*R)) (pos x j)) +
      ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0 := by
  have hdist : ∀ᵐ x : Config n, ∀ j k, j ≠ k → pos x j ≠ pos x k := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
    by_cases h : j = k
    · exact ae_of_all _ fun _ h' => (h' h).elim
    filter_upwards [(isRelative_sub h).ae_ne 0] with x hx _
    rw [sub_zero] at hx
    exact sub_ne_zero.mp hx
  filter_upwards [hdist] with x hx
  have hp (j : Fin n) : 0 ≤ (exterior g R).indicator (fun _ => 1/(2*R)) (pos x j) :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  by_cases hout : ∃ j, pos x j ∈ exterior g R
  · obtain ⟨j,hj⟩ := hout
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split <;> positivity)
    exact he.trans ((Set.indicator_of_mem hj (fun _ => 1/(2*R))).symm.trans_le
      (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ j)))
  push Not at hout
  rw [hP]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ => hp j)
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_)
  split
  · rename_i hj
    exact one_div_le_one_div_of_le (dist_pos.mpr (hx j k hj.ne))
      (near_distance hD (hout j) (hout k))
  exact le_rfl

lemma low_sector_of_shift (hR : 0 < R) (hD : 0 ≤ D) {P s : ℝ}
    (hP : P = ∑ j : Fin (n+1), ∑ k : Fin (n+1), if j < k then 1/(D + 2*R) else 0)
    (he : P ≤ 1/(2*R)) (hs : ValidFormShift ℂ (penalizedPotential g R (1/(2*R))) s) :
    ((P - ((n+1 : ℕ) : ℝ)*s : ℝ) : EReal) ≤ groundEnergy g.molecule (n+1) := by
  refine groundEnergy_lower_of_oneBody (penalized_locallyIntegrable _ _ _) hs ?_
  filter_upwards [low_pair_cost g hR hD hP he] with x hx
  simp only [Molecule.coulombEnergy, penalizedPotential, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith

lemma low_sector_comparison (hR : 0 < R) (hD : 4*R ≤ D) {s : ℝ}
    (hs : ValidFormShift ℂ (penalizedPotential g R (1/(2*R))) s) :
    ((1/(D+2*R) - 2*s : ℝ) : EReal) ≤ groundEnergy g.molecule 2 ∧
    ((3/(D+2*R) - 3*s : ℝ) : EReal) ≤ groundEnergy g.molecule 3 := by
  have hd : 0 < D := by linarith
  have h2 : 1/(D+2*R) ≤ 1/(2*R) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : 3/(D+2*R) ≤ 1/(2*R) := by field_simp; linarith
  constructor
  · simpa using low_sector_of_shift (n := 1) hR hd.le
      (by change _ = ∑ j : Fin 2, ∑ k : Fin 2, if j < k then 1/(D + 2*R) else 0; norm_num [Fin.sum_univ_two]) h2 hs
  · simpa using low_sector_of_shift (n := 2) hR hd.le
      (by change _ = ∑ j : Fin 3, ∑ k : Fin 3, if j < k then 1/(D + 2*R) else 0; norm_num [Fin.sum_univ_three]; ring) h3 hs

lemma pair_reciprocal_lower {M : ℝ} (hM : 1 < M) (hD : 0 < D) :
    1/D - (2/(M-1))/D ≤ 1/(D + 2*(D/M)) := by
  have hm : 0 < M := by linarith
  have ht : 0 < M-1 := by linarith
  have hm' : 0 < M+2 := by linarith
  calc
    _ ≤ 1/D - (2/(M+2))/D := by
      gcongr
      linarith
    _ = _ := by field_simp; ring

theorem low_sector_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ g : EquilateralTrimer D,
      ((-1 - 3/D - ε/D : ℝ) : EReal) ≤ groundEnergy g.molecule 2 ∧
      ((-3/2 - 3/D - ε/D : ℝ) : EReal) ≤ groundEnergy g.molecule 3 := by
  obtain ⟨C,hC,hcut⟩ := exists_angles
  let M := 5 + 18/ε
  have hM : 4 < M := by unfold M; linarith [show 0 < 18/ε by positivity]
  have hm : 0 < M := by linarith
  have hm1 : 1 < M := by linarith
  refine ⟨13*M + C*M^3,by positivity,fun D hD g => ?_⟩
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hr : 13 ≤ D/M := (le_div_iff₀ hm).mpr (by linarith [show 0 ≤ C*M^3 by positivity])
  have h := error_le hm1 hC hd (show C*M^3 ≤ D by linarith)
  have hp := pair_reciprocal_lower hm1 hd
  have hsmall : 4 * (D/M) ≤ D := by field_simp; linarith
  have hc := low_sector_comparison (by positivity) hsmall
    (refined_penalized_shift g hr (div_lt_self hd hm1) hC (hcut (D/M) (by positivity)))
  have ht : 0 < M-1 := by linarith
  have hb : 18/(M-1) ≤ ε := by
    rw [div_le_iff₀ ht]
    unfold M
    field_simp
    linarith
  let L := 1 / (M-1) / D
  have he : 18 * L ≤ ε/D := by
    have := div_le_div_of_nonneg_right hb hd.le
    exact (show 18 * L = 18/(M-1)/D by unfold L; ring).trans_le this
  have hl : 0 < L := by unfold L; positivity
  rw [show 4/(M-1)/D = 4*L by unfold L; ring] at h
  rw [show 2/(M-1)/D = 2*L by unfold L; ring] at hp
  rw [show 2/D = 2*(1/D) by ring] at h
  rw [show 3/D = 3*(1/D) by ring]
  constructor
  · exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith only [hp,h,he,hl])) hc.1
  · refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hc.2
    rw [show 3/(D+2*(D/M)) = 3 * (1/(D+2*(D/M))) by ring]
    linarith only [hp,h,he]

/-- A single threshold for exposure, with only the upper estimates on
actual ground states still needed. -/
theorem energyBounds_of_low_upper :
    ∃ R : ℝ, 13 ≤ R ∧ ∃ D₀ : ℝ, 128 * R ≤ D₀ ∧
      ∀ D : ℝ, D₀ ≤ D → ∀ (g : EquilateralTrimer D)
        (neutral : State g.molecule 3) (ion : State g.molecule 2),
        neutral.IsGround → ion.IsGround →
        ion.energy ≤ -1 - 3/D + 1/(8*D) →
        neutral.energy ≤ -3/2 - 3/D + 1/(8*D) →
        TrimerEnergyBounds g neutral ion (1/(8*D)) (1/(16*R)) := by
  obtain ⟨R,hR,D₀,hD₀,hb⟩ := energyBounds_of_two_three
  obtain ⟨D₁,_,hl⟩ := low_sector_lower (ε := 1/8) (by norm_num)
  refine ⟨R,hR,max D₀ D₁,hD₀.trans (le_max_left _ _),fun D hD g neutral ion hn hi hu₂ hu₃ => ?_⟩
  obtain ⟨he,hf⟩ := max_le_iff.mp hD
  obtain ⟨h₂,h₃⟩ := hl D hf g
  rw [← hi.2,EReal.coe_le_coe_iff] at h₂
  rw [← hn.2,EReal.coe_le_coe_iff] at h₃
  rw [show 1/(8*D) = 1/8/D by ring] at hu₂ hu₃ ⊢
  rw [show 3/D = 3 * D⁻¹ by ring] at hu₂ hu₃ h₂ h₃
  have hh := hb D he g neutral ion
  rw [show 1/(8*D) = 1/8/D by ring] at hh
  apply hh <;> rw [abs_le] <;> constructor <;> linarith

end MolecularGround.Fractional.Trimer
