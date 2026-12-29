module

public import MolecularGround.Fractional.TrimerTrialSpeedLimit

/-! Uniform upper comparison from scalar hydrogenic density estimates.
Only the neutral member requires a relative limit in a bridge window. -/

open MeasureTheory Filter Topology Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D : ℝ} (g : EquilateralTrimer D)

def hydrogenSum (x : R3) : ℝ :=
  π⁻¹ * ∑ j, exp (-2*dist x (g.position j))

theorem hydrogenSum_pos (x : R3) : 0 < hydrogenSum g x :=
  mul_pos (inv_pos.mpr pi_pos) (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)

theorem hydrogenSum_bound {x : R3} {i : Fin 3}
    (h : ∀ j, dist x (g.position i) ≤ dist x (g.position j)) :
    hydrogenSum g x ≤ (π⁻¹*3) * exp (-2*dist x (g.position i)) := by
  rw [hydrogenSum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr pi_pos).le
  calc
    _ ≤ ∑ _ : Fin 3, exp (-2*dist x (g.position i)) :=
      Finset.sum_le_sum fun j _ => exp_le_exp.mpr (by linarith [h j])
    _ = _ := by simp

theorem hydrogenSum_chart {D : ℕ → ℝ} (g : ∀ n, EquilateralTrimer (D n))
    (hD : Tendsto D atTop atTop) (i : Fin 3) (z : BridgePlane) :
    Tendsto (fun n => exp (D n) * hydrogenSum (g n) (chartAt (g n) i z)) atTop
      (𝓝 (π⁻¹ * exp (-2*‖z.1‖^2) * (2*cosh (2*z.2)))) := by
  let p := Equiv.swap (0:Fin 3) i
  let r (n : ℕ) (j : Fin 3) := dist (chartAt (g n) i z) ((g n).position (p j))
  have h₀ : Tendsto (fun n => exp (-2*(r n 0 - D n/2))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((Midpoint.zero_shift (fun n => pairLabels (g n) i) z hD).const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))
  have h₁ : Tendsto (fun n => exp (-2*(r n 1 - D n/2))) atTop (𝓝 (exp (-2*(z.2+‖z.1‖^2)))) :=
    ((Midpoint.one_shift (fun n => pairLabels (g n) i) z hD).const_mul (-2)).rexp
  have h₂ : Tendsto (fun n => exp (-2*(r n 2 - D n/2))) atTop (𝓝 (exp (-2*(-z.2+‖z.1‖^2)))) :=
    ((Midpoint.two_shift (fun n => pairLabels (g n) i) z hD).const_mul (-2)).rexp
  have ht := ((h₀.add h₁).add h₂).const_mul π⁻¹
  have he : π⁻¹ * (0 + exp (-2*(z.2+‖z.1‖^2)) + exp (-2*(-z.2+‖z.1‖^2))) =
      π⁻¹ * exp (-2*‖z.1‖^2) * (2*cosh (2*z.2)) := by
    rw [cosh_eq,mul_add (-2:ℝ),mul_add (-2:ℝ),exp_add,exp_add,
      neg_mul (2:ℝ) z.2,neg_mul_neg]
    ring
  rw [he] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hs : ∑ j, exp (-2*r n j) = ∑ j, exp (-2*dist (chartAt (g n) i z) ((g n).position j)) :=
    Equiv.sum_comp p (fun j => exp (-2*dist (chartAt (g n) i z) ((g n).position j)))
  have hx (j) : exp (-2*(r n j - D n/2)) = exp (D n) * exp (-2*r n j) := by
    rw [← exp_add];congr 1;ring
  dsimp only
  rw [hydrogenSum,← hs,Fin.sum_univ_three,hx,hx,hx]
  ring

/-- A common amplitude bound throughout the intermediate region. -/
def PhysicalPair.bridgeBound (P : PhysicalPair g) (C : ℝ) : Prop :=
  ∀ᵐ x, x ∈ bridgeRegion g →
    contactSectorVectorDensity P.neutral x ≤ C * hydrogenSum g x ∧
    contactSectorVectorDensity P.ion x ≤ C * hydrogenSum g x

variable {g}

lemma PhysicalPair.bridgeBound.mixed {P : PhysicalPair g} {C t : ℝ}
    (hb : P.bridgeBound g C) (hc : 0 ≤ C) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    BridgeDensityBound g (P.density t) (C*(π⁻¹*3)) := by
  filter_upwards [hb] with x hx hx' i hi
  obtain ⟨hn,hu⟩ := hx hx'
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hydrogenSum_bound g hi) hc)
  unfold PhysicalPair.density
  linarith [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left hu ht]

theorem physical_charts {D : ℕ → ℝ} (g : ∀ n, EquilateralTrimer (D n))
    (P : ∀ n, PhysicalPair (g n)) (t : ℕ → ℝ)
    (hd : Tendsto D atTop atTop) (ht : Tendsto t atTop (𝓝 0))
    (ht₀ : ∀ n, 0 ≤ t n) (ht₁ : ∀ n, t n ≤ 1)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, (P n).bridgeBound (g n) C)
    (hN : ∀ i, ∀ᵐ z : BridgePlane, Tendsto (fun n =>
      contactSectorVectorDensity (P n).neutral (chartAt (g n) i z) /
        hydrogenSum (g n) (chartAt (g n) i z)) atTop (𝓝 1)) :
    HasBridgeCharts g (fun n => (P n).density (t n)) := by
  obtain ⟨C,hc,hb⟩ := hb
  refine charts_of_density _ _ hd (fun n => (P n).integrable _) (fun n =>
    (P n).nonneg (ht₀ n) (ht₁ n))
    ⟨C*(π⁻¹*3),by positivity,hb.mono fun n h => h.mixed hc (ht₀ n) (ht₁ n)⟩ ?_
  intro i
  have he : ∀ᵐ z : BridgePlane, ∀ n, 0 < D n → (P n).bridgeBound (g n) C →
      chartAt (g n) i z ∈ bridgeRegion (g n) →
      contactSectorVectorDensity (P n).ion (chartAt (g n) i z) ≤
        C * hydrogenSum (g n) (chartAt (g n) i z) := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : 0 < D n ∧ (P n).bridgeBound (g n) C
    · filter_upwards [(pairChart_quasi (pairLabels (g n) i) hn.1).ae hn.2] with z hz _ _ hx
      exact (hz hx).2
    exact ae_of_all _ fun _ h₁ h₂ => (hn ⟨h₁,h₂⟩).elim
  filter_upwards [hN i,he] with z hz he'
  let x n := chartAt (g n) i z
  have hIon : Tendsto (fun n => t n * (contactSectorVectorDensity (P n).ion (x n) /
      hydrogenSum (g n) (x n))) atTop (𝓝 0) := by
    have hm := ht.mul_const C
    rw [zero_mul] at hm
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (ht₀ n)
      (div_nonneg (contactSectorVectorDensity_nonneg _ _) (hydrogenSum_pos _ _).le)) ?_ hm
    filter_upwards [hb,hd.eventually (eventually_gt_atTop 0),
      hd.eventually (eventually_activeCell i z)] with n hn hD ha
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hydrogenSum_pos _ _)).mpr
      (he' n hD hn (ha (g n)).1)) (ht₀ n)
  have hh := (hydrogenSum_chart g hd i z).mul (((ht.const_sub 1).mul hz).add hIon)
  rw [sub_zero,mul_one,add_zero,mul_one] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [PhysicalPair.density,x]
  have hpos := hydrogenSum_pos (g n) (chartAt (g n) i z)
  field_simp


/-- Jointly uniform upper bound, without any estimate of the ionic
relative error. The ground members need not be chosen continuously. -/
theorem uniform_physical_trial_upper
    (hB : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D)
      (P : PhysicalPair g), P.bridgeBound g C)
    (hN : ∀ (D : ℕ → ℝ) (g : ∀ n, EquilateralTrimer (D n))
      (P : ∀ n, PhysicalPair (g n)), Tendsto D atTop atTop →
      ∀ i, ∀ᵐ z : BridgePlane, Tendsto (fun n =>
        contactSectorVectorDensity (P n).neutral (chartAt (g n) i z) /
          hydrogenSum (g n) (chartAt (g n) i z)) atTop (𝓝 1)) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D)
      (P : PhysicalPair g) (t : ℝ), 0 ≤ t → t ≤ t₀ →
      bridgeTrialCost g (P.density t) ≤ 4657/1000 * bridgeScale D := by
  obtain ⟨C,hc,hb⟩ := hB
  refine uniform_trial_of_charts fun D g P t hD ht ht₀ ht₁ =>
    physical_charts g P t hD ht ht₀ ht₁ ⟨C,hc,?_⟩ (hN D g P hD)
  filter_upwards [hD.eventually hb] with n hn
  exact hn _ _

end MolecularGround.Fractional.Trimer
