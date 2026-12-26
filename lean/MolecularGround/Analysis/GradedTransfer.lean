module

public import MolecularGround.Analysis.GradedEquation
public import MolecularGround.Analysis.Transfer

/-!
# From one ring of coefficients to another

The equations of a formal solution have coefficients in a field `K` with a derivation. A solution
with coefficients in one `K`-algebra gives a solution in every other one in which the equation of
the first order can be solved (`RayOperator.IsGradedSolution.transfer`).
-/

open MvPowerSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {ι K A A' : Type*} [Fintype ι] [Field K] [Algebra ℂ K] [CommRing A] [CommRing A']

/-! ### Series with coefficients in a subgroup -/

/-- All coefficients lie in `W`. -/
def HasCoeffs (W : AddSubgroup A) (F : MvPowerSeries ι A) : Prop := ∀ κ, coeff κ F ∈ W

namespace HasCoeffs

omit [Fintype ι]

variable {W : AddSubgroup A} {F G : MvPowerSeries ι A}

theorem add (hF : HasCoeffs W F) (hG : HasCoeffs W G) : HasCoeffs W (F + G) := fun κ => by
  rw [map_add]
  exact W.add_mem (hF κ) (hG κ)

theorem sub (hF : HasCoeffs W F) (hG : HasCoeffs W G) : HasCoeffs W (F - G) := fun κ => by
  rw [map_sub]
  exact W.sub_mem (hF κ) (hG κ)

theorem zero : HasCoeffs W (0 : MvPowerSeries ι A) := fun κ => by
  rw [map_zero]
  exact W.zero_mem

theorem sum {α : Type*} {s : Finset α} {F : α → MvPowerSeries ι A}
    (h : ∀ x ∈ s, HasCoeffs W (F x)) : HasCoeffs W (∑ x ∈ s, F x) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem pderiv (hF : HasCoeffs W F) (l : ι) : HasCoeffs W (MvPowerSeries.pderiv l F) := fun κ => by
  rw [coeff_pderiv, mul_natCast_add_one]
  exact W.nsmul_mem (hF _) _

theorem coeffMap {D : A →+ A} (hD : ∀ m ∈ W, D m ∈ W) (hF : HasCoeffs W F) :
    HasCoeffs W (MolecularGround.coeffMap D F) := fun κ => hD _ (hF κ)

omit [Algebra ℂ K] in
theorem map_mul {j : K →+* A} (hj : ∀ k, ∀ m ∈ W, j k * m ∈ W) (f : MvPowerSeries ι K)
    (hF : HasCoeffs W F) : HasCoeffs W (map j f * F) := fun κ => by
  classical
  rw [coeff_mul]
  exact W.sum_mem fun x _ => by
    rw [coeff_map]
    exact hj _ _ (hF _)

omit [Algebra ℂ K] in
/-- A solution of an equation of the first order has its coefficients in `W`, if `W` contains the
primitives. -/
theorem of_deriv {j : K →+* A} {D : A →+ A} (hj : ∀ k, ∀ m ∈ W, j k * m ∈ W)
    {θ : MvPowerSeries ι K} (hW : ∀ m, D m + j (constantCoeff θ) * m ∈ W → m ∈ W)
    (h : HasCoeffs W (MolecularGround.coeffMap D F + map j θ * F)) : HasCoeffs W F := fun κ => by
  classical
  induction hκ : κ.degree using Nat.strong_induction_on generalizing κ with
  | ind n ih =>
    refine hW _ ?_
    have h1 := h κ
    have h2 : (0, κ) ∈ Finset.HasAntidiagonal.antidiagonal κ :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add κ)
    rw [map_add, coeff_coeffMap, coeff_mul, ← Finset.add_sum_erase _ _ h2, ← add_assoc,
      coeff_map] at h1
    refine (W.add_mem_cancel_right (W.sum_mem fun x hx => ?_)).1 h1
    obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
    have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx2
    have h4 := congrArg Finsupp.degree h3
    rw [_root_.map_add] at h4
    have h5 : x.1.degree ≠ 0 := fun h => hx1 (by
      have h6 := (Finsupp.degree_eq_zero_iff _).1 h
      exact Prod.ext h6 (by rw [← h3, h6, zero_add]))
    rw [coeff_map]
    exact hj _ _ (ih x.2.degree (by omega) x.2 rfl)

end HasCoeffs

/-! ### The transfer -/

namespace RayOperator

variable {O : RayOperator ι K} {j : K →+* A} {j' : K →+* A'} {d : K → K} {D : A →+ A}
  {D' : A' →+ A'} {c₁ : MvPowerSeries ι K} {P S : expDecaying →ₗ[ℂ] expDecaying}
  {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι A} {W : AddSubgroup A}

omit [Algebra ℂ K] in
theorem hasCoeffs_space (hj : ∀ k, ∀ m ∈ W, j k * m ∈ W) (hD : ∀ m ∈ W, D m ∈ W) (a : ι)
    {F : MvPowerSeries ι A} (hF : HasCoeffs W F) : HasCoeffs W (O.space j D a F) :=
  (HasCoeffs.sum fun l _ => (hF.pderiv l).map_mul hj _).add ((hF.coeffMap hD).map_mul hj _)

theorem hasCoeffs_rest (hj : ∀ k, ∀ m ∈ W, j k * m ∈ W) (hD : ∀ m ∈ W, D m ∈ W) {n : ℤ}
    (hΦ : ∀ n' < n - 1, ∀ ψ, HasCoeffs W (Φ n' ψ)) (N : ℕ) (ψ : Module.Dual ℂ expDecaying) :
    HasCoeffs W (∑ p ∈ (Finset.Icc 1 N).erase 1,
      polyAct mulMap ((O.potential p).map (map j)) (Φ (n - p)) ψ -
        C (j (algebraMap ℂ K (1 / 2))) * ∑ a, O.space j D a (O.space j D a (Φ (n - 2) ψ))) := by
  refine (HasCoeffs.sum fun p hp => HasCoeffs.sum fun x _ => ?_).sub ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hp
    have h3 := (Finset.mem_Icc.1 h2).1
    rw [MvPolynomial.coeff_map]
    exact (hΦ _ (by omega) _).map_mul hj _
  · rw [← map_C]
    exact (HasCoeffs.sum fun a _ => hasCoeffs_space hj hD a (hasCoeffs_space hj hD a
      (hΦ _ (by omega) _))).map_mul hj _

/-- All coefficients of a solution lie in `W`, if `W` contains the primitives. -/
theorem IsGradedSolution.hasCoeffs (h : O.IsGradedSolution j D P S Φ)
    (hc : O.potential 1 = MvPolynomial.C c₁) (hPP : P ∘ₗ P = P) (hPS : P ∘ₗ S = 0)
    (hj : ∀ k, ∀ m ∈ W, j k * m ∈ W) (hD : ∀ m ∈ W, D m ∈ W)
    (hW : ∀ m, D m + j (constantCoeff (O.halfDiv + c₁)) * m ∈ W → m ∈ W) (n : ℤ)
    (ψ : Module.Dual ℂ expDecaying) : HasCoeffs W (Φ n ψ) := by
  have h1 : ∀ n : ℕ, ∀ ψ, HasCoeffs W (Φ n ψ) := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    have h2 : ∀ n' : ℤ, n' < n → ∀ ψ, HasCoeffs W (Φ n' ψ) := fun n' hn' ψ => by
      rcases lt_or_ge n' 0 with h3 | h3
      · rw [h.negative n' h3]
        exact HasCoeffs.zero
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h3
        exact ih m (by omega) ψ
    have h3 : ∀ ψ, HasCoeffs W (Φ n (ψ ∘ₗ P)) := fun ψ => by
      have h4 := h.equation (n + 1) (ψ ∘ₗ P)
      rw [LinearMap.comp_assoc, hPP, sub_self, zero_add, LinearMap.comp_assoc, LinearMap.comp_add,
        hPP, hPS, add_zero, source_split hc _ (by omega), Nat.cast_succ, add_sub_cancel_right] at h4
      refine HasCoeffs.of_deriv hj hW (D := D) (θ := O.halfDiv + c₁) ?_
      rw [eq_neg_of_add_eq_zero_left h4, ← zero_sub]
      exact HasCoeffs.zero.sub (hasCoeffs_rest hj hD (fun n' hn' => h2 n' (by omega)) _ _)
    intro ψ
    have h4 : Φ n ψ = Φ n (ψ ∘ₗ P) - O.source j D Φ n n (ψ ∘ₗ (P + S)) := by
      linear_combination h.equation n ψ
    rw [h4, ← source_eq h.negative (Nat.le_succ n), source_split hc _ (by omega)]
    exact (h3 ψ).sub ((((h2 _ (by omega) _).coeffMap hD).add ((h2 _ (by omega) _).map_mul hj _)).add
      (hasCoeffs_rest hj hD (fun n' hn' => h2 n' (by omega)) _ _))
  rcases lt_or_ge n 0 with h3 | h3
  · rw [h.negative n h3]
    exact HasCoeffs.zero
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h3
    exact h1 m ψ

/-- **The transfer.** Both algebras have a derivation over the one of `K`. In the second one the
equation of the first order has a solution for every right side, and `μ` and `μ'` solve the
homogeneous equation. -/
theorem IsGradedSolution.transfer (h : O.IsGradedSolution j D P S Φ)
    (hc : O.potential 1 = MvPolynomial.C c₁) (hPP : P ∘ₗ P = P) (hPS : P ∘ₗ S = 0)
    (hD : ∀ k m, D (j k * m) = j (d k) * m + j k * D m)
    (hD' : ∀ k m, D' (j' k * m) = j' (d k) * m + j' k * D' m)
    (hs : ∀ f, ∃ m, D' m + j' (constantCoeff (O.halfDiv + c₁)) * m = f) {μ : A} {μ' : A'}
    (hμ0 : μ ≠ 0) (hμ : D μ + j (constantCoeff (O.halfDiv + c₁)) * μ = 0)
    (hμ' : D' μ' + j' (constantCoeff (O.halfDiv + c₁)) * μ' = 0) :
    ∃ φ : A →+ A', (∀ k m, φ (j k * m) = j' k * φ m) ∧ φ μ = μ' ∧
      O.IsGradedSolution j' D' P S fun n ψ => coeffMap φ (Φ n ψ) := by
  let θ := constantCoeff (O.halfDiv + c₁)
  let _ : Module K A := Module.compHom A j
  let _ : Module K A' := Module.compHom A' j'
  obtain ⟨W, φ, -, hφμ, hW, hφ⟩ := exists_transfer d (D + AddMonoidHom.mulLeft (j θ))
    (D' + AddMonoidHom.mulLeft (j' θ)) (fun k m => by
      change D (j k * m) + j θ * (j k * m) = j (d k) * m + j k * (D m + j θ * m)
      rw [hD]; ring) (fun k m => by
      change D' (j' k * m) + j' θ * (j' k * m) = j' (d k) * m + j' k * (D' m + j' θ * m)
      rw [hD']; ring) hs hμ0 hμ hμ'
  have hj : ∀ k, ∀ m ∈ W.toAddSubgroup, j k * m ∈ W.toAddSubgroup := fun k m hm =>
    W.smul_mem k hm
  have hDW : ∀ m ∈ W.toAddSubgroup, D m ∈ W.toAddSubgroup := fun m hm => by
    have h1 := W.sub_mem ((hW m).1 hm) (W.smul_mem θ hm)
    have h2 : (D + AddMonoidHom.mulLeft (j θ)) m - θ • m = D m := add_sub_cancel_right _ (j θ * m)
    rwa [h2] at h1
  have hmem := h.hasCoeffs hc hPP hPS hj hDW fun m hm => (hW m).2 hm
  have hφj : ∀ k m, φ (j k * m) = j' k * φ m := φ.map_smul
  have hφD : ∀ m ∈ W, φ (D m) = D' (φ m) := fun m hm => by
    have h1 : φ (D m + j θ * m) = D' (φ m) + j' θ * φ m := hφ m hm
    rwa [map_add, hφj, add_right_cancel_iff] at h1
  -- the map respects the operators
  let Θ : MvPowerSeries ι A →+ MvPowerSeries ι A' := coeffMap (φ : A →+ A')
  have h1 : ∀ (f : MvPowerSeries ι K) F, Θ (map j f * F) = map j' f * Θ F := fun f F => by
    classical
    ext κ : 1
    rw [coeff_coeffMap, coeff_mul, map_sum, coeff_mul]
    exact Finset.sum_congr rfl fun x _ => by
      rw [coeff_map, coeff_map, coeff_coeffMap]
      exact hφj _ _
  have h2 : ∀ F, HasCoeffs W.toAddSubgroup F → Θ (coeffMap D F) = coeffMap D' (Θ F) :=
      fun F hF => by
    ext κ : 1
    exact hφD _ (hF κ)
  have h3 : ∀ a F, HasCoeffs W.toAddSubgroup F → Θ (O.space j D a F) = O.space j' D' a (Θ F) :=
    fun a F hF => by
      simp only [space, map_add, map_sum, h1, h2 F hF, Θ, pderiv_coeffMap]
  have h4 : ∀ N n ψ, Θ (O.source j D Φ N n ψ) =
      O.source j' D' (fun n ψ => Θ (Φ n ψ)) N n ψ := fun N n ψ => by
    have h5 : ∀ c F, Θ (C (j c) * F) = C (j' c) * Θ F := fun c F => by
      rw [← map_C, h1, map_C]
    simp only [source, map_add, map_sub, map_sum, h1, h2 _ (hmem _ _), h5,
      h3 _ _ (hasCoeffs_space hj hDW _ (hmem _ _)), h3 _ _ (hmem _ _),
      map_polyAct_map (B := mulMap) (f := Θ) (g := map j) (g' := map j') h1]
  refine ⟨φ, hφj, hφμ, fun n ψ ψ' => ?_, fun n c ψ => ?_, fun n hn ψ => ?_, fun n ψ => ?_,
    fun n => ?_⟩
  · change Θ _ = Θ _ + Θ _
    rw [h.add, map_add]
  · change Θ _ = _ * Θ _
    rw [h.smul, ← map_C, h1, map_C]
  · change Θ _ = 0
    rw [h.negative n hn, map_zero]
  · have h5 := congrArg Θ (h.equation n ψ)
    rwa [map_add, map_sub, h4, map_zero] at h5
  · change Θ _ = 0
    rw [h.origin, map_zero]

end RayOperator

end MolecularGround
