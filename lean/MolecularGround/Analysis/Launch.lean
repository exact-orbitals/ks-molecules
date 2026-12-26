module

public import MolecularGround.Analysis.LevelSolutions
public import MolecularGround.Analysis.SimpleRoots

/-!
# The level series of a good direction

For a good direction and all rotations about one axis the formal solutions are level series with the
same operators, at the numbers `t` of one circle. All but countably many `t` belong to series in `t`
(`exists_countable`), and so does one small rotation (`IsSolutionFamily.exists_levelSolutions`).
-/

open Filter Topology MvPowerSeries TopologicalSpace LaurentSeries
open scoped ContDiff Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {k d : ℕ} {e : ℝ} {U : Opens (Config k)} {X₀ : Config k}
  {w : OrthonormalBasis (Fin d) ℝ (Config k)} {κ : Config k → ℝ} {R : Rays (Fin d)}

/-- The inverse square roots of finitely many series. -/
theorem finite_inverse_roots {ι σ : Type*} [Finite ι] {K : Type*} [Field K]
    (q : ι → MvPowerSeries σ K) :
    {χ : ι → MvPowerSeries σ K | ∀ p, χ p ^ 2 * q p = 1}.Finite := by
  refine Set.Finite.subset (Set.Finite.pi' (t := fun p => {x | x ^ 2 * q p = 1}) fun p => ?_)
    fun χ hχ => hχ
  by_cases h : ∃ x, x ^ 2 * q p = 1
  · obtain ⟨x, hx⟩ := h
    refine (Set.toFinite {x, -x}).subset fun y (hy : y ^ 2 * q p = 1) => ?_
    have h1 : (y - x) * (y + x) = 0 := by
      linear_combination (y ^ 2 - x ^ 2) * -hy + y ^ 2 * (hy - hx)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (sub_eq_zero.1 h2)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · exact Set.Finite.subset Set.finite_empty fun x hx => h ⟨x, hx⟩

/-- **Almost all rotations belong to series in `t`.** -/
theorem exists_countable (hX₀ : X₀ ∈ U) (hκ : ContDiffOn ℝ ∞ κ U)
    (hκ' : R.κ = taylorAt w X₀ (smoothOf U κ)) (hV : R.V = coordSeries U X₀ w) {D : ℝ}
    (hrate : R.rate = D) {i₀ : Fin k} (hgood : IsGoodPoint (pos X₀) (pos (∇ κ X₀)) i₀)
    {b b' : OrthonormalBasis (Fin 3) ℝ R3} {α β ρ : ℝ} (hα : α ≠ 0) (hρ : ρ ≠ 0)
    (hv : pos X₀ i₀ = α • b 1) (hg : pos (∇ κ X₀) i₀ = β • b 1 + ρ • b 0) {s : ℝ}
    (hs : s ^ 2 = 1) (hO : OneElectronLevels) (hR : ReducedInverse) (he : e < 0)
    {P S : expDecaying →ₗ[ℂ] expDecaying} (hP : IsReducedPair mol e P S) :
    ∃ Z : Set ℂ, Z.Countable ∧ ∀ (t : ℂˣ) (M : Matrix (Fin 3) (Fin 3) ℂ), (t : ℂ) ∉ Z →
      M = Rays.tMatrix (turnMatrix b b' s (α * (s * Complex.I))⁻¹) t → M.transpose * M = 1 →
      ∀ (χ : Fin k × Fin k → MvPowerSeries (Fin d) ℂ) (γ : ℂ) (A : expDecaying) (g : _),
      (∀ q, χ q ^ 2 *
        ∑ j, R.coord (Rays.pairCoord (fun i => Rays.matCoord M (tagCoord w i)) q j) ^ 2 = 1) →
      IsPointSolution P S (tagPoly mol (fun i => χ (i, i)) (fun i j => χ (i, j))
        fun i j => R.coord (Rays.matCoord M (tagCoord w i) j)) (C R.rate * R.r⁻¹) R.V R.κ γ A g →
      A ≠ 0 → ∀ J : ℕ, ∃ (L : ℕ → LevelOperator d) (F : ℕ → LevelSeries d) (c : ℂ),
        c ≠ 0 ∧ IsLevelOperator L ∧
        IsRootOperator mol (fun a => b' 0 a + s * b' 1 a * Complex.I) c (L 1) ∧
        IsLevelSolution mol L e e J F ∧ {r | F 0 r 0 0 0 ≠ 0}.Finite ∧
        ∑ᶠ r : ℤ, (t : ℂ) ^ r • F 0 r 0 0 0 = A.1 := by
  obtain ⟨z, hz, hW, hdet, hN, hdir⟩ := exists_isSimpleRoot hX₀ hκ hκ' hV hrate hgood hα hρ hv hg hs
  let R' := R.withPoint z hz
  let W := tagCoord w
  let B := turnMatrix b b' s (α * (s * Complex.I))⁻¹
  have hs0 : (s : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 fun h => by simp [h] at hs) Complex.I_ne_zero
  have hs' : (s : ℂ) * s = 1 := by exact_mod_cast (pow_two s).symm.trans hs
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα
  have hcoeff : ∀ r j, constantCoeff (R'.coordAt (Rays.matCoord (B r) (W i₀) j) (0 : ℂ)) =
      ρ * ∑ i, B r j i * rootVector b s i := fun r j => by
    rw [Rays.coordAt_matCoord, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, constantCoeff_C, hN]
    exact mul_left_comm _ _ _
  have hB : ∀ r ∈ Finset.Icc (-1 : ℤ) 0, ∀ j,
      constantCoeff (R'.coordAt (Rays.matCoord (B r) (W i₀) j) (0 : ℂ)) = 0 := fun r hr j => by
    obtain rfl | rfl : r = -1 ∨ r = 0 := by
      have := Finset.mem_Icc.1 hr
      omega
    · have h : ∀ i, B (-1) j i * rootVector b s i = (α * (s * Complex.I))⁻¹ / 2 *
          rootVector b' (-s) j * (rootVector b s i * rootVector b s i) := fun i => mul_assoc _ _ _
      simp only [hcoeff, h, ← Finset.mul_sum, sum_rootVector_mul_rootVector]
      rw [hs', sub_self, mul_zero, mul_zero]
    · have h : ∀ i, B 0 j i * rootVector b s i = b' 2 j * (rootVector b s i * b 2 i) :=
        fun i => (mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _))
      simp only [hcoeff, h, ← Finset.mul_sum, sum_rootVector_mul]
      simp
  have hB1 : ∀ j, constantCoeff (R'.coordAt (Rays.matCoord (B 1) (W i₀) j) (0 : ℂ)) =
      ρ * α * (s * Complex.I) * rootVector b' s j := fun j => by
    have h : ∀ i, B 1 j i * rootVector b s i = (α * (s * Complex.I))⁻¹⁻¹ / 2 *
        rootVector b' s j * (rootVector b s i * rootVector b (-s) i) := fun i =>
      (mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _))
    simp only [hcoeff, h, ← Finset.mul_sum, sum_rootVector_mul_rootVector, inv_inv]
    push_cast
    linear_combination ρ * α * (s * Complex.I) / 2 * rootVector b' s j * hs'
  let 𝒳 := {χ : Fin k × Fin k → MvPowerSeries (Fin d) ℂ⸨X⸩ |
    ∀ p, χ p ^ 2 * R'.sqAt (Rays.pairCoord W p) rootParam = 1}
  have h𝒳 : 𝒳.Finite := finite_inverse_roots _
  have hbound : ∀ χ : 𝒳, (R'.rootLevel mol B W χ.1).IsBounded (RayOperator.rootSupport d) :=
    fun χ => hW.isBounded χ.2 hB mol hdet
  choose Z hZ0 hZ using fun (χ : 𝒳) (J : ℕ) => exists_isLevelSolution hR he hO hP
    (L := (R'.rootLevel mol B W χ.1).toOperator J) (hbound χ).isLevelOperator (hbound χ).growth J
  have : Finite 𝒳 := h𝒳
  refine ⟨⋃ χ : 𝒳, ⋃ J : ℕ, (Z χ J : Set ℂ), Set.countable_iUnion fun χ => Set.countable_iUnion
    fun J => (Z χ J).countable_toSet, fun t M ht hM hT χ γ A g hχ hA hA0 J => ?_⟩
  subst hM
  have hsq : ∀ {Q : Type} [CommRing Q] [Algebra ℂ Q] (q : Fin k × Fin k) (x : Q),
      R'.sqAt (Rays.pairCoord (fun i => Rays.matCoord (Rays.tMatrix B t) (W i)) q) x =
        R'.sqAt (Rays.pairCoord W q) x := fun q x => by
    rw [Rays.pairCoord_matCoord, Rays.sqAt_matCoord _ hT]
  obtain ⟨χ', hχ', Φ, hΦ, hval⟩ := IsPointSolution.exists_rootSolution (R := R')
    (W := fun i => Rays.matCoord (Rays.tMatrix B t) (W i)) hA hχ (LinearMap.ext hP.idem)
    (LinearMap.ext hP.projection_inverse) hA0 hdet fun q => by
      rw [Rays.sqPoly, hsq]
      exact hW.not_dvd_sqPoly q
  have hχ₁ : χ' ∈ 𝒳 := fun q => by
    rw [← hsq q rootParam]
    exact hχ' q
  obtain ⟨F, hF, hF0, hFv⟩ := hW.exists_isValueSolution hχ₁ hB mol hdet t hP hΦ
  obtain ⟨F', h1, h2, h3⟩ := hZ ⟨χ', hχ₁⟩ J t
    (fun h => ht (Set.mem_iUnion₂.2 ⟨⟨χ', hχ₁⟩, J, h⟩)) F (hF J) fun j _ k a => hF0 j 0 k a
  let c := (constantCoeff (χ' (i₀, i₀))).coeff (-1)
  have hc : c ^ 2 * (2 * (ρ * α * (s * Complex.I))) = 1 := by
    rw [← hdir]
    have h := hχ₁ (i₀, i₀)
    rw [Rays.pairCoord, ite_eq_left rfl] at h
    exact (R'.startsAt_inverse_root h hW.root hW.simple).2
  have hζ : (fun a => b' 0 a + s * b' 1 a * Complex.I) = fun j =>
      2 * c ^ 2 * constantCoeff (R'.coordAt (Rays.matCoord (B 1) (W i₀) j) (0 : ℂ)) :=
    funext fun j => by
      rw [hB1]
      change rootVector b' s j = _
      linear_combination -(rootVector b' s j) * hc
  refine ⟨(R'.rootLevel mol B W χ').toOperator J, F', c, fun h => ?_,
    (hbound ⟨χ', hχ₁⟩).isLevelOperator, ?_, h1, h2, h3.trans ?_⟩
  · rw [h] at hc
    simp at hc
  · rw [hζ]
    exact hW.isRootOperator hχ₁ hB mol hdet J
  · exact funext fun y => (hFv (evalFun y)).trans (hval (evalFun y))

/-- **The level series of a good direction.** -/
theorem IsSolutionFamily.exists_levelSolutions {m : ℕ} {D : ℝ} {𝒲 : Set (Config m × Config k)}
    {κ : Config m → Config k → ℝ} {p : Config m × Config k} (h : IsSolutionFamily mol D e 𝒲 κ)
    (hp : p ∈ 𝒲) (hk : 1 ≤ k) (hD : 0 < D) (hp2 : ‖p.2‖ = D) {i₀ : Fin k}
    (hgood : IsGoodPoint (pos p.2) (pos (∇ (κ p.1) p.2)) i₀) {b : OrthonormalBasis (Fin 3) ℝ R3}
    {α β ρ : ℝ} (hα : α ≠ 0) (hρ : ρ ≠ 0) (hv : pos p.2 i₀ = α • b 1)
    (hg : pos (∇ (κ p.1) p.2) i₀ = β • b 1 + ρ • b 0) {O : R3 ≃ₗᵢ[ℝ] R3}
    (hO : (turn O p.1, turn O p.2) ∈ 𝒲) (hL : OneElectronLevels) (hR : ReducedInverse)
    (he : e < 0) : ∃ A : R3 → ℂ, IsBoundState mol e A ∧ A 0 = 0 ∧
      ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ J : ℕ, ∃ (d : ℕ) (L : ℕ → LevelOperator d)
        (F : ℕ → LevelSeries d) (c c' t₀ : ℂ),
        c ≠ 0 ∧ c' ≠ 0 ∧ t₀ ≠ 0 ∧ IsLevelOperator L ∧
        IsRootOperator mol (fun a => b.map O 0 a + s * b.map O 1 a * Complex.I) c (L 1) ∧
        IsLevelSolution mol L e e J F ∧ {r | F 0 r 0 0 0 ≠ 0}.Finite ∧
        ∑ᶠ r : ℤ, t₀ ^ r • F 0 r 0 0 0 = c' • A := by
  obtain ⟨P, S, hP⟩ := exists_isReducedPair hL hR mol he
  let w := stdOrthonormalBasis ℝ (Config k)
  obtain ⟨R, hrate, hV, hκ, hν⟩ := h.exists_rays hp hk hD hp2 w
  let τ : ℝ → ℂ := fun s => (α * (s * Complex.I))⁻¹
  let t : ℝ → ℝ → ℂ := fun s u => τ s * Complex.exp (-(s * u * Complex.I))
  have hτ : ∀ s : ℝ, s ^ 2 = 1 → τ s ≠ 0 := fun s hs => inv_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.2 hα) (mul_ne_zero
      (Complex.ofReal_ne_zero.2 fun h => by simp [h] at hs) Complex.I_ne_zero))
  choose Z hZ hZt using fun s : {s : ℝ // s ^ 2 = 1} =>
    exists_countable (b' := b.map O) (U := h.slice hp) hp (h.smooth p hp) hκ hV hrate hgood hα hρ hv
      hg s.2 hL hR he hP
  -- a small angle outside the countable sets
  have hcount : ∀ s : {s : ℝ // s ^ 2 = 1}, {u : ℝ | t s u ∈ Z s}.Countable := fun s => by
    have hs0 : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => by simpa [h] using s.2
    refine (((hZ s).preimage (mul_right_injective₀ (hτ s s.2))).preimage_cexp).preimage
      (f := fun u : ℝ => -((s : ℝ) * u * Complex.I)) fun u v huv => ?_
    exact Complex.ofReal_injective (mul_left_cancel₀ hs0
      (mul_right_cancel₀ Complex.I_ne_zero (neg_injective huv)))
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), (turn (turnAbout b (b.map O) u) p.1,
      turn (turnAbout b (b.map O) u) p.2) ∈ 𝒲 :=
    ((tendsto_turn (tendsto_turnAbout b O) p.1).prodMk_nhds
      (tendsto_turn (tendsto_turnAbout b O) p.2)).eventually (h.isOpen.mem_nhds hO)
  obtain ⟨u, hu, hu1, hu2⟩ : ∃ u : ℝ, (turn (turnAbout b (b.map O) u) p.1,
      turn (turnAbout b (b.map O) u) p.2) ∈ 𝒲 ∧ t 1 u ∉ Z ⟨1, by norm_num⟩ ∧
        t (-1) u ∉ Z ⟨-1, by norm_num⟩ := by
    obtain ⟨u, h1, h2⟩ := (((hcount ⟨1, by norm_num⟩).union
      (hcount ⟨-1, by norm_num⟩)).dense_compl ℝ).inter_nhds_nonempty hnear
    exact ⟨u, h2, fun h3 => h1 (Or.inl h3), fun h3 => h1 (Or.inr h3)⟩
  have hu' : ∀ s : {s : ℝ // s ^ 2 = 1}, t s u ∉ Z s := by
    rintro ⟨s, hs⟩
    rcases mul_self_eq_one_iff.1 ((pow_two s).symm.trans hs) with rfl | rfl
    exacts [hu1, hu2]
  let M : Matrix (Fin 3) (Fin 3) ℂ := fun j l =>
    (turnAbout b (b.map O) u (EuclideanSpace.single l 1) j : ℂ)
  have hM : ∀ s : ℝ, s ^ 2 = 1 → M = Rays.tMatrix (turnMatrix b (b.map O) s (τ s)) (t s u) :=
    fun s hs => by
      ext j l
      exact (matrix_apply (turnAbout_apply hs (hτ s hs) u) l j).symm
  have hM' : ∀ (x : R3) j, (turnAbout b (b.map O) u x j : ℂ) = ∑ l, M j l * x l := by
    rw [hM 1 (by norm_num)]
    exact turnAbout_apply (by norm_num) (hτ 1 (by norm_num)) u
  obtain ⟨A₀, a, A, γ, g, hA₀, hA0, ha, hA, hsol⟩ := h.exists_pointSolution hp hV hk hκ hν hP hu hM'
  refine ⟨A₀, hA₀, hA0, fun s hs J => ?_⟩
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ht : t s u ≠ 0 := mul_ne_zero (hτ s hs2) (Complex.exp_ne_zero _)
  obtain ⟨L, F, c, hc, h1, h2, h3, h4, h5⟩ := hZt ⟨s, hs2⟩ (Units.mk0 _ ht) M (hu' ⟨s, hs2⟩)
    (hM s hs2) (transpose_mul_self hM') _ γ A g (h.tagInverse_sq hp hV hM') hsol (fun h0 => by
      rw [h0] at hA
      exact smul_ne_zero ha hA₀.ne_zero hA.symm) J
  exact ⟨_, L, F, c, a, t s u, hc, ha, ht, h1, h2, h3, h4, h5.trans hA⟩

end MolecularGround
