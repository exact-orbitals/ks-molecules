module

public import MolecularGround.ConeExpansions
public import MolecularGround.Analysis.OneElectronWeightedConfig
public import MolecularGround.Analysis.LogShiftPolynomial
public import MolecularGround.Analysis.WeightedSpace

/-!
# Coefficients for one electron that stays

A coefficient of the expansion with one electron that stays takes its values in a space of functions
of `y ∈ ℝ³`. They have continuous representatives. With `l - λ` in place of `l` the coefficient is a
polynomial in `l` and `λ`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff BigOperators
@[expose] public noncomputable section
namespace MolecularGround

variable {m : ℕ}

/-- Continuous representatives on `ℝ³` of the functions of `y` in a coefficient. -/
structure CartesianLogCoefficient (F : LogCoefficient m 1) where
  u : Fin F.size → R3 → ℂ
  continuous : ∀ j, Continuous (u j)
  weight : ∃ w > 0, ∀ j, IsWeightedH2 w (u j)
  ae_eq : ∀ j, u j =ᵐ[volume] F.space j ∘ oneConfig

lemma LogCoefficient.IsRegular.exists_cartesian {F : LogCoefficient m 1}
    {C : Set (Config m)} (hF : F.IsRegular C) : Nonempty (CartesianLogCoefficient F) := by
  obtain ⟨w,hw,hspace⟩ := hF.weight
  choose u hc hweight hae using fun j => (hspace j).exists_oneConfig_continuous
  exact ⟨⟨u,hc,⟨w,hw,hweight⟩,hae⟩⟩

namespace CartesianLogCoefficient

variable {F : LogCoefficient m 1} (G : CartesianLogCoefficient F)

/-- The value of the coefficient. -/
def value (l : ℝ) (X : Config m) (y : R3) : ℂ :=
  ∑ j, ∑ p : Fin (F.logDegree+1), ((l^(p:ℕ):ℝ) • F.coeff j p X)*G.u j y

lemma ae_value_eq :
    ∀ᵐ y : R3, ∀ l X, G.value l X y = F.value l X (oneConfig y) := by
  have h : ∀ᵐ y, ∀ j, G.u j y = F.space j (oneConfig y) :=
    ae_all_iff.2 G.ae_eq
  filter_upwards [h] with y hy l X
  simp [value,LogCoefficient.value,hy]

lemma continuous_value (l : ℝ) (X : Config m) : Continuous (G.value l X) := by
  exact continuous_finsetSum _ fun j hj => continuous_finsetSum _ fun p hp =>
    continuous_const.mul (G.continuous j)

lemma value_continuousOn {C : Set (Config m)} (hF : F.IsRegular C) (l : ℝ) (y : R3) :
    ContinuousOn (fun X => G.value l X y) C :=
  continuousOn_finsetSum _ fun j hj => continuousOn_finsetSum _ fun p hp =>
    by
      have hh : ContinuousOn (fun X => (l^(p:ℕ):ℝ) • F.coeff j p X) C := by
        change ContinuousOn ((l^(p:ℕ):ℝ) • F.coeff j p) C
        exact (hF.smooth j p).continuousOn.const_smul _
      exact hh.mul continuousOn_const

lemma value_homogeneous {C : Set (Config m)} (hF : F.IsRegular C) (l : ℝ) (y : R3)
    (t : ℝ) (ht : 0 < t) (X : Config m) (hX : X ∈ C) :
    G.value l (t•X) y = G.value l X y := by
  simp [value,hF.homogeneous _ _ t ht X hX]

/-- The coefficients, with zero for the indices that do not occur. -/
def coeffPad (j p : ℕ) (X : Config m) : ℂ :=
  if hj : j < F.size then if hp : p < F.logDegree+1 then F.coeff ⟨j,hj⟩ ⟨p,hp⟩ X else 0 else 0

def basisPad (j : ℕ) (y : R3) : ℂ :=
  if hj : j < F.size then G.u ⟨j,hj⟩ y else 0

def sizePad (F : LogCoefficient m 1) : ℕ := max F.size (F.logDegree+1)

lemma padded_basis (j : Fin (sizePad F)) :
    Continuous (G.basisPad j) ∧ ∀ w, (∀ k, IsWeightedH2 w (G.u k)) → IsWeightedH2 w (G.basisPad j) := by
  by_cases hj : j.val < F.size
  · have he : G.basisPad j = G.u ⟨j,hj⟩ := by funext y; simp [basisPad,hj]
    rw [he]
    exact ⟨G.continuous ⟨j,hj⟩,fun w h => h ⟨j,hj⟩⟩
  · have he : G.basisPad j = 0 := by funext y; simp [basisPad,hj]
    rw [he]
    exact ⟨continuous_const,fun w _ => isWeightedH2_zero⟩

/-- The coefficients of the polynomial in `l` and `λ` that is the value at `l - λ`. -/
def shiftedCoeff (j p q : Fin (sizePad F)) (X : Config m) : ℂ :=
  if p.val+q.val < sizePad F then
    (-1:ℂ)^(p.val+(p.val+q.val))*(Nat.choose (p.val+q.val) p.val:ℂ) *
      coeffPad (F:=F) j.val (p.val+q.val) X
  else 0

lemma shiftedCoeff_smooth {C : Set (Config m)} (hF : F.IsRegular C) (j p q : Fin (sizePad F)) :
    ContDiffOn ℝ ∞ (shiftedCoeff (F:=F) j p q) C := by
  by_cases h : p.val+q.val < sizePad F
  · by_cases hj : j.val < F.size
    · by_cases hp : p.val+q.val < F.logDegree+1
      · have he : shiftedCoeff (F:=F) j p q = fun X =>
          ((-1:ℂ)^(p.val+(p.val+q.val))*(Nat.choose (p.val+q.val) p.val:ℂ))*F.coeff ⟨j,hj⟩ ⟨p.val+q.val,hp⟩ X := by
          funext X; simp [shiftedCoeff,coeffPad,h,hj,hp]
        rw [he]
        exact contDiffOn_const.mul (hF.smooth ⟨j,hj⟩ ⟨p.val+q.val,hp⟩)
      · have he : shiftedCoeff (F:=F) j p q = 0 := by funext X; simp [shiftedCoeff,coeffPad,h,hj,hp]
        rw [he]; exact contDiffOn_const
    · have he : shiftedCoeff (F:=F) j p q = 0 := by funext X; simp [shiftedCoeff,coeffPad,h,hj]
      rw [he]; exact contDiffOn_const
  · have he : shiftedCoeff (F:=F) j p q = 0 := by funext X; simp [shiftedCoeff,h]
    rw [he]; exact contDiffOn_const

lemma shiftedCoeff_homogeneous {C : Set (Config m)} (hF : F.IsRegular C)
    (j p q : Fin (sizePad F)) (t : ℝ) (ht : 0 < t) (X : Config m) (hX : X∈C) :
    shiftedCoeff (F:=F) j p q (t•X) = shiftedCoeff (F:=F) j p q X := by
  by_cases h : p.val+q.val < sizePad F
  · by_cases hj : j.val < F.size
    · by_cases hp : p.val+q.val < F.logDegree+1
      · simp [shiftedCoeff,coeffPad,h,hj,hp,hF.homogeneous _ _ t ht X hX]
      · simp [shiftedCoeff,coeffPad,h,hj,hp]
    · simp [shiftedCoeff,coeffPad,h,hj]
  · simp [shiftedCoeff,h]

lemma value_eq_padded (l : ℝ) (X : Config m) (y : R3) :
    G.value l X y = ∑ j ∈ Finset.range (sizePad F), ∑ p ∈ Finset.range (sizePad F),
      (l:ℂ)^p * coeffPad (F:=F) j p X * G.basisPad j y := by
  unfold value
  have he : ∀ j : Fin F.size, (∑ p : Fin (F.logDegree+1), ((l^(p:ℕ):ℝ) • F.coeff j p X)*G.u j y) =
      ∑ p ∈ Finset.range (sizePad F), (l:ℂ)^p * coeffPad (F:=F) j.val p X*G.basisPad j.val y := by
    intro j
    have he' : ∀ p : Fin (F.logDegree+1), ((l^(p:ℕ):ℝ) • F.coeff j p X)*G.u j y =
        (l:ℂ)^p.val*coeffPad (F:=F) j.val p.val X*G.basisPad j.val y := by
      intro p
      simp [coeffPad,basisPad,j.isLt,p.isLt,Complex.real_smul]
    simp_rw [he']
    rw [Fin.sum_univ_eq_sum_range (fun p : ℕ => (l:ℂ)^p*coeffPad (F:=F) j.val p X*G.basisPad j.val y)]
    apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
    intro p hp hpn
    have h : ¬p < F.logDegree+1 := fun h => hpn (Finset.mem_range.2 h)
    simp [coeffPad,j.isLt,h]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∑ p ∈ Finset.range (sizePad F), (l:ℂ)^p*coeffPad (F:=F) j p X*G.basisPad j y)]
  apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
  intro j hj hjn
  have h : ¬j < F.size := fun h => hjn (Finset.mem_range.2 h)
  simp [basisPad,h]

/-- The value at `l - λ` is a polynomial in `l` and `λ` with values in a finite-dimensional space,
as in `IsFormalSolution.finite`. -/
lemma shifted_finite {C : Set (Config m)} (hF : F.IsRegular C) :
    ∃ w > 0, ∃ (N : ℕ) (u : Fin N → R3 → ℂ)
      (c : Fin N → Fin N → Fin N → Config m → ℂ),
      (∀ j, Continuous (u j) ∧ IsWeightedH2 w (u j)) ∧
      (∀ j p q, ContDiffOn ℝ ∞ (c j p q) C ∧
        ∀ t : ℝ, 0 < t → ∀ X ∈ C, c j p q (t • X) = c j p q X) ∧
      ∀ l lam : ℝ, ∀ X ∈ C, ∀ y,
      G.value (l-lam) X y = ∑ j, ∑ p : Fin N, ∑ q : Fin N,
        ((l^(p:ℕ)*lam^(q:ℕ):ℝ) • c j p q X)*u j y := by
  obtain ⟨w,hw,hspace⟩ := G.weight
  let N := sizePad F
  refine ⟨w,hw,N,fun j => G.basisPad j,shiftedCoeff (F:=F),fun j => ?_,
    fun j p q => ⟨shiftedCoeff_smooth hF j p q,fun t ht X hX => shiftedCoeff_homogeneous hF j p q t ht X hX⟩,
    fun l lam X hX y => ?_⟩
  · exact ⟨(G.padded_basis j).1,(G.padded_basis j).2 w hspace⟩
  · rw [G.value_eq_padded]
    have hs (j : Fin N) (p q : Fin N) :
        ((l^(p:ℕ)*lam^(q:ℕ):ℝ) • shiftedCoeff (F:=F) j p q X)*G.basisPad j y =
        ((l:ℂ)^p.val*(lam:ℂ)^q.val*(if p.val+q.val<N then
          (-1:ℂ)^(p.val+(p.val+q.val))*(Nat.choose (p.val+q.val) p.val:ℂ)*coeffPad (F:=F) j.val (p.val+q.val) X
          else 0))*G.basisPad j y := by
      simp [shiftedCoeff,Complex.real_smul,N]
    simp_rw [hs]
    let T := fun j p q : ℕ =>
      ((l:ℂ)^p*(lam:ℂ)^q*(if p+q<N then
        (-1:ℂ)^(p+(p+q))*(Nat.choose (p+q) p:ℂ)*coeffPad (F:=F) j (p+q) X else 0))*G.basisPad j y
    change (∑ j ∈ Finset.range N, ∑ p ∈ Finset.range N, ((l-lam:ℝ):ℂ)^p*coeffPad (F:=F) j p X*G.basisPad j y) =
      ∑ j : Fin N, ∑ p : Fin N, ∑ q : Fin N, T j.val p.val q.val
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∑ p : Fin N, ∑ q : Fin N, T j p.val q.val)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Fin.sum_univ_eq_sum_range (fun p : ℕ => ∑ q : Fin N, T j p q.val)]
    have he (p : ℕ) : (∑ q : Fin N, T j p q.val)=∑ q ∈ Finset.range N, T j p q := Fin.sum_univ_eq_sum_range _ _
    simp_rw [he]
    dsimp [T]
    simp_rw [← Finset.sum_mul]
    push_cast
    rw [sum_shift_polynomial N (fun k => coeffPad (F:=F) j k X)]
    
end CartesianLogCoefficient
end MolecularGround
