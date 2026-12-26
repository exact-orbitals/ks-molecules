module

public import MolecularGround.Analysis.ContinuumRadialFluxIdentities

open MeasureTheory Set

@[expose] public noncomputable section
namespace MolecularGround

/-- Closes radial exterior vanishing from the two explicit monotone fluxes.
The analytically nontrivial inputs are only the already displayed scalar
flux inequalities, not an assumption on eigenvalues or absence of solutions. -/
theorem ContinuumRadialFluxData.exterior_zero (w : ContinuumRadialFluxData) (g : ℝ → ℝ)
    (R s : ℝ) (M : ℕ) (hR : 0<R) (hs : 0≤s)
    (hA : ∀ r∈Ioi R,0≤w.A r) (hP : ∀ r∈Ioi R,w.P r≤0)
    (hMassI : IntegrableOn w.A (Ioi R)) (hFI : IntegrableOn (w.F s) (Ioi R))
    (hAder : ∀ r∈Ioi R,HasDerivAt w.A (2*w.D r) r)
    (hBpos : ∀ m : ℕ, ∀ r∈Ioi R,0≤w.Bm m r)
    (hFmono : MonotoneOn (fun r => r*w.F s r) (Ioi R))
    (hHmono : ∀ m≥M, MonotoneOn (fun r => r^(2*m+2)*w.H g m r) (Ioi R))
    (hg : ∀ m : ℕ, ∃ R₂ : ℝ, R≤R₂ ∧ ∀ r≥R₂,
      ((m:ℝ)*(2*m+1)+(2*m+s)/2)/r^2≤g r) :
    ∀ r∈Ioi R,w.A r=0 := by
  intro r₁ hr₁
  by_contra hne
  have ha : 0<w.A r₁ := lt_of_le_of_ne (hA r₁ hr₁) (Ne.symm hne)
  have hrp := hR.trans hr₁
  obtain ⟨m,hm⟩ := exists_nat_gt (max (M:ℝ) (max 1 (w.C r₁/w.A r₁+g r₁*r₁^2)))
  have hmM : M≤m := by exact_mod_cast (le_max_left _ _).trans hm.le
  have hma : (1:ℝ)<m := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hm)
  have hmC : w.C r₁/w.A r₁+g r₁*r₁^2<(m:ℝ) := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hm)
  have hsmall : w.C r₁+g r₁*r₁^2*w.A r₁<(m:ℝ)*w.A r₁ := by
    have h := mul_lt_mul_of_pos_right hmC ha
    field_simp at h
    nlinarith [mul_pos ha ha]
  have hHpos : 0<w.H g m r₁ := by
    have hb := hBpos m r₁ hr₁
    have hp := hP r₁ hr₁
    have he : w.H g m r₁=w.Bm m r₁+((m:ℝ)*(m+1)*w.A r₁-w.C r₁)/r₁^2-w.P r₁-g r₁*w.A r₁ := by
      unfold ContinuumRadialFluxData.H ContinuumRadialFluxData.Bm
      ring
    rw [he]
    have hpow : 0≤(m:ℝ)^2*w.A r₁ := by positivity
    have hD : g r₁*w.A r₁<((m:ℝ)*(m+1)*w.A r₁-w.C r₁)/r₁^2 := by
      apply (lt_div_iff₀ (sq_pos_of_pos hrp)).2
      nlinarith only [hsmall,hpow]
    linarith
  obtain ⟨R₂,hR₂,hg₂⟩ := hg m
  let L := max R₂ r₁
  have hL : R<L := hr₁.trans_le (le_max_right _ _)
  have hLp := hR.trans hL
  have hMassI' : IntegrableOn w.A (Ioi L) := hMassI.mono_set (Ioi_subset_Ioi hL.le)
  have hD : DifferentiableOn ℝ (fun r => w.A r/r) (Ioi L) := by
    intro r hr
    have hr' : r∈Ioi R := hL.trans hr
    exact ((hAder r hr').div (hasDerivAt_id r) (hR.trans hr').ne').differentiableAt.differentiableWithinAt
  obtain ⟨r₂,hr₂,hder⟩ := continuumRadialMass_deriv_nonpos w.A L hLp
    (fun r hr => hA r (hL.trans hr)) hMassI' hD
  have hr₂' : r₂∈Ioi R := hL.trans hr₂
  have hr₂p := hR.trans hr₂'
  have hder' := ((hAder r₂ hr₂').div (hasDerivAt_id r₂) hr₂p.ne').deriv
  change deriv (w.A / id) r₂ ≤ 0 at hder
  rw [hder'] at hder
  simp only [id_eq, mul_one] at hder
  have hD₂ : 2*r₂*w.D r₂≤w.A r₂ := by
    have hd := (div_le_iff₀ (sq_pos_of_pos hr₂p)).1 hder
    nlinarith
  have hH₂ : 0<w.H g m r₂ := by
    have hmono := hHmono m hmM hr₁ hr₂' ((le_max_right _ _).trans hr₂.le)
    exact pos_of_mul_pos_right ((mul_pos (pow_pos hrp _) hHpos).trans_le hmono) (pow_nonneg hr₂p.le _)
  have hF₂ := continuumRadialFlux_nonpos (w.F s) R hR hFI hFmono r₂ hr₂'
  have hle := w.H_le_F g s m r₂ hs (by positivity) hr₂p (hA r₂ hr₂') hD₂
    (hg₂ r₂ ((le_max_left _ _).trans hr₂.le))
  linarith

end MolecularGround
