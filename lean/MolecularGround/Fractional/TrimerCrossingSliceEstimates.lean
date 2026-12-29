module

public import Mathlib

/-!
# Transverse one-dimensional estimates near a signed crossing

These estimates hold on a fixed angular slice after the signed comparison.
Their witnesses and constants may depend on the already fixed geometry and
mixture. The open crossing interval and compact support are separate inputs.
-/

open Filter MeasureTheory Set
open scoped Interval

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- A drop of size `c` on an angular interval of length at most `K / r²`
forces transverse derivative energy at least `c² r² / K`. -/
theorem transverseEnergy {f g : ℝ → ℝ} {a b c r K : ℝ}
    (hab : a < b) (hc : 0 ≤ c) (hr : 0 < r) (hK : 0 < K)
    (hder : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hcont : ContinuousOn g (Icc a b))
    (hdrop : c ≤ f a - f b) (hwidth : b - a ≤ K / r ^ 2) :
    c ^ 2 * r ^ 2 / K ≤ ∫ x in a..b, g x ^ 2 := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hg : IntervalIntegrable g volume a b :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hab.le] using hcont)
  have hg₂ : IntervalIntegrable (fun x => g x ^ 2) volume a b := by
    change IntervalIntegrable (g ^ 2) volume a b
    exact ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hab.le] using hcont.pow 2)
  have hFTC : (∫ x in a..b, g x) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hab.le] using hder) hg
  let m := (f b - f a) / (b - a)
  have hm : m * (b - a) = f b - f a := div_mul_cancel₀ _ hL.ne'
  have hvar := intervalIntegral.integral_nonneg_of_forall (μ := volume)
    hab.le (f := fun x => (g x - m) ^ 2) (fun x => sq_nonneg _)
  have hExpand (x : ℝ) : (g x - m) ^ 2 = g x ^ 2 - (2 * m) * g x + m ^ 2 := by ring
  simp_rw [hExpand] at hvar
  rw [intervalIntegral.integral_add (hg₂.sub (hg.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hg₂ (hg.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, hFTC, smul_eq_mul] at hvar
  have hCS : (f b - f a) ^ 2 ≤ (b - a) * ∫ x in a..b, g x ^ 2 := by
    have hv := mul_nonneg hL.le hvar
    have he :
        (b - a) * ((∫ x in a..b, g x ^ 2) - 2 * m * (f b - f a) + (b - a) * m ^ 2) =
          (b - a) * (∫ x in a..b, g x ^ 2) - (f b - f a) ^ 2 := by
      calc
        _ = (b - a) * (∫ x in a..b, g x ^ 2) -
            2 * (m * (b - a)) * (f b - f a) + (m * (b - a)) ^ 2 := by ring
        _ = _ := by rw [hm]; ring
    rw [he] at hv
    exact sub_nonneg.mp hv
  have hG : 0 ≤ ∫ x in a..b, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab.le (fun x => sq_nonneg _)
  have hc' : c ^ 2 ≤ (f b - f a) ^ 2 := by
    have hsq := pow_le_pow_left₀ hc hdrop 2
    have hsq' : (f a - f b) ^ 2 = (f b - f a) ^ 2 := by ring
    exact hsq.trans_eq hsq'
  apply (div_le_iff₀ hK).2
  have hR : 0 < r ^ 2 := by positivity
  apply (le_div_iff₀ hR).mp at hwidth
  calc
    c ^ 2 * r ^ 2 ≤ ((b - a) * ∫ x in a..b, g x ^ 2) * r ^ 2 :=
      mul_le_mul_of_nonneg_right (hc'.trans hCS) hR.le
    _ = ((b - a) * r ^ 2) * ∫ x in a..b, g x ^ 2 := by ring
    _ ≤ K * ∫ x in a..b, g x ^ 2 := mul_le_mul_of_nonneg_right hwidth hG
    _ = _ := by ring

/-- The orbital size at the root and at the displaced point gives a
uniform drop of the reciprocal weight along the transverse slice. -/
theorem reciprocalWeight_drop {a h₀ h₁ C : ℝ} (ha : 0 < a) (hh₀ : 0 ≤ h₀) (hC : 0 ≤ C)
    (hroot : h₀ ≤ C * a) (hdisplaced : (2 * C + 1) * a ≤ h₁) :
    (2 * (1 + C))⁻¹ ≤ a / (a + h₀) - a / (a + h₁) := by
  have hd₀ : 0 < a + h₀ := add_pos_of_pos_of_nonneg ha hh₀
  have hd₁ : 0 < a + h₁ := by
    have hp : 0 ≤ (2 * C + 1) * a := by positivity
    exact add_pos_of_pos_of_nonneg ha (hp.trans hdisplaced)
  have hC₁ : 0 < 1 + C := by positivity
  have hC₂ : 0 < 2 * (1 + C) := by positivity
  have hFirst : (1 + C)⁻¹ ≤ a / (a + h₀) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hC₁ hd₀, one_mul]
    linarith
  have hSecond : a / (a + h₁) ≤ (2 * (1 + C))⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hd₁ hC₂, one_mul]
    linarith
  calc
    (2 * (1 + C))⁻¹ = (1 + C)⁻¹ - (2 * (1 + C))⁻¹ := by
      field_simp [hC₁.ne']
      ring
    _ ≤ _ := sub_le_sub hFirst hSecond

/-- Comparing the orbital to the signed channel gives the reciprocal envelope
when the numerator is `w/r²`. -/
theorem reciprocalWeight_upper {r w h B k : ℝ}
    (hr : 0 < r) (hw : 0 < w) (hk : 0 ≤ k) (hlow : k * w * |B| ≤ h) :
    (w / r ^ 2) / (w / r ^ 2 + h) ≤ (1 + k * r ^ 2 * |B|)⁻¹ := by
  have hr₂ : 0 < r ^ 2 := by positivity
  have hh : 0 ≤ h := (show 0 ≤ k * w * |B| by positivity).trans hlow
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity : 0 < w / r ^ 2 + h)
    (by positivity : 0 < 1 + k * r ^ 2 * |B|), one_mul]
  calc
    _ = w / r ^ 2 + k * w * |B| := by field_simp [hr₂.ne']
    _ ≤ _ := add_le_add le_rfl hlow

/-- The comparison and the projected lower slope amplify the orbital at the
displaced point. The displacement constant is chosen at fixed geometry. -/
theorem displacedOrbital_lower {r w h B k d K C : ℝ}
    (hr : 0 < r) (hw : 0 ≤ w) (hk : 0 ≤ k)
    (hlow : k * w * |B| ≤ h) (hslope : d * (K / r ^ 2) ≤ B)
    (hchoice : 2 * C + 1 ≤ k * d * K) :
    (2 * C + 1) * (w / r ^ 2) ≤ h := by
  have hr₂ : 0 < r ^ 2 := by positivity
  have hW : 0 ≤ w / r ^ 2 := div_nonneg hw hr₂.le
  calc
    _ ≤ (k * d * K) * (w / r ^ 2) := mul_le_mul_of_nonneg_right hchoice hW
    _ = (k * w) * (d * (K / r ^ 2)) := by ring
    _ ≤ (k * w) * |B| :=
      mul_le_mul_of_nonneg_left (hslope.trans (le_abs_self B)) (mul_nonneg hk hw)
    _ ≤ h := hlow

/-- The two orbital scales and the angular width yield the local derivative
energy estimate for the actual reciprocal weights at the endpoints. -/
theorem transverseEnergy_of_orbital_bounds {f g : ℝ → ℝ} {l u a h₀ h₁ C r K : ℝ}
    (hlu : l < u) (ha : 0 < a) (hh₀ : 0 ≤ h₀) (hC : 0 ≤ C) (hr : 0 < r) (hK : 0 < K)
    (hder : ∀ x ∈ Icc l u, HasDerivAt f (g x) x) (hcont : ContinuousOn g (Icc l u))
    (hl : f l = a / (a + h₀)) (hu : f u = a / (a + h₁))
    (hroot : h₀ ≤ C * a) (hdisplaced : (2 * C + 1) * a ≤ h₁)
    (hwidth : u - l ≤ K / r ^ 2) :
    ((2 * (1 + C))⁻¹) ^ 2 * r ^ 2 / K ≤ ∫ x in l..u, g x ^ 2 := by
  apply transverseEnergy hlu (by positivity) hr hK hder hcont _ hwidth
  rw [hl, hu]
  exact reciprocalWeight_drop ha hh₀ hC hroot hdisplaced

/-- The lower transverse slope controls the absolute value of the signed
crossed channel on both sides of a zero. -/
theorem abs_channel_ge {B : ℝ → ℝ} {l u r d : ℝ}
    (hr : r ∈ Icc l u) (hz : B r = 0)
    (hb : ContinuousOn B (Icc l u)) (hdiff : DifferentiableOn ℝ B (interior (Icc l u)))
    (hder : ∀ x ∈ interior (Icc l u), d ≤ deriv B x) :
    ∀ x ∈ Icc l u, d * |x - r| ≤ |B x| := by
  intro x hx
  by_cases h : r ≤ x
  · have hm := (convex_Icc l u).mul_sub_le_image_sub_of_le_deriv hb hdiff hder r hr x hx h
    rw [hz, sub_zero] at hm
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hm.trans (le_abs_self _)
  · have h' : x ≤ r := le_of_not_ge h
    have hm := (convex_Icc l u).mul_sub_le_image_sub_of_le_deriv hb hdiff hder x hx r hr h'
    rw [hz, zero_sub] at hm
    rw [abs_of_nonpos (sub_nonpos.mpr h'), neg_sub]
    exact hm.trans (neg_le_abs _)

def envelope (κ r x : ℝ) : ℝ := (1 + κ * |x - r|)⁻¹

private theorem right_envelope_mass {κ r u : ℝ} (hk : 0 < κ) (hru : r ≤ u) :
    (∫ x in r..u, envelope κ r x ^ 2) ≤ κ⁻¹ := by
  let P (x : ℝ) := 1 + κ * (x - r)
  let F (x : ℝ) := -(κ⁻¹) * (P x)⁻¹
  let g (x : ℝ) := (P x)⁻¹ ^ 2
  have hP (x : ℝ) (hx : x ∈ Icc r u) : 0 < P x := by
    have hm := mul_nonneg hk.le (sub_nonneg.mpr hx.1)
    dsimp only [P]
    linarith
  have hContP : Continuous P := by unfold P; fun_prop
  have hG : ContinuousOn g (Icc r u) :=
    (hContP.continuousOn.inv₀ fun x hx => (hP x hx).ne').pow 2
  have hInt : IntervalIntegrable g volume r u :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hru] using hG)
  have hDer (x : ℝ) (hx : x ∈ Icc r u) : HasDerivAt F (g x) x := by
    have hPd : HasDerivAt P κ x := by
      simpa only [P, id_eq, mul_one] using (((hasDerivAt_id x).sub_const r).const_mul κ).const_add 1
    have hFd := (hPd.inv (hP x hx).ne').const_mul (-(κ⁻¹))
    convert hFd using 1
    unfold g
    field_simp [hk.ne', (hP x hx).ne']
  have hInt' : (∫ x in r..u, g x) = F u - F r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hru] using hDer) hInt
  rw [intervalIntegral.integral_congr (fun x hx => by
    have hx' : x ∈ Icc r u := by simpa only [uIcc_of_le hru] using hx
    rw [envelope, abs_of_nonneg (sub_nonneg.mpr hx'.1)]), hInt']
  have hF : F u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_nonneg.mpr hk.le)) (inv_nonneg.mpr (hP u (right_mem_Icc.mpr hru)).le)
  have hFr : F r = -(κ⁻¹) := by simp [F, P]
  linarith only [hF, hFr]

/-- The mass of a transverse squared reciprocal envelope is at most
`2/κ`, independently of the length of its containing interval. -/
theorem envelope_mass {κ l r u : ℝ} (hk : 0 < κ) (hlr : l ≤ r) (hru : r ≤ u) :
    (∫ x in l..u, envelope κ r x ^ 2) ≤ 2 / κ := by
  have hP (x : ℝ) : 0 < 1 + κ * |x - r| := by positivity
  have hCont : Continuous (fun x => envelope κ r x ^ 2) := by
    unfold envelope
    exact ((by fun_prop : Continuous fun x : ℝ => 1 + κ * |x - r|).inv₀
      fun x => (hP x).ne').pow 2
  have hi₁ : IntervalIntegrable (fun x => envelope κ r x ^ 2) volume l r :=
    hCont.intervalIntegrable l r
  have hi₂ : IntervalIntegrable (fun x => envelope κ r x ^ 2) volume r u :=
    hCont.intervalIntegrable r u
  have hLeft : (∫ x in l..r, envelope κ r x ^ 2) ≤ κ⁻¹ := by
    let g := fun x => envelope κ r x ^ 2
    have hg (x : ℝ) : g x = g (2 * r - x) := by
      unfold g envelope
      rw [show 2 * r - x - r = -(x - r) by ring, abs_neg]
    calc
      _ = ∫ x in l..r, g (2 * r - x) := intervalIntegral.integral_congr fun x _ => hg x
      _ = ∫ x in 2 * r - r..2 * r - l, g x := intervalIntegral.integral_comp_sub_left g (2 * r)
      _ ≤ _ := by
        rw [show 2 * r - r = r by ring]
        exact right_envelope_mass hk (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  exact (add_le_add hLeft (right_envelope_mass hk hru)).trans_eq (by rw [div_eq_mul_inv]; ring)

/-- A lower transverse slope and the pointwise reciprocal bound imply the
order-`r⁻²` slice mass needed by the annular Fubini estimate. -/
theorem transverseMass {B b : ℝ → ℝ} {l u root k c : ℝ}
    (hk : 0 < k) (hc : 0 < c) (hroot : root ∈ Icc l u) (hzero : B root = 0)
    (hB : ContinuousOn B (Icc l u)) (hBdiff : DifferentiableOn ℝ B (interior (Icc l u)))
    (hslope : ∀ x ∈ interior (Icc l u), c ≤ deriv B x)
    (hb : ContinuousOn b (Icc l u))
    (hreciprocal : ∀ x ∈ Icc l u, 0 ≤ b x ∧ b x ≤ (1 + k * |B x|)⁻¹) :
    (∫ x in l..u, b x ^ 2) ≤ 2 / (k * c) := by
  have hab := hroot.1.trans hroot.2
  have hDom (x : ℝ) (hx : x ∈ Icc l u) : b x ^ 2 ≤ envelope (k * c) root x ^ 2 := by
    have hs := abs_channel_ge hroot hzero hB hBdiff hslope x hx
    have hD : 1 + (k * c) * |x - root| ≤ 1 + k * |B x| := by
      rw [mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hk.le)
    have hI := inv_anti₀ (show 0 < 1 + (k * c) * |x - root| by positivity) hD
    exact pow_le_pow_left₀ (hreciprocal x hx).1 ((hreciprocal x hx).2.trans hI) 2
  have hi : IntervalIntegrable (fun x => b x ^ 2) volume l u := by
    change IntervalIntegrable (b ^ 2) volume l u
    exact ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hab] using hb.pow 2)
  have hCont : Continuous (fun x => envelope (k * c) root x ^ 2) := by
    unfold envelope
    exact ((by fun_prop : Continuous fun x : ℝ => 1 + (k * c) * |x - root|).inv₀
      fun x => (show 0 < 1 + (k * c) * |x - root| by positivity).ne').pow 2
  exact (intervalIntegral.integral_mono_on hab hi (hCont.intervalIntegrable _ _) hDom).trans
    (envelope_mass (mul_pos hk hc) hroot.1 hroot.2)

/-- A latitude interval of fixed width preserves the transverse mass estimate. -/
theorem latitudeMass {S : ℝ → ℝ} {lo hi C r : ℝ} (hlo : lo ≤ hi) (_hr : 0 < r)
    (hI : IntervalIntegrable S volume lo hi)
    (hS : ∀ t ∈ Icc lo hi, S t ≤ C / r ^ 2) :
    (∫ t in lo..hi, S t) ≤ (hi - lo) * C / r ^ 2 := by
  calc
    _ ≤ ∫ _ : ℝ in lo..hi, C / r ^ 2 :=
      intervalIntegral.integral_mono_on hlo hI intervalIntegrable_const hS
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- A latitude interval of fixed width also preserves the transverse derivative
lower bound. The metric factor is accounted for in the annular comparison. -/
theorem latitudeEnergy {S : ℝ → ℝ} {lo hi c K r : ℝ} (hlo : lo ≤ hi)
    (hI : IntervalIntegrable S volume lo hi)
    (hS : ∀ t ∈ Icc lo hi, c ^ 2 * r ^ 2 / K ≤ S t) :
    (hi - lo) * (c ^ 2 / K) * r ^ 2 ≤ ∫ t in lo..hi, S t := by
  calc
    _ = ∫ _ : ℝ in lo..hi, c ^ 2 * r ^ 2 / K := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on hlo intervalIntegrable_const hI hS

/-- A chart volume bound by a constant times `r² dr dζ dξ` changes
inverse-square transverse mass into linear annular mass. -/
theorem annularMass {S : ℝ → ℝ} {R J C mass : ℝ} (hR : 0 < R) (hJ : 0 ≤ J)
    (hI : IntervalIntegrable (fun r => r ^ 2 * S r) volume (R / 2) (3 * R))
    (hS : ∀ r ∈ Icc (R / 2) (3 * R), S r ≤ C / r ^ 2)
    (hChart : mass ≤ J * ∫ r in R / 2..3 * R, r ^ 2 * S r) :
    mass ≤ (5 / 2 : ℝ) * J * C * R := by
  have hAB : R / 2 ≤ 3 * R := by linarith
  have hPoint (r : ℝ) (hr : r ∈ Icc (R / 2) (3 * R)) : r ^ 2 * S r ≤ C := by
    have hr₀ : 0 < r := (half_pos hR).trans_le hr.1
    have hr₂ : 0 < r ^ 2 := by positivity
    calc
      _ ≤ r ^ 2 * (C / r ^ 2) := mul_le_mul_of_nonneg_left (hS r hr) hr₂.le
      _ = C := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hr₂.ne']
  calc
    _ ≤ _ := hChart
    _ ≤ J * ∫ _ : ℝ in R / 2..3 * R, C :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on hAB hI intervalIntegrable_const hPoint) hJ
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- After the chart metric-volume cancellation, a quadratic transverse lower
bound gives cubic annular kinetic energy. -/
theorem annularEnergy {S : ℝ → ℝ} {R J c energy : ℝ} (hR : 0 < R) (hJ : 0 ≤ J) (hc : 0 ≤ c)
    (hI : IntervalIntegrable S volume R (2 * R))
    (hS : ∀ r ∈ Icc R (2 * R), c * r ^ 2 ≤ S r)
    (hChart : J * (∫ r in R..2 * R, S r) ≤ energy) :
    J * c * R ^ 3 ≤ energy := by
  have hAB : R ≤ 2 * R := by linarith
  have hPoint (r : ℝ) (hr : r ∈ Icc R (2 * R)) : c * R ^ 2 ≤ S r :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hr.1 2) hc).trans (hS r hr)
  calc
    _ = J * ∫ _ : ℝ in R..2 * R, c * R ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ J * ∫ r in R..2 * R, S r :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on hAB intervalIntegrable_const hI hPoint) hJ
    _ ≤ _ := hChart

/-- The exact eventual rates for the terminal cutoff lemma. The profile and
chart constants are fixed before sending the integer radius to infinity. -/
theorem eventualAnnularRates {mass energy : ℕ → ℝ} {J C K c : ℝ}
    (hJ : 0 ≤ J) (hK : 0 < K) (hc : 0 < c)
    (hMass : ∀ᶠ n : ℕ in atTop, ∃ S : ℝ → ℝ,
      IntervalIntegrable (fun r => r ^ 2 * S r) volume ((n : ℝ) / 2) (3 * (n : ℝ)) ∧
      (∀ r ∈ Icc ((n : ℝ) / 2) (3 * (n : ℝ)), S r ≤ C / r ^ 2) ∧
      mass n ≤ J * ∫ r in (n : ℝ) / 2..3 * (n : ℝ), r ^ 2 * S r)
    (hEnergy : ∀ᶠ n : ℕ in atTop, ∃ S : ℝ → ℝ,
      IntervalIntegrable S volume (n : ℝ) (2 * (n : ℝ)) ∧
      (∀ r ∈ Icc (n : ℝ) (2 * (n : ℝ)), c * r ^ 2 ≤ S r) ∧
      K * (∫ r in (n : ℝ)..2 * (n : ℝ), S r) ≤ energy n) :
    (∀ᶠ n : ℕ in atTop, mass n ≤ (5 / 2 : ℝ) * J * C * (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop, K * c * (n : ℝ) ^ 3 ≤ energy n := by
  have hn := eventually_gt_atTop (0 : ℕ)
  constructor
  · filter_upwards [hMass, hn] with n hm hn₀
    obtain ⟨S, hI, hs, hS⟩ := hm
    exact annularMass (by exact_mod_cast hn₀) hJ hI hs hS
  · filter_upwards [hEnergy, hn] with n he hn₀
    obtain ⟨S, hI, hs, hS⟩ := he
    exact annularEnergy (by exact_mod_cast hn₀) hK.le hc.le hI hs hS

/-- An annular bump with square gradient `M/R²` on a support of volume
at most `V R³` has at most linear kinetic cost. -/
theorem annularBumpEnergy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : X → ℝ} {A : Set X} {R M V : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hA : MeasurableSet A) (hfin : μ A ≠ ⊤)
    (hI : Integrable E μ) (hVol : (μ A).toReal ≤ V * R ^ 3)
    (hE : ∀ᵐ x ∂μ, (x ∈ A → E x ≤ M / R ^ 2) ∧ (x ∉ A → E x = 0)) :
    (∫ x, E x ∂μ) ≤ (M * V) * R := by
  have hc : Integrable (A.indicator fun _ : X => M / R ^ 2) μ :=
    (integrable_indicator_iff hA).2 (integrableOn_const hfin)
  have hle := integral_mono_ae hI hc (hE.mono fun x hx => by
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]; exact hx.1 hxA
    · rw [indicator_of_notMem hxA, hx.2 hxA])
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul] at hle
  refine hle.trans ?_
  calc
    _ ≤ (V * R ^ 3) * (M / R ^ 2) :=
      mul_le_mul_of_nonneg_right hVol (div_nonneg hM (sq_nonneg _))
    _ = _ := by field_simp [hR.ne']

end MolecularGround.Fractional.ReciprocalCrossing
