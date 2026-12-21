import Mathlib
import Helmholtz.SimpleAbsorption

/-!
# Scalar core of Theorem 1.2

The source is main.tex, lines 234–266, 1919–2029 and 2097–2167.
For the single-frequency proof we use r = 1/k and the inverse cutoff u = 1/R.
The proof treats zero data separately only when algebra requires it.
All constants in the estimates are independent of the chosen cutoff.
-/

noncomputable section
namespace Helmholtz.Simple

def psi2 (m K t Λ : ℝ) : ℝ :=
  (t / K) ^ (m / (m + 1 / 2)) + t ^ (m + 1 / 2) + Λ ^ (-m)

def psiInf (m K t Λ : ℝ) : ℝ :=
  (t / K) ^ (m / (m + 3 / 2)) + t ^ m + Λ ^ (-m)

theorem psi2_mono {m K t u Λ : ℝ} (hm : 5 ≤ m) (hK : 0 < K) (ht : 0 ≤ t) (htu : t ≤ u) :
    psi2 m K t Λ ≤ psi2 m K u Λ := by
  have hm' : 0 < m := by linarith
  unfold psi2
  exact add_le_add (add_le_add
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right htu hK.le) (by positivity))
    (Real.rpow_le_rpow ht htu (by positivity))) le_rfl

theorem psiInf_mono {m K t u Λ : ℝ} (hm : 5 ≤ m) (hK : 0 < K) (ht : 0 ≤ t) (htu : t ≤ u) :
    psiInf m K t Λ ≤ psiInf m K u Λ := by
  have hm' : 0 < m := by linarith
  unfold psiInf
  exact add_le_add (add_le_add
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right htu hK.le) (by positivity))
    (Real.rpow_le_rpow ht htu hm'.le)) le_rfl

/-- Write σ for the inverse cutoff in the L² estimate and ρ for the
inverse scale in the maximum estimate. These choices work at t=0 too. -/
def sigma (m r t : ℝ) := max ((t * r) ^ (m + 1 / 2)⁻¹) r
def rho (m r t : ℝ) := max (max ((t * r) ^ (m + 3 / 2)⁻¹) r) t

structure Scales (m r t σ ρ : ℝ) : Prop where
  rσ : r ≤ σ
  σρ : σ ≤ ρ
  tρ : t ≤ ρ
  ρ₁ : ρ ≤ 1
  data₂ : t * r ≤ σ ^ (m + 1 / 2)
  dataInf : t * r ≤ ρ ^ (m + 3 / 2)

theorem chosen_scales {m r t : ℝ} (hm : 5 ≤ m)
    (hr : 0 < r) (hr₁ : r ≤ 1) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    Scales m r t (sigma m r t) (rho m r t) := by
  have ha : 0 < m + 1 / 2 := by linarith
  have hb : 0 < m + 3 / 2 := by linarith
  have hd := mul_nonneg ht hr.le
  have hd₁ : t * r ≤ 1 := (mul_le_of_le_one_right ht hr₁).trans ht₁
  have hρ : r ≤ rho m r t := (le_max_right _ _).trans (le_max_left _ _)
  have hρ₀ := hr.trans_le hρ
  have hρ₁ : rho m r t ≤ 1 :=
    max_le (max_le (Real.rpow_le_one hd hd₁ (by positivity)) hr₁) ht₁
  have hdata : t * r ≤ rho m r t ^ (m + 3 / 2) :=
    (Real.rpow_inv_le_iff_of_pos hd hρ₀.le hb).mp
      ((le_max_left _ _).trans (le_max_left _ _))
  have hσ : sigma m r t ≤ rho m r t :=
    max_le ((Real.rpow_inv_le_iff_of_pos hd hρ₀.le ha).mpr
      (hdata.trans (Real.rpow_le_rpow_of_exponent_ge hρ₀ hρ₁ (by linarith)))) hρ
  have hrσ : r ≤ sigma m r t := le_max_right _ _
  exact ⟨hrσ, hσ, le_max_right _ _, hρ₁,
    (Real.rpow_inv_le_iff_of_pos hd (hr.le.trans hrσ) ha).mp (le_max_left _ _), hdata⟩

/-- In the more accurate regime, ρ^((m+3/2)/2) ≤ 1/k.
This form of line 2012 avoids inverting the zero data error. -/
theorem accurate_scale {m r t : ℝ} (hm : 5 ≤ m) (hr : 0 < r) (hr₁ : r ≤ 1)
    (ht : 0 ≤ t) (htr : t ≤ r) :
    rho m r t ^ ((m + 3 / 2) / 2) ≤ r := by
  have hb : 0 < m + 3 / 2 := by linarith
  have hrp : r ^ ((m + 3 / 2) / 2) ≤ r :=
    Real.rpow_le_self_of_le_one hr.le hr₁ (by linarith)
  have hu : ((t * r) ^ (m + 3 / 2)⁻¹) ^ ((m + 3 / 2) / 2) ≤ r := by
    rw [← Real.rpow_mul (mul_nonneg ht hr.le),
      show (m + 3 / 2)⁻¹ * ((m + 3 / 2) / 2) = (1 / 2 : ℝ) by field_simp]
    calc
      _ ≤ (r ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg ht hr.le)
          (by rw [sq]; exact mul_le_mul_of_nonneg_right htr hr.le) (by norm_num)
      _ = r := by
        rw [← Real.rpow_natCast_mul hr.le,
          show (↑(2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  unfold rho
  rw [max_eq_left ((htr.trans (le_max_right _ _)) : t ≤ max ((t * r) ^ (m + 3 / 2)⁻¹) r)]
  rcases le_total ((t * r) ^ (m + 3 / 2)⁻¹) r with h | h
  · rw [max_eq_right h]; exact hrp
  · rw [max_eq_left h]; exact hu

theorem scale_power {m r t a : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hm : 0 ≤ m) :
    max ((t * r) ^ a⁻¹) r ^ m ≤ (t * r) ^ (m / a) + r ^ m := by
  have hn := mul_nonneg ht hr.le
  rcases le_total ((t * r) ^ a⁻¹) r with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hn _)
  · rw [max_eq_left h, ← Real.rpow_mul hn, mul_comm a⁻¹ m, ← div_eq_mul_inv]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)

theorem scale_rates {m r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hm : 5 ≤ m) :
    (sigma m r t ^ m + t ^ (m + 1 / 2) ≤ psi2 m r⁻¹ t r⁻¹) ∧
    (rho m r t ^ m ≤ psiInf m r⁻¹ t r⁻¹) := by
  have hm' : 0 ≤ m := by linarith
  have hid : (r⁻¹) ^ (-m) = r ^ m := by
    rw [Real.rpow_neg_eq_inv_rpow, inv_inv]
  unfold psi2 psiInf sigma rho
  rw [hid, div_inv_eq_mul]
  constructor
  · linarith only [scale_power (a := m + 1 / 2) hr ht hm']
  · rcases le_total (max ((t * r) ^ (m + 3 / 2)⁻¹) r) t with h | h
    · rw [max_eq_right h]
      linarith only [Real.rpow_nonneg (mul_nonneg ht hr.le) (m / (m + 3 / 2)),
        Real.rpow_nonneg hr.le m]
    · rw [max_eq_left h]
      linarith only [scale_power (a := m + 3 / 2) hr ht hm', Real.rpow_nonneg ht m]

/-- Paying q derivatives at inverse scale u, including fractional q. -/
theorem cutoff_loss {m u A q : ℝ} (hu : 0 < u) (hd : A ≤ u ^ (m + q)) :
    A / u ^ q ≤ u ^ m := by
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hu q), ← Real.rpow_add hu]
  exact hd

/-- Absorb the first-variation error.  The margin is exactly
7/6 − 11/10 = 1/15, not a generic Hölder remainder. -/
theorem absorb_variation {C X H A : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hinterp : X ^ ((11 : ℝ) / 10) ≤ C * H)
    (hsmall : C ^ 2 * X ^ ((1 : ℝ) / 15) ≤ 1 / 2)
    (h : H ≤ C * (A + X ^ ((7 : ℝ) / 6))) :
    H ≤ 2 * C * A := by
  have he : X ^ ((7 : ℝ) / 6) = X ^ ((1 : ℝ) / 15) * X ^ ((11 : ℝ) / 10) := by
    rw [← Real.rpow_add_of_nonneg hX (by norm_num) (by norm_num)]
    norm_num
  rw [he] at h
  exact Absorption.coarse hC hH (Real.rpow_nonneg hX ((1 : ℝ) / 15))
    hinterp (by linarith only [hsmall]) h

/-- The nonlinear loss in the small-error case at 1974. -/
theorem nonlinear_gain {X H Z C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hinterp : X ^ ((11 : ℝ) / 10) ≤ C * H)
    (hz : Z ≤ C * X ^ ((5 : ℝ) / 6)) (hx : X ≤ C * r ^ ((8 : ℝ) / 5)) :
    X * Z / r ≤ C ^ 2 * C ^ ((11 : ℝ) / 15) * r ^ ((13 : ℝ) / 75) * H := by
  have hex : X * X ^ ((5 : ℝ) / 6) =
      X ^ ((11 : ℝ) / 10) * X ^ ((11 : ℝ) / 15) := by
    calc
      _ = X ^ (1 : ℝ) * X ^ ((5 : ℝ) / 6) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg hX zero_le_one (by norm_num),
          ← Real.rpow_add_of_nonneg hX (by norm_num) (by norm_num)]
        norm_num
  have hrx : X ^ ((11 : ℝ) / 15) ≤ C ^ ((11 : ℝ) / 15) * r ^ ((88 : ℝ) / 75) := by
    have h := Real.rpow_le_rpow hX hx (show (0 : ℝ) ≤ 11 / 15 by norm_num)
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le] at h
    norm_num at h ⊢
    exact h
  have hrr : r ^ ((88 : ℝ) / 75) = r ^ ((13 : ℝ) / 75) * r := by
    rw [← Real.rpow_add_one hr.ne']
    norm_num
  rw [div_le_iff₀ hr]
  calc
    _ ≤ X * (C * X ^ ((5 : ℝ) / 6)) := mul_le_mul_of_nonneg_left hz hX
    _ = C * (X ^ ((11 : ℝ) / 10) * X ^ ((11 : ℝ) / 15)) := by rw [← hex]; ring
    _ ≤ C * ((C * H) * (C ^ ((11 : ℝ) / 15) * r ^ ((88 : ℝ) / 75))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hinterp hrx (Real.rpow_nonneg hX _) (mul_nonneg hC.le hH)) hC.le
    _ = _ := by rw [hrr]; ring

/-- Geometric data required at lines 1943–1955 and 1998–2004.
All three estimates are uniform over the chosen media. -/
structure CoarseInput (m r t H X Z C : ℝ) : Prop where
  interpolation : X ^ ((11 : ℝ) / 10) ≤ C * H
  small : C ^ 2 * X ^ ((1 : ℝ) / 15) ≤ 1 / 2
  variation : H ≤ C * (t * r + t ^ (m + 1) + X ^ ((7 : ℝ) / 6))
  cut₂ : ∀ u : ℝ, 0 < u → u ≤ 1 →
    X ≤ C * (t * r / u ^ ((1 : ℝ) / 2) + t ^ (m + 1 / 2) + H + u ^ m)
  cutMax : ∀ u : ℝ, 0 < u → u ≤ 1 →
    Z ≤ C * (t * r / u ^ ((3 : ℝ) / 2) + H / u ^ ((1 : ℝ) / 2) + t ^ (m + 1) / u + u ^ m)

/-- Output of the large-error branch at the two scales. -/
theorem coarse_bounds {m r t H X Z C σ ρ : ℝ} (hm : 5 ≤ m)
    (hr : 0 < r) (ht : 0 ≤ t) (hH : 0 ≤ H) (hX : 0 ≤ X) (hC : 0 < C)
    (hs : Scales m r t σ ρ) (h : CoarseInput m r t H X Z C) :
    X ≤ C * (2 + 2 * C) * (σ ^ m + t ^ (m + 1 / 2)) ∧
    Z ≤ C * (3 + 4 * C) * ρ ^ m := by
  have hσ := hr.trans_le hs.rσ
  have hρ := hσ.trans_le hs.σρ
  have ht₁ := hs.tρ.trans hs.ρ₁
  have hσ₁ := hs.σρ.trans hs.ρ₁
  have hh := absorb_variation hC.le hX hH h.interpolation h.small h.variation
  constructor
  · have ha : t * r ≤ σ ^ m :=
      hs.data₂.trans (Real.rpow_le_rpow_of_exponent_ge hσ hσ₁ (by linarith))
    have hb : t ^ (m + 1) ≤ t ^ (m + 1 / 2) :=
      Real.rpow_le_rpow_of_exponent_ge' ht ht₁ (by linarith) (by linarith)
    have hH₂ := hh.trans (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity))
    apply (h.cut₂ σ hσ hσ₁).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith only [hH₂, cutoff_loss hσ hs.data₂, Real.rpow_nonneg ht (m + 1 / 2)]
  · have ha : t * r ≤ ρ ^ (m + 1 / 2) :=
      hs.dataInf.trans (Real.rpow_le_rpow_of_exponent_ge hρ hs.ρ₁ (by linarith))
    have hb : t ^ (m + 1) ≤ ρ ^ (m + 1) :=
      Real.rpow_le_rpow ht hs.tρ (by linarith)
    have hd : t ^ (m + 1) ≤ ρ ^ (m + 1 / 2) :=
      hb.trans (Real.rpow_le_rpow_of_exponent_ge hρ hs.ρ₁ (by linarith))
    have hH₂ := hh.trans (mul_le_mul_of_nonneg_left (add_le_add ha hd) (by positivity))
    have hH₃ : H / ρ ^ ((1 : ℝ) / 2) ≤ 4 * C * ρ ^ m := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hρ _), mul_assoc (4 * C), ← Real.rpow_add hρ]
      linarith only [hH₂]
    have htρ : t ^ (m + 1) / ρ ≤ ρ ^ m := by
      simpa only [Real.rpow_one] using cutoff_loss hρ hb
    apply (h.cutMax ρ hρ hs.ρ₁).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith only [cutoff_loss hρ hs.dataInf, hH₃, htρ]

def fineCost (m C b : ℝ) := C * (4 * C + 4 * C ^ 2 * b ^ m + 1)

/-- Small-error branch. b = 1/c₁ where R = c₁ k in line 1977.
The independent c is used in R = c/ρ for the maximum norm.
The coefficient B can depend on c. No target rate is assumed. -/
structure FineInput (m r t H X Z C b c B : ℝ) : Prop where
  interpolation : X ^ ((11 : ℝ) / 10) ≤ C * H
  supInterpolation : Z ≤ C * X ^ ((5 : ℝ) / 6)
  preliminary : X ≤ C * r ^ ((8 : ℝ) / 5)
  small : C * (C ^ 2 * C ^ ((11 : ℝ) / 15) * r ^ ((13 : ℝ) / 75)) ≤ 1 / 2
  stationary : H ≤ C * (t * r + X * Z / r + r ^ ((1 : ℝ) / 2) * X)
  cut₂ : ∀ u : ℝ, 0 < u → u ≤ 1 → X ≤ C * (H / u ^ ((1 : ℝ) / 2) + u ^ m)
  cutoffAdmissible : b * r ≤ 1
  cutoffSmall : 4 * C ^ 2 ≤ b ^ ((1 : ℝ) / 2)
  smallMax : C * (c ^ ((3 : ℝ) / 2) * fineCost m C b + c ^ ((3 : ℝ) / 2) + c) ≤ 1 / 2
  prior : Z ≤ B * c ^ m
  cutMax : ∀ u : ℝ, 0 < u → u ≤ c →
    Z ≤ B * (t * r / u ^ ((3 : ℝ) / 2) + H / u ^ ((1 : ℝ) / 2) + u ^ m) +
      C * (c ^ ((3 : ℝ) / 2) * X / (r * u ^ ((3 : ℝ) / 2)) +
        (c * r / u) ^ ((3 : ℝ) / 2) + c * r / u) * Z

/-- Both absorptions in 1974–1977 with an explicit admissible cutoff. -/
theorem fine_energy {m r t H X Z C b c B : ℝ}
    (hr : 0 < r) (hH : 0 ≤ H) (hX : 0 ≤ X) (hC : 0 < C) (hb : 0 < b)
    (h : FineInput m r t H X Z C b c B) :
    H ≤ 4 * C * (t * r) + 4 * C ^ 2 * b ^ m * r ^ (m + 1 / 2) := by
  have hn := nonlinear_gain hC hr hX hH h.interpolation h.supInterpolation h.preliminary
  have hs := mul_le_mul_of_nonneg_right h.small hH
  have hnl : 2 * C * (X * Z / r) ≤ H := by
    linarith only [mul_le_mul_of_nonneg_left hn hC.le, hs]
  have h₂ := h.cut₂ (b * r) (mul_pos hb hr) h.cutoffAdmissible
  rw [Real.mul_rpow hb.le hr.le, Real.mul_rpow hb.le hr.le] at h₂
  have hb' := Real.rpow_pos_of_pos hb ((1 : ℝ) / 2)
  have hr' := Real.rpow_pos_of_pos hr ((1 : ℝ) / 2)
  have he : r ^ ((1 : ℝ) / 2) * X ≤
      C * (H / b ^ ((1 : ℝ) / 2) + b ^ m * r ^ (m + 1 / 2)) := by
    apply (mul_le_mul_of_nonneg_left h₂ hr'.le).trans_eq
    rw [Real.rpow_add hr]
    field_simp
    <;> ring
  have h₃ := Absorption.fine hC.le (div_nonneg hH hb'.le)
    h.stationary hnl he (mul_div_cancel₀ H hb'.ne') h.cutoffSmall
  simpa only [mul_assoc] using h₃

/-- At any inverse cutoff u satisfying the data and wavelength constraints,
the previous bound for H can pay the half derivative. -/
theorem fine_scaled_energy {m r t H C b u : ℝ} (hm : 5 ≤ m)
    (hr : 0 < r) (hC : 0 < C) (hb : 0 < b) (hru : r ≤ u)
    (hd : t * r ≤ u ^ (m + 1 / 2))
    (he : H ≤ 4 * C * (t * r) + 4 * C ^ 2 * b ^ m * r ^ (m + 1 / 2)) :
    H / u ^ ((1 : ℝ) / 2) ≤ (4 * C + 4 * C ^ 2 * b ^ m) * u ^ m := by
  have hu := hr.trans_le hru
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hu _), mul_assoc, ← Real.rpow_add hu, add_mul]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hru (by linarith)) (by positivity)))

/-- No loss at m=5. This proves the positive margin in lines 2012–2017. -/
theorem accurate_error {m r ρ N X : ℝ} (hm : 5 ≤ m)
    (hr : 0 < r) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hN : 0 ≤ N)
    (hscale : ρ ^ ((m + 3 / 2) / 2) ≤ r) (hx : X ≤ N * ρ ^ m) :
    X / (r * ρ ^ ((3 : ℝ) / 2)) ≤ N * ρ ^ ((2 * m - 9) / 4) := by
  rw [div_le_iff₀ (by positivity)]
  apply hx.trans
  calc
    _ = N * ρ ^ ((2 * m - 9) / 4) * (ρ ^ ((m + 3 / 2) / 2) * ρ ^ ((3 : ℝ) / 2)) := by
      rw [mul_assoc N, ← Real.rpow_add hρ, ← Real.rpow_add hρ,
        show (2 * m - 9) / 4 + ((m + 3 / 2) / 2 + 3 / 2) = m by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hscale (by positivity)) (by positivity)

/-- Full maximum-norm absorption and L² cutoff in the small-error branch. -/
theorem fine_bounds {m r t H X Z C b c B σ ρ : ℝ} (hm : 5 ≤ m)
    (hr : 0 < r) (hH : 0 ≤ H) (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hC : 0 < C)
    (hb : 0 < b) (hc : 0 < c) (hB : 0 < B) (hs : Scales m r t σ ρ)
    (hscale : ρ ^ ((m + 3 / 2) / 2) ≤ r)
    (h : FineInput m r t H X Z C b c B) :
    X ≤ fineCost m C b * σ ^ m ∧
    Z ≤ 2 * B * (2 + 4 * C + 4 * C ^ 2 * b ^ m) * ρ ^ m := by
  have hσ := hr.trans_le hs.rσ
  have hρ := hσ.trans_le hs.σρ
  have hN : 0 ≤ fineCost m C b := by unfold fineCost; positivity
  have hh := fine_energy hr hH hX hC hb h
  have hx : X ≤ fineCost m C b * σ ^ m := by
    have h₁ := fine_scaled_energy hm hr hC hb hs.rσ hs.data₂ hh
    apply (h.cut₂ σ hσ (hs.σρ.trans hs.ρ₁)).trans
    unfold fineCost
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith only [h₁]
  refine ⟨hx, ?_⟩
  have hrρ := hs.rσ.trans hs.σρ
  have hXρ := hx.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hσ.le hs.σρ (by linarith)) hN)
  have hY := accurate_error hm hr hρ hs.ρ₁ hN hscale hXρ
  have hY' := hY.trans (mul_le_of_le_one_right hN
    (Real.rpow_le_one hρ.le hs.ρ₁ (by linarith)))
  rcases le_total ρ c with hρc | hcρ
  · have hu : c * r / ρ ≤ c :=
      (div_le_iff₀ hρ).mpr (mul_le_mul_of_nonneg_left hrρ hc.le)
    have hu' := Real.rpow_le_rpow (show 0 ≤ c * r / ρ by positivity) hu
      (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    have hterm : c ^ ((3 : ℝ) / 2) * X / (r * ρ ^ ((3 : ℝ) / 2)) ≤
        c ^ ((3 : ℝ) / 2) * fineCost m C b := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hY' (by positivity)
    have hcoef := (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hterm hu') hu) hC.le).trans
      h.smallMax
    have h₁ := fine_scaled_energy hm hr hC hb hrρ
      (hs.dataInf.trans (Real.rpow_le_rpow_of_exponent_ge hρ hs.ρ₁ (by linarith))) hh
    have h₂ := add_le_add (cutoff_loss hρ hs.dataInf) h₁
    have hz := Absorption.maximum hZ (h.cutMax ρ hρ hρc) (by linarith only [hcoef])
    linarith only [hz, mul_le_mul_of_nonneg_left h₂ hB.le]
  · have h₁ := h.prior.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc.le hcρ (show 0 ≤ m by linarith)) hB.le)
    apply h₁.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_comm 2, mul_assoc B]
    exact le_mul_of_one_le_right hB.le (by
      linarith only [hC, show 0 ≤ 4 * C ^ 2 * b ^ m by positivity])

/-- All constants in this expression depend only on the a priori choices,
not on the data. C is shared across the estimates by enlargement. -/
def singleCost (m C b B : ℝ) :=
  max (max (C * (2 + 2 * C)) (C * (3 + 4 * C)))
      (max (fineCost m C b) (2 * B * (2 + 4 * C + 4 * C ^ 2 * b ^ m)))

theorem singleCost_nonneg {m C b B : ℝ} (hC : 0 < C) :
    0 ≤ singleCost m C b B :=
  (show 0 ≤ C * (2 + 2 * C) by positivity).trans
    ((le_max_left _ _).trans (le_max_left _ _))

/-- Join the two error regimes. This is uniform in t, including t=0.
A priori treatment of bounded k and large t is separated below. -/
theorem local_single {m r t H X Z C b c B : ℝ} (hm : 5 ≤ m) (hr : 0 < r) (hr₁ : r ≤ 1)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hH : 0 ≤ H) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hC : 0 < C) (hb : 0 < b) (hc : 0 < c) (hB : 0 < B)
    (coarse : r ≤ t → CoarseInput m r t H X Z C)
    (fine : t < r → FineInput m r t H X Z C b c B) :
    X ≤ singleCost m C b B * psi2 m r⁻¹ t r⁻¹ ∧
    Z ≤ singleCost m C b B * psiInf m r⁻¹ t r⁻¹ := by
  have hs := chosen_scales hm hr hr₁ ht ht₁
  have hσ := hr.trans_le hs.rσ
  have hρ := hσ.trans_le hs.σρ
  have hscale := scale_rates hr ht hm
  have hn : 0 ≤ singleCost m C b B := singleCost_nonneg hC
  have h₁ : 0 ≤ sigma m r t ^ m + t ^ (m + 1 / 2) :=
    add_nonneg (Real.rpow_nonneg hσ.le _) (Real.rpow_nonneg ht _)
  have h₂ : 0 ≤ rho m r t ^ m := Real.rpow_nonneg hρ.le _
  rcases le_or_gt r t with hrt | htr
  · obtain ⟨hx, hz⟩ := coarse_bounds hm hr ht hH hX hC hs (coarse hrt)
    exact ⟨hx.trans (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) hscale.1 h₁ hn),
      hz.trans (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) hscale.2 h₂ hn)⟩
  · obtain ⟨hx, hz⟩ := fine_bounds hm hr hH hX hZ hC hb hc hB hs
      (accurate_scale hm hr hr₁ ht htr.le) (fine htr)
    have hσ' : sigma m r t ^ m ≤ psi2 m r⁻¹ t r⁻¹ :=
      (le_add_of_nonneg_right (Real.rpow_nonneg ht (m + 1 / 2))).trans hscale.1
    exact ⟨hx.trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hσ'
        (Real.rpow_nonneg hσ.le _) hn),
      hz.trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) hscale.2 h₂ hn)⟩

/-- Transfer from a local frequency k to a larger reference K and cutoff Q. -/
theorem rate_transfer {m k K Q t δ p a D : ℝ}
    (hk : 0 < k) (hK : 0 < K) (hQ : 0 < Q) (ht : 0 ≤ t) (htδ : t ≤ δ)
    (hD : 1 ≤ D) (hKk : K ≤ D * k) (hQk : Q ≤ D * k)
    (hp : 0 ≤ p) (hpm : p ≤ m) (ha : 0 ≤ a) :
    (t / k) ^ p + t ^ a + k ^ (-m) ≤ D ^ m * ((δ / K) ^ p + δ ^ a + Q ^ (-m)) := by
  have hd : 0 < D := by linarith
  have hm := hp.trans hpm
  have hδ := ht.trans htδ
  have hr : t / k ≤ D * (δ / K) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hk hK]
    exact (mul_le_mul htδ hKk hK.le hδ).trans_eq (by ring)
  have h₁ : (t / k) ^ p ≤ D ^ m * (δ / K) ^ p := by
    apply (Real.rpow_le_rpow (div_nonneg ht hk.le) hr hp).trans
    rw [Real.mul_rpow hd.le (div_nonneg hδ hK.le)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hD hpm)
      (Real.rpow_nonneg (div_nonneg hδ hK.le) _)
  have h₂ := (Real.rpow_le_rpow ht htδ ha).trans
    (le_mul_of_one_le_left (Real.rpow_nonneg hδ a) (Real.one_le_rpow hD hm))
  have h₃ : k ^ (-m) ≤ D ^ m * Q ^ (-m) := by
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow,
      ← Real.mul_rpow hd.le (inv_nonneg.mpr hQ.le)]
    apply Real.rpow_le_rpow (inv_nonneg.mpr hk.le) _ hm
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hk hQ, one_mul]
    exact hQk
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add h₁ h₂) h₃

theorem paired_transfer {m k K Q t δ X Z D A : ℝ} (hm : 5 ≤ m)
    (hk : 0 < k) (hK : 0 < K) (hQ : 0 < Q) (ht : 0 ≤ t) (htδ : t ≤ δ)
    (hD : 1 ≤ D) (hKk : K ≤ D * k) (hQk : Q ≤ D * k) (hA : 0 ≤ A)
    (h : X ≤ A * psi2 m k t k ∧ Z ≤ A * psiInf m k t k) :
    X ≤ A * D ^ m * psi2 m K δ Q ∧ Z ≤ A * D ^ m * psiInf m K δ Q := by
  have hm' : 0 < m := by linarith
  have h₂ : m / (m + 1 / 2) ≤ m :=
    div_le_self hm'.le (by linarith)
  have hInf : m / (m + 3 / 2) ≤ m :=
    div_le_self hm'.le (by linarith)
  constructor
  · apply h.1.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (rate_transfer hk hK hQ ht htδ hD hKk hQk (by positivity) h₂ (by positivity)) hA
  · apply h.2.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (rate_transfer hk hK hQ ht htδ hD hKk hQk (by positivity) hInf hm'.le) hA

/-- Theorem 1.2, line 2018. This version is conditional on the geometric
and analytic estimates collected in CoarseInput and FineInput. -/
theorem singlemain {m K k t H X Z C b c B : ℝ} (hm : 5 ≤ m) (hK : 2 ≤ K)
    (hk : k ∈ Set.Icc (K / 2) K) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hH : 0 ≤ H) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hC : 0 < C) (hb : 0 < b) (hc : 0 < c) (hB : 0 < B)
    (coarse : k⁻¹ ≤ t → CoarseInput m k⁻¹ t H X Z C)
    (fine : t < k⁻¹ → FineInput m k⁻¹ t H X Z C b c B) :
    X ≤ singleCost m C b B * (2 : ℝ) ^ m * psi2 m K t K ∧
    Z ≤ singleCost m C b B * (2 : ℝ) ^ m * psiInf m K t K := by
  have hk₁ : 1 ≤ k := by linarith [hk.1]
  have hk₀ : 0 < k := by linarith
  have hK₀ : 0 < K := by linarith
  have h := local_single hm (inv_pos.mpr hk₀) (inv_le_one_of_one_le₀ hk₁)
    ht ht₁ hH hX hZ hC hb hc hB coarse fine
  rw [inv_inv] at h
  have hcmp : K ≤ 2 * k := by linarith [hk.1]
  exact paired_transfer hm hk₀ hK₀ hK₀ ht le_rfl (by norm_num) hcmp hcmp
    (singleCost_nonneg hC) h

/-- A priori branch in lines 1921 and 1988. If t ≥ t₀ or K ≤ K₀,
the corresponding term of each rate is bounded below uniformly. -/
theorem prior_branch {m K K₀ t t₀ A X Z : ℝ} (hm : 5 ≤ m) (hK : 0 < K)
    (ht : 0 ≤ t) (ht₀ : 0 < t₀) (hA : 0 ≤ A)
    (h : t₀ ≤ t ∨ K ≤ K₀)
    (hx : X ≤ A * min (t₀ ^ (m + 1 / 2)) (K₀ ^ (-m)))
    (hz : Z ≤ A * min (t₀ ^ m) (K₀ ^ (-m))) :
    X ≤ A * psi2 m K t K ∧ Z ≤ A * psiInf m K t K := by
  have bound (p a : ℝ) (ha : 0 ≤ a) :
      min (t₀ ^ a) (K₀ ^ (-m)) ≤ (t / K) ^ p + t ^ a + K ^ (-m) := by
    have h₁ := Real.rpow_nonneg (div_nonneg ht hK.le) p
    rcases h with h₀ | h₀
    · exact (min_le_left _ _).trans ((Real.rpow_le_rpow ht₀.le h₀ ha).trans
        ((le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right (Real.rpow_nonneg hK.le _))))
    · apply (min_le_right _ _).trans
      have he : K₀ ^ (-m) ≤ K ^ (-m) := by
        rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow]
        have hi := one_div_le_one_div_of_le hK h₀
        rw [one_div, one_div] at hi
        exact Real.rpow_le_rpow (inv_nonneg.mpr (hK.le.trans h₀)) hi (by linarith)
      exact he.trans (le_add_of_nonneg_left (add_nonneg h₁ (Real.rpow_nonneg ht a)))
  exact ⟨hx.trans (mul_le_mul_of_nonneg_left (bound _ _ (by linarith)) hA),
         hz.trans (mul_le_mul_of_nonneg_left (bound _ _ (by linarith)) hA)⟩

/-- The normalized mean error used at line 2021. -/
theorem point_of_mean {K δ : ℝ} {e : ℝ → ℝ} (hK : 0 < K)
    (hc : ContinuousOn e (Set.Icc (K / 2) K))
    (hmean : 2 / K * (∫ x in K / 2..K, e x) ≤ δ) :
    ∃ k ∈ Set.Icc (K / 2) K, e k ≤ δ := by
  by_contra! h
  have h₀ : K / 2 < K := by linarith
  have h₁ := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => δ) h₀ continuousOn_const hc
    (fun x hx => (h x ⟨hx.1.le, hx.2⟩).le)
    ⟨K, ⟨h₀.le, le_rfl⟩, h K ⟨h₀.le, le_rfl⟩⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
  have h₂ := mul_lt_mul_of_pos_left h₁ (show 0 < 2 / K by positivity)
  have he : 2 / K * ((K - K / 2) * δ) = δ := by field_simp <;> ring
  rw [he] at h₂
  exact (not_lt_of_ge hmean) h₂

/-- The exponential low-frequency term absorbs even the extra Q of the
L∞ estimate. N can be any natural number ≥ m+1. -/
theorem exponential_tail {m Q a : ℝ} {N : ℕ} (hQ : 1 ≤ Q) (ha : 0 < a)
    (hN : m + 1 ≤ (N : ℝ)) :
    Q * Real.exp (-(a * Q)) ≤ (N.factorial : ℝ) / a ^ N * Q ^ (-m) := by
  have hq : 0 < Q := by linarith
  have hn : 0 < (N.factorial : ℝ) := by positivity
  have h₁ := Real.pow_div_factorial_le_exp (a * Q) (mul_nonneg ha.le hq.le) N
  rw [div_le_iff₀ hn, mul_pow] at h₁
  have h₂ := Real.rpow_le_rpow_of_exponent_le hQ hN
  rw [Real.rpow_add_one hq.ne', Real.rpow_natCast] at h₂
  have h₃ := (mul_le_mul_of_nonneg_left h₂ (pow_nonneg ha.le N)).trans h₁
  have hp := Real.rpow_pos_of_pos hq m
  rw [Real.exp_neg, Real.rpow_neg hq.le]
  rw [mul_comm a Q] at h₃
  field_simp
  <;> linarith only [h₃]

/-- Theorem 1.2, lines 2020–2029. In the far-cutoff branch, L₂ and L∞
are estimates of the two low-frequency norms in (2025). No far-cutoff
estimate of X or Z with the target rate is assumed. -/
theorem band {m K Q δ a A D X Z : ℝ} {N : ℕ} {e : ℝ → ℝ}
    (hm : 5 ≤ m) (hK : 2 ≤ K) (hQ : K ≤ Q) (hD : 1 ≤ D)
    (hA : 0 < A) (ha : 0 < a) (hN : m + 1 ≤ (N : ℝ)) (hδ : 0 ≤ δ)
    (hc : ContinuousOn e (Set.Icc (K / 2) K))
    (he : ∀ k ∈ Set.Icc (K / 2) K, 0 ≤ e k)
    (hmean : 2 / K * (∫ x in K / 2..K, e x) ≤ δ)
    (hs : ∀ k ∈ Set.Icc (K / 2) K,
      X ≤ A * psi2 m K (e k) K ∧ Z ≤ A * psiInf m K (e k) K)
    (hfar : D * K ≤ Q → ∃ l z : ℝ,
      0 ≤ l ∧ 0 ≤ z ∧ l + z / Q ≤ A * Real.exp (-(a * Q)) ∧
      X ≤ l + A * Q ^ (-m) ∧ Z ≤ z + A * Q ^ (-m)) :
    let C := max (A * D ^ m) (A * ((N.factorial : ℝ) / a ^ N + 1))
    X ≤ C * psi2 m K δ Q ∧ Z ≤ C * psiInf m K δ Q := by
  dsimp only
  have hK₀ : 0 < K := by linarith
  have hQ₁ : 1 ≤ Q := by linarith
  have hQ₀ := hK₀.trans_le hQ
  have h₂ : Q ^ (-m) ≤ psi2 m K δ Q := by
    unfold psi2
    exact le_add_of_nonneg_left (by positivity)
  have hInf : Q ^ (-m) ≤ psiInf m K δ Q := by
    unfold psiInf
    exact le_add_of_nonneg_left (by positivity)
  have h₀ := Real.rpow_nonneg hQ₀.le (-m)
  rcases lt_or_ge Q (D * K) with hq | hq
  · obtain ⟨k, hk, ht⟩ := point_of_mean hK₀ hc hmean
    have h := paired_transfer hm hK₀ hK₀ hQ₀ (he k hk) ht hD
      (le_mul_of_one_le_left hK₀.le hD) hq.le hA.le (hs k hk)
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h₀.trans h₂)),
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h₀.trans hInf))⟩
  · obtain ⟨l, z, hl, hz, hlow, hx, hz'⟩ := hfar hq
    have he₀ := mul_le_mul_of_nonneg_left (exponential_tail hQ₁ ha hN) hA.le
    have hu := mul_le_mul_of_nonneg_right hlow hQ₀.le
    rw [add_mul, div_mul_cancel₀ _ hQ₀.ne'] at hu
    have hl' := le_mul_of_one_le_right hl hQ₁
    have hX : X ≤ A * ((N.factorial : ℝ) / a ^ N + 1) * Q ^ (-m) := by
      linarith only [hx, hl', hu, he₀, hz]
    have hZ : Z ≤ A * ((N.factorial : ℝ) / a ^ N + 1) * Q ^ (-m) := by
      linarith only [hz', hu, he₀, mul_nonneg hl hQ₀.le]
    have hmax : 0 ≤ max (A * D ^ m) (A * ((N.factorial : ℝ) / a ^ N + 1)) :=
      (show 0 ≤ A * ((N.factorial : ℝ) / a ^ N + 1) by positivity).trans (le_max_right _ _)
    exact ⟨hX.trans (mul_le_mul (le_max_right _ _) h₂ h₀ hmax),
      hZ.trans (mul_le_mul (le_max_right _ _) hInf h₀ hmax)⟩

#print axioms psi2_mono
#print axioms psiInf_mono
#print axioms chosen_scales
#print axioms accurate_scale
#print axioms scale_power
#print axioms scale_rates
#print axioms cutoff_loss
#print axioms absorb_variation
#print axioms nonlinear_gain
#print axioms coarse_bounds
#print axioms fine_energy
#print axioms fine_scaled_energy
#print axioms accurate_error
#print axioms fine_bounds
#print axioms singleCost_nonneg
#print axioms local_single
#print axioms rate_transfer
#print axioms paired_transfer
#print axioms singlemain
#print axioms prior_branch
#print axioms point_of_mean
#print axioms exponential_tail
#print axioms band

end Helmholtz.Simple
end
