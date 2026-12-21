import WFC3Lens
import Helmholtz.Instability

/-! TeX 2221–2231. One and the same δ enforces both the strip barrier
and the lower bound on n₀. The signed patches only occupy a small
fraction of the thin plateau. -/
noncomputable section
open Set Helmholtz.Data Helmholtz.Instability.P1Flow
namespace Helmholtz.Instability.Strip

theorem cosh_barrier {t : ℝ} (ht : 0 < t)
    (hs : 1-1/(Real.cosh t)^2 ≤ 1/100) :
    let δ := 2 * (1 - 1/(Real.cosh t)^2)
    0 < δ ∧ δ < 1/8 ∧ 1/(Real.cosh (16*t))^2 < (1-4*δ)^2 := by
  let a := Real.cosh t
  have ha : 1 < a := Real.one_lt_cosh.mpr ht.ne'
  have hp : 0 < a := zero_lt_one.trans ha
  let d := 1 - 1/a^2
  have hd : 0 < d := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  have hu : d ≤ 1/100 := hs
  have he : d ≤ 2*(a-1) := by
    have h : (1-2*(a-1))*a^2 ≤ 1 := by
      nlinarith [mul_nonneg (sq_nonneg (a-1)) (show 0 ≤ 2*a+1 by linarith)]
    have := (le_div_iff₀ (by positivity : 0 < a^2)).mpr h
    unfold d
    linarith
  have double (x : ℝ) : 4*(Real.cosh x - 1) ≤ Real.cosh (2*x) - 1 := by
    rw [Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq x,sq_nonneg (Real.cosh x - 1)]
  have edge : 1+128*d ≤ Real.cosh (16*t) := by
    have h₂ := double t
    have h₄ := double (2*t)
    have h₈ := double (2*(2*t))
    have h₁₆ := double (2*(2*(2*t)))
    rw [show 16*t = 2*(2*(2*(2*t))) by ring]
    change d ≤ 2*(Real.cosh t-1) at he
    linarith only [he,h₂,h₄,h₈,h₁₆]
  have h₀ : 0 < 1 - 8*d := by linarith
  have h₁ : 1/Real.cosh (16*t) < 1 - 8*d := by
    apply (div_lt_iff₀ (Real.cosh_pos _)).mpr
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left edge h₀.le)
    nlinarith [mul_le_mul_of_nonneg_left hu hd.le]
  change 0 < 2*d ∧ 2*d < 1/8 ∧ 1/(Real.cosh (16*t))^2 < (1-4*(2*d))^2
  refine ⟨by positivity,by linarith,?_⟩
  rw [show 1-4*(2*d) = 1-8*d by ring,show 1/(Real.cosh (16*t))^2 = (1/Real.cosh (16*t))^2 by rw [div_pow,one_pow]]
  exact pow_lt_pow_left₀ h₁ (one_div_pos.mpr (Real.cosh_pos _)).le (by decide : (2:ℕ) ≠ 0)

namespace LensData
variable {R P : ℕ} (h : LensData R P)

theorem full_chart : h.model.Chart (axis 0) (axis 1) (-(1/4)) (1/4)
    (width h.w P) (frequency R) := by
  refine ⟨axis_unit _,h.chart.basis,fun z hz => ?_⟩
  rw [Model.InStrip,axis_coord,axis_coord] at hz
  have he : 1 + h.model.r z = profile (frequency R) (z 1) :=
    (lens_eq _ _ _ z).trans (strip_identity horizontal_plateau vertical_plateau
      h.positive _ h.count hz.1 hz.2.le)
  rw [he,axis_coord,profile,one_div,inv_pow]

theorem offcone :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧
      h.model.Channel (axis 0) (axis 1) (-(1/4)) (1/4) (width h.w P/2) (1-4*δ) ∧
      ∀ z ∈ tsupport h.model.χ, 1-δ/2 ≤ 1 + h.model.r z ∧
        ∀ ξ η : ℝ, |ξ| ≤ 1-δ → ξ^2+η^2 = 1 + h.model.r z → Real.sqrt δ ≤ |η| := by
  let t := frequency R * (h.W/2)
  have ht : 0 < t := mul_pos (frequency_pos R) (half_pos h.W_pos)
  let δ := 2 * (1 - 1/(Real.cosh t)^2)
  have hs : 1-1/(Real.cosh t)^2 ≤ 1/100 := by
    let z : Plane := !₂[0,h.W/2]
    have he : 1 + h.model.r z = (Real.cosh t)⁻¹^2 :=
      h.profile_eq (z:=z) (by change (0:ℝ) ∈ Ioo (-(1/4)) (1/4);constructor <;> norm_num)
        (by change |h.W/2| ≤ h.W;rw [abs_of_pos (half_pos h.W_pos)];linarith [h.W_pos])
    have hl : |h.model.r z| ≤ 1/100 := (h.small z).1
    rw [one_div,← inv_pow]
    linarith [(abs_le.mp hl).1]
  obtain ⟨hd,hu,hb⟩ := cosh_barrier ht hs
  change 0 < δ at hd
  change δ < 1/8 at hu
  refine ⟨δ,hd,hu,?_,?_⟩
  · refine h.model.channel_of_chart h.full_chart (axis_unit _)
      (half_lt_self (width_bounds h.positive P).1) (fun z => (h.small z).2) (by linarith) ?_ ?_
    · rw [show frequency R * (width h.w P/2) = 16*t by unfold t W;ring]
      exact hb
    intro z hz
    rw [Model.InStrip,axis_coord,axis_coord]
    exact ⟨(h.patches hz).1,((h.patches hz).2.2.trans_le
      (div_le_div_of_nonneg_right h.W_le (by norm_num)))⟩
  intro z hz
  obtain ⟨hx,_,hy⟩ := h.patches hz
  have hl : 1-δ/2 ≤ 1 + h.model.r z := by
    rw [h.profile_eq hx (by linarith [h.W_pos]),profile,inv_pow,← one_div]
    have hh : Real.cosh (frequency R * z 1) ≤ Real.cosh t := by
      rw [Real.cosh_le_cosh,abs_of_pos ht,abs_mul,abs_of_pos (frequency_pos R)]
      exact mul_le_mul_of_nonneg_left hy.le (frequency_pos R).le
    rw [show 1-δ/2 = 1/(Real.cosh t)^2 by unfold δ;ring]
    exact one_div_le_one_div_of_le (pow_pos (Real.cosh_pos _) 2)
      (pow_le_pow_left₀ (Real.cosh_pos _).le hh 2)
  exact ⟨hl,fun _ _ hξ he => off_axis hd hu hl hξ he⟩

#print axioms full_chart
#print axioms offcone
end LensData
#print axioms cosh_barrier
end Helmholtz.Instability.Strip
end
