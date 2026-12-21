import Helmholtz.P1S4CorePoint
import Helmholtz.P1S4DiagonalTrack

/-! Lemma 4.4, C. A scale-dependent norm of the true
localized propagator suffices for decay along an arbitrary
physical track. The localization fraction may depend on the
whole track, but remains fixed for all decay orders. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile
open scoped Real
namespace Helmholtz.P1S4Local

variable {R D ε : ℝ} {m : ℝ → Plane → ℝ} {b : Symbol} {χ : ℝ → ℝ}

def scaledOp (m : ℝ → Plane → ℝ) (b : Symbol) (χ : ℝ → ℝ) (p : Track R D)
    (κ e t : ℝ) :=
  localized m b χ ((p e).h e) ((p e).L*t) (p e).x (p e).y (κ*(p e).L)

theorem decay_from_norm (hm : Smoothing m) (H : Profile χ) (hb : Pure b)
    (p : Track R D) {κ : ℝ} (hk : 0 < κ)
    (hu : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), missed m b ε e (p e) →
      ‖scaledOp m b χ p κ e (p e).span‖ ≤ C*e^j) :
    decays m b χ ε p := by
  obtain ⟨M,hM,h₁⟩ := core_point hm H hb
  intro N
  obtain ⟨C,hC,h₂⟩ := hu (5*N)
  have ha := P1S4Mean.unit_pos
  refine ⟨M+C/P1S4Mean.unitArea,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₂,(small_parameter p).eventually h₁,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hk)] with e he h₃ h₄ h₅ h₆ hs
  have he' : 0 < e := he
  have hl := (p e).positive
  have hr : 0 < e^N := by positivity
  have hr' : e^N ≤ 1 := pow_le_one₀ he'.le (show e < 1 from h₅).le
  have hd : (p e).h e*(e^N)^2 ≤ κ*(p e).L :=
    (mul_le_of_le_one_right ((p e).small he').le (pow_le_one₀ hr.le hr')).trans
      (mul_le_mul_of_nonneg_right (show e < κ from h₆).le hl.le)
  have h₇ := h₄ (p e).x (p e).y ((p e).time e) _ _ hr hr' hd
  rw [(p e).conversion he'] at h₇
  have h₈ := h₃ hs
  rw [scaledOp,(p e).recover] at h₈
  refine h₇.trans ((add_le_add_right (div_le_div_of_nonneg_right h₈
    (by positivity : 0 ≤ (e^N)^4*P1S4Mean.unitArea)) _).trans_eq ?_)
  rw [mul_comm 5 N,pow_mul,add_mul]
  field_simp

#print axioms decay_from_norm
end Helmholtz.P1S4Local
end
