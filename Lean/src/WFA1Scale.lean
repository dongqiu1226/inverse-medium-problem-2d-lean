import WFA1Iterate
import Helmholtz.P1S4Motion

/-! The actual h^(1/40) gain in the localized differential chain. -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
namespace Helmholtz.WFA1

def loss (h : ℝ) := h ^ (-(39/40:ℝ))

theorem step_size {h : ℝ} (hh : 0 < h) : h * loss h = gap h := by
  unfold gap loss
  rw [sub_eq_add_neg,Real.rpow_add hh,Real.rpow_one]

theorem rapid_factor {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {n M : ℕ}
    (hn : 40*(M+2) ≤ n) : (gap h)^n ≤ h^(M+2) := by
  unfold gap
  rw [←Real.rpow_mul_natCast hh.le,←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge hh h1
  have h' : (40:ℝ)*(M+2) ≤ n := by exact_mod_cast hn
  push_cast
  linarith

theorem packet_decay {h A B D L : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {n M : ℕ}
    (hn : 40*(M+2) ≤ n) {f d b : Amp} {x u v ξ : Plane}
    (hf : Budget (2*n) (loss h) A f x)
    (hd : Budget (2*n) (loss h) (D*gap h) d x) (hb : Budget (2*n) (loss h) B b x)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hξ : ‖ξ‖ ≤ L) (hD : 0 ≤ D) :
    ‖((advance h u v ξ d b)^[n] f) x‖ ≤
      (iterCost (2*n) D B L)^n * A * h^(M+2) := by
  have ha := hf.bound
  have hB := hb.bound
  have hL := (norm_nonneg ξ).trans hξ
  have hcost : 0 ≤ iterCost (2*n) D B L := by unfold iterCost; positivity
  have hs : h * loss h ≤ 1 := by
    rw [step_size hh]
    exact Real.rpow_le_one hh.le h1 (by norm_num : (0:ℝ) ≤ 1-39/40)
  rw [←step_size hh] at hd
  have he := iter_value n hf hd hb hu hv hξ hh.le hs hD
  rw [step_size hh] at he
  exact he.trans (mul_le_mul_of_nonneg_left (rapid_factor hh h1 hn) (by positivity))

#print axioms step_size
#print axioms rapid_factor
#print axioms packet_decay
end Helmholtz.WFA1
end
