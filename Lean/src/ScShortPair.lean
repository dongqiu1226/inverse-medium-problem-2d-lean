import ScRayTaylor

/-!
Lemma 4.4, lines 986–1011 and 1029. Explicit scales for
the separation of the two short propagations and for the
nonstationary phase of the frozen product.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Nontrapping.EqualEnergy


def shortMargin (V c : ℝ) := c / (4*c + 16*(1+V+c))
def shortTime (A c : ℝ) := c / (4*(1+A))

variable {x y u v p q : Plane} {V A c t L : ℝ}

theorem positive_margin (hv : 0 ≤ V) (hc : 0 < c) : 0 < shortMargin V c := by
  unfold shortMargin
  positivity

theorem short_acceleration (ha : 0 ≤ A) (hc : 0 < c)
    (ht : |t| ≤ 2*shortTime A c) : A*t^2 ≤ c*|t|/2 := by
  have hp : 0 < 1+A := by positivity
  rw [shortTime,show 2*(c/(4*(1+A))) = (c/2)/(1+A) by
    field_simp [hp.ne'] <;> ring] at ht
  have hs := (le_div_iff₀ hp).mp ht
  have hl : A*|t| ≤ c/2 := by linarith only [hs,abs_nonneg t]
  have h := mul_le_mul_of_nonneg_right hl (abs_nonneg t)
  rw [mul_assoc,← sq,sq_abs] at h
  linarith only [h]

theorem incompatible_scale (hv : 0 ≤ V) (hc : 0 < c) (hL : 0 < L)
    (h0 : c*|t| ≤ 4*(shortMargin V c*L) + c*|t|/2)
    (h1 : L ≤ 2*(shortMargin V c*L)+(1+V+c)*|t|) : False := by
  have h2 : c*|t| ≤ 8*(shortMargin V c*L) := by linarith only [h0]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+V+c)
  have h4 := mul_le_mul_of_nonneg_left h1 hc.le
  have h5 : (4*c + 16*(1+V+c))*shortMargin V c*L = c*L := by
    unfold shortMargin
    field_simp [(by positivity : 4*c + 16*(1+V+c) ≠ 0)]
  linarith only [h3,h4,h5,mul_pos hc hL]

theorem short_linear_separation (hu : ‖u‖ ≤ V)
    (hc : 0 < c) (hn : c ≤ ‖u+v‖)
    (hL : 0 < |t|+‖p‖)
    (h1 : ‖p - t • u‖ ≤ 2*(shortMargin V c*(|t|+‖p‖)) + c*|t|/4)
    (h2 : ‖p + t • v‖ ≤ 2*(shortMargin V c*(|t|+‖p‖)) + c*|t|/4) : False := by
  have hv := (norm_nonneg u).trans hu
  apply incompatible_scale hv hc hL (t := t)
  · calc
      c*|t| ≤ ‖t • (u+v)‖ := by
        rw [norm_smul,Real.norm_eq_abs,mul_comm c]
        exact mul_le_mul_of_nonneg_left hn (abs_nonneg t)
      _ = ‖(p + t • v) - (p - t • u)‖ := by rw [smul_add]; congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith only [h1,h2])
  · have hp : ‖p‖ ≤ ‖p-t • u‖ + ‖t • u‖ := by
      simpa only [sub_add_cancel] using norm_add_le (p-t • u) (t • u)
    rw [norm_smul,Real.norm_eq_abs] at hp
    linarith only [hp,h1,mul_le_mul_of_nonneg_left hu (abs_nonneg t),
      mul_nonneg hc.le (abs_nonneg t)]

theorem endpoint_remainder {e d : ℝ} (h0 : dist x p ≤ e)
    (h1 : dist y q ≤ e) (h : ‖q - p - u‖ ≤ d) : ‖x-y+u‖ ≤ 2*e+d := by
  rw [dist_eq_norm] at h0 h1
  rw [show x-y+u = (x-p)-(y-q)-(q-p-u) by abel]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (by linarith only [h0,h1])) h)


theorem short_pair {m n : Fn} {X Y P Q : ℝ → Plane} {C B a k : ℝ}
    (hd : Differentiable ℝ m) (hd' : Differentiable ℝ n)
    (hb : Bounds m C) (hb' : Bounds n C)
    (hx : solves m X P) (hy : solves n Y Q) (ha : 0 < a)
    (hp : ‖P 0‖ ∈ Icc a B) (hq : ‖Q 0‖ ∈ Icc a B)
    (hk : 0 < k) (hang : k ≤ ‖unitDir (P 0) + unitDir (Q 0)‖) (x y : Plane) (t : ℝ) :
    let c := (2*a/C)*k
    let d := shortMargin (speedCap B C) c
    let τ := shortTime (accelCap B C) c
    let L := |t|+dist x y
    0 < d ∧ 0 < τ ∧ (0 < L → |t| ≤ 2*τ → dist x (X 0) ≤ d*L →
      dist x (Y 0) ≤ d*L → d*L < dist y (X (-t)) ∨ d*L < dist y (Y t)) := by
  let c := (2*a/C)*k
  let d := shortMargin (speedCap B C) c
  let τ := shortTime (accelCap B C) c
  let L := |t|+dist x y
  have hB := (ha.trans_le hp.1).trans_le hp.2
  have hC := zero_lt_one.trans_le hb.one
  have hc : 0 < c := by unfold c; positivity
  have hV : 0 ≤ speedCap B C := by unfold speedCap; positivity
  have hA : 0 ≤ accelCap B C := by unfold accelCap; positivity
  refine ⟨positive_margin hV hc,by unfold shortTime; positivity,?_⟩
  intro hL ht hi hj
  by_contra! h
  have hn : c ≤ ‖velocity m X P 0 + velocity n Y Q 0‖ :=
    angle_to_normal (hb.pos _) (hb'.pos _) (hb.upper _) (hb'.upper _)
      ha hp.1 hq.1 hk hang
  have hs := short_acceleration hA hc ht
  have h1 := endpoint_remainder hi h.1 (ray_taylor hd hb hx hp.2 (-t))
  have h2 := endpoint_remainder hj h.2 (ray_taylor hd' hb' hy hq.2 t)
  rw [neg_smul,← sub_eq_add_neg,neg_sq] at h1
  refine short_linear_separation (speed_uniform hd hb hx hp.2 0) hc hn
    (p := x-y) (t := t) (by rwa [← dist_eq_norm]) ?_ ?_
  · rw [← dist_eq_norm x y]
    exact h1.trans (by linarith only [hs])
  · rw [← dist_eq_norm x y]
    exact h2.trans (by linarith only [hs])

theorem frozen_gradient_gap (hu : ‖u‖ ≤ V) (hc : 0 < c)
    (hn : c ≤ ‖u+v‖) (p : Plane) (t : ℝ) (h : 0 < |t|+‖p‖) :
    shortMargin V c*(|t|+‖p‖) < max ‖p-t • u‖ ‖p+t • v‖ := by
  have hp := mul_nonneg (positive_margin ((norm_nonneg u).trans hu) hc).le h.le
  have hs := mul_nonneg hc.le (abs_nonneg t)
  by_contra! hz
  obtain ⟨h1,h2⟩ := max_le_iff.mp hz
  exact short_linear_separation hu hc hn h (by linarith only [h1,hp,hs])
    (by linarith only [h2,hp,hs])

#print axioms positive_margin
#print axioms short_acceleration
#print axioms incompatible_scale
#print axioms short_linear_separation
#print axioms endpoint_remainder
#print axioms short_pair
#print axioms frozen_gradient_gap

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
