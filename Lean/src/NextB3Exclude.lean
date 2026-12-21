import NextB3Angle

/-! Convert a uniform lower bound on the first two derivatives
into the lower bound used for nonstationary integration. This proof
uses no continuous, globally defined lift of the two endpoints. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1300000

variable {f : ℝ → ℝ} {H L η c d t r : ℝ} {F : Optics} {q : PairX}

theorem hess_change (hf : Controlled 3 H f) (x y : ℝ) :
    |d2 f x - d2 f y| ≤ H*|x-y| := by
  have hh := ctrl_d2 hf
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => ctrl_diff hh z) (fun z _ => (ctrl_next hh).value z)
    (mem_univ y) (mem_univ x)

theorem signed_secant (hf : Controlled 3 H f) {x y : ℝ} (hxy : x < y)
    (hs : ∀ z ∈ Ioo x y, c ≤ d2 f z) :
    c*(y-x) ≤ deriv f y-deriv f x := by
  have hg := ctrl_next hf
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (deriv f) hxy hg.cont.continuousOn
    (fun z _ => (ctrl_diff hg z).differentiableWithinAt)
  have hv : d2 f z = (deriv f y-deriv f x)/(y-x) := by
    simpa only [d2,slope_def_field] using he
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp ((hs z hz).trans_eq hv)

theorem zero_near_pos (hf : Controlled 3 H f) (hr : 0 < r)
    (hv : |deriv f t| ≤ c*r) (hs : c+H*r ≤ d2 f t) :
    ∃ x, |x-t| ≤ r ∧ deriv f x = 0 := by
  have hH := (norm_nonneg _).trans (hf.value 0)
  have hg (z : ℝ) (hz : z ∈ Ioo (t-r) (t+r)) : c ≤ d2 f z := by
    have hh := (hess_change hf z t).trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr (show -r ≤ z-t ∧ z-t ≤ r from ⟨by linarith [hz.1],by linarith [hz.2]⟩)) hH)
    linarith [(abs_le.mp hh).1]
  have hl := signed_secant hf (show t-r < t by linarith)
    (fun z hz => hg z ⟨hz.1,by linarith [hz.2]⟩)
  have hu := signed_secant hf (show t < t+r by linarith)
    (fun z hz => hg z ⟨by linarith [hz.1],hz.2⟩)
  have h0 : (0:ℝ) ∈ Icc (deriv f (t-r)) (deriv f (t+r)) :=
    ⟨by linarith [(abs_le.mp hv).2],by linarith [(abs_le.mp hv).1]⟩
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc (show t-r ≤ t+r by linarith)
    (ctrl_next hf).cont.continuousOn h0
  exact ⟨x,abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,hx'⟩

theorem zero_near (hf : Controlled 3 H f) (hr : 0 < r)
    (hv : |deriv f t| ≤ c*r) (hs : c+H*r ≤ |d2 f t|) :
    ∃ x, |x-t| ≤ r ∧ deriv f x = 0 := by
  rcases le_total 0 (d2 f t) with h|h
  · rw [abs_of_nonneg h] at hs
    exact zero_near_pos hf hr hv hs
  rw [abs_of_nonpos h] at hs
  have hσ : |(-1:ℝ)| = 1 := by norm_num
  have h₁ := scale_d (-1) (ctrl_diff hf)
  have h₂ := scale_d2 (-1) hf.down
  obtain ⟨x,hx,he⟩ := zero_near_pos (f:=scaleBy (-1) f) (t:=t) (c:=c)
    (ctrl_sign hσ hf) hr (by simpa [h₁,scaleBy] using hv) (by simpa [h₂,scaleBy] using hs)
  exact ⟨x,hx,by simpa [h₁,scaleBy] using he⟩

def OnlyEnds (F : Optics) (q : PairX) (L : ℝ) :=
  ∀ t, deriv (reducedPhase F q) t = 0 → ∃ e, chord L (F.endpoint q e) t = 0

theorem exclude_constant (hL : 0 < L) (hη : 0 < η) (hc : 0 < c) (hH : 0 < H) :
    ∃ d, 0 < d ∧ ∀ (F : Optics) (q : PairX), Controlled 3 H (reducedPhase F q) →
      (∀ t, c ≤ pairSize (reducedPhase F q) t) → OnlyEnds F q L → Excludes F q L η d := by
  let r := min (η*L/2/π) (c/4/H)
  have hπ := Real.pi_pos
  have hr : 0 < r := by unfold r; positivity
  have h₁ : H*r ≤ c/4 := by rw [mul_comm]; exact (le_div_iff₀ hH).mp (min_le_right _ _)
  have h₂ : r*π/L ≤ η/2 := by
    rw [div_le_iff₀ hL,show η/2*L=η*L/2 by ring]
    exact (le_div_iff₀ hπ).mp (min_le_left _ _)
  refine ⟨min (c/4) (c/4*r),by positivity,?_⟩
  intro F q hf hp he t ht
  by_contra! hh
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hh
  have h₅ := hp t
  unfold pairSize at h₅
  obtain ⟨x,hx,he'⟩ := zero_near hf hr h₄.le (by linarith)
  obtain ⟨e,he₀⟩ := he x he'
  have hs := (chord_small hL hx t).trans h₂
  rw [sub_add_cancel,chord_comm] at hs
  linarith [ht e,chord_tri L (F.endpoint q e) x t]

#print axioms zero_near
#print axioms exclude_constant
end Helmholtz.Simple.Upper.Adaptive
end
