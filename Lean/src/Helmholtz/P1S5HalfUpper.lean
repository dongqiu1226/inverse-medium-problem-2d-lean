import Helmholtz.P1S5Multiplier

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
At a fixed limiting medium the opposite multiplier estimate requires
no uniform choice of the constant. A compact C⁴ cutoff suffices.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S5Symbol
open Helmholtz.Interfaces.RayCompactness Helmholtz.P1RayFourier
open MeasureTheory Filter Metric
open scoped ContDiff
set_option maxHeartbeats 950000

def Scaled (n : Medium) (v w : Contrast) :=
  ∀ᵐ x ∂(volume : Measure Plane), w x = (fourth n x)⁻¹ * v x

def amp (n : Medium) (x : Plane) := (Complex.ofRealCLM (cutoff x)) *
  (Complex.ofRealCLM ((fourth n x)⁻¹))

variable {n : Medium} {v w v' w' : Contrast}

theorem fourth_pos (n : Medium) (x : Plane) : 0 < fourth n x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (n.pos x))

theorem fourth_smooth (hn : ContDiff ℝ 4 n.n) : ContDiff ℝ 4 (fourth n) :=
  (hn.sqrt (fun x => (n.pos x).ne')).sqrt (fun x => (Real.sqrt_pos.mpr (n.pos x)).ne')

theorem amp_symbol (hn : ContDiff ℝ 4 n.n) :
    ∃ D : ℝ, 0 ≤ D ∧ Symbol (amp n) D := by
  have hu : ContDiff ℝ 4 (fun x => (fourth n x)⁻¹) :=
    (fourth_smooth hn).inv (fun x => (fourth_pos n x).ne')
  have hd : ContDiff ℝ 4 (amp n) :=
    (Complex.ofRealCLM.contDiff.comp cutoff.contDiff).mul (Complex.ofRealCLM.contDiff.comp hu)
  have hc : HasCompactSupport (amp n) :=
    (cutoff.hasCompactSupport.comp_left (g:=Complex.ofRealCLM) rfl).mul_right
  let I (j : ℕ) := ∫ y, ‖iteratedFDeriv ℝ j (amp n) y‖
  have hp (j : ℕ) : 0 ≤ I j := integral_nonneg (fun _ => norm_nonneg _)
  exact ⟨∑ j ∈ Finset.range 5, I j, Finset.sum_nonneg (fun j _ => hp j),hd,hc,
    fun j hj => Finset.single_le_sum (f:=I) (fun i _ => hp i) (Finset.mem_range.mpr (by omega))⟩

theorem Scaled.support (hw : Scaled n v w) (hv : Supported v) : Supported w := by
  filter_upwards [hw,hv] with x hx he
  intro h
  rw [hx,he h,mul_zero]

theorem Scaled.sub (hw : Scaled n v w) (hw' : Scaled n v' w') :
    Scaled n (v-v') (w-w') := by
  filter_upwards [hw,hw',Lp.coeFn_sub v v',Lp.coeFn_sub w w'] with x hx hx' he hh
  rw [he,hh,Pi.sub_apply,Pi.sub_apply,hx,hx',mul_sub]

theorem Scaled.complex (hw : Scaled n v w) (hv : Supported v) :
    ∀ᵐ x ∂(volume : Measure Plane), (w x : ℂ) = (v x : ℂ) * amp n x := by
  filter_upwards [hw,hv] with x hx he
  rw [hx]
  rcases lt_or_ge ‖x‖ 1 with h|h
  · have hc : cutoff x = 1 := cutoff.one_of_mem_closedBall (by simpa [mem_closedBall,cutoff] using h.le)
    simp [amp,hc,mul_comm]
  simp [he h]

theorem half_upper (hn : ContDiff ℝ 4 n.n) :
    ∃ C : ℝ, 0 < C ∧ ∀ v w : Contrast, Supported v → Scaled n v w →
      ‖half w‖ ≤ C * ‖half v‖ := by
  obtain ⟨D,hD,hd⟩ := amp_symbol hn
  refine ⟨cost D,cost_pos hD,?_⟩
  intro v w hv hw
  rw [half_norm,half_norm]
  exact half_product (hw.support hv) hv hD hd (hw.complex hv)

#print axioms fourth_pos
#print axioms fourth_smooth
#print axioms amp_symbol
#print axioms Scaled.support
#print axioms Scaled.sub
#print axioms Scaled.complex
#print axioms half_upper
end Helmholtz.P1S5Gain
end
