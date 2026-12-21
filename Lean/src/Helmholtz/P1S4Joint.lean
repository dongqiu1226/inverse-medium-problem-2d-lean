import Helmholtz.P1S4Principal
import Helmholtz.P1S4Amplitude
import Helmholtz.P1S4Smooth
import Helmholtz.P1S4Momentum

/-! Lemma 4.4, C. Smoothness of the joint symbol in both independent
positive medium values, the position and the momentum. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Data Helmholtz.ShortSymbol
open Helmholtz.P1S4Regular Helmholtz.P1S4Circle
open scoped ContDiff
namespace Helmholtz.P1S4Joint

abbrev Parameters := (ℝ × ℝ) × Plane

abbrev Space := Parameters × Plane

def positive : Set Space := {p | 0 < p.1.1.1 ∧ 0 < p.1.1.2}

def atValues (b d : Symbol) (χ : ℝ → ℝ) (p : Space) : ℝ :=
  principal (fun _ => p.1.1.1) (fun _ => p.1.1.2) b d χ p.1.2 p.2

variable {b d : Symbol} {χ : ℝ → ℝ} {l R c A : ℝ}

theorem open_positive : IsOpen positive :=
  (isOpen_lt continuous_const continuous_fst.fst.fst).inter
    (isOpen_lt continuous_const continuous_fst.fst.snd)

set_option maxHeartbeats 800000 in
theorem smooth_values (w : Window b d χ l R c A) (hR : 0 < R)
    (hb : ContDiff ℝ ∞ (Function.uncurry b)) (hd : ContDiff ℝ ∞ (Function.uncurry d))
    (hχ : ContDiff ℝ ∞ χ) {p : Space} (hp : p ∈ positive) :
    ContDiffAt ℝ ∞ (atValues b d χ) p := by
  let F := fun q : Space × ℝ => amplitude b d χ q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2
  have hf : ∀ q ∈ positive, ∀ t ∈ Icc (-Real.pi) Real.pi, ContDiffAt ℝ ∞ F (q,t) := by
    intro q hq t _
    exact amplitude_smooth (m:=fun z : Space × ℝ => z.1.1.1.1)
      (n:=fun z : Space × ℝ => z.1.1.1.2) (x:=fun z : Space × ℝ => z.1.1.2)
      (ζ:=fun z : Space × ℝ => z.1.2) (t:=fun z : Space × ℝ => z.2)
      w hR hb hd hχ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hq.1 hq.2
  have h := P1S4Smooth.smooth open_positive isCompact_Icc hf hp
  refine (contDiffAt_const (c:=((2*Real.pi)^2)⁻¹) |>.mul h).congr_of_eventuallyEq ?_
  filter_upwards [open_positive.mem_nhds hp] with q hq
  rw [atValues,principal_angle (m:=fun _ => q.1.1.1) (n:=fun _ => q.1.1.2) w hR hq.1 hq.2,
    integral_Icc_eq_integral_Ioc]

#print axioms open_positive
#print axioms smooth_values
end Helmholtz.P1S4Joint
end
