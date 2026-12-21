import Helmholtz.P1S4PhysicalLeg
import Helmholtz.P1S4Unmasked

/-! Lemma 4.7, C. The unmasked three-leg configuration.
The spatial region and all four auxiliary frequency cutoffs
are derived from the patch geometry. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.P1Path Helmholtz.P1S4Reference
open Helmholtz.P1S4RawProp Helmholtz.P1S4Mask
open scoped Real
namespace Helmholtz.P1S4Actual

structure PhysicalBox (Z B : Set Phase) (Φ : Flow) (T R l d r : ℝ) where
  z : Phase
  w : Ends
  active : z ∈ Z
  compact : ∀ j, w j ∈ B
  momentum : ∀ j, l ≤ ‖(w j).2‖
  radius : ∀ j, ‖w j‖ ≤ R
  output₁ : dist (w 0) z ≤ r
  output₂ : dist (w 4) z ≤ r
  first : PhysicalLeg T d Φ (w 0) (w 1)
  second : PhysicalLeg T d Φ (w 2) (w 3)
  third : PhysicalLeg T d Φ (w 4) (w 5)

variable {Z B : Set Phase} {Φ : Flow} {T R l d r : ℝ}
namespace PhysicalBox

variable (K : PhysicalBox Z B Φ T R l d r)

def region (S : Set Plane) (R d : ℝ) := S ∪ closedBall 0 (R+d)

theorem support (S : Set Plane) (i) (u : Plane) (hu : dist (K.w i).1 u ≤ d) :
    u ∈ region S R d := by
  right
  rw [mem_closedBall,dist_zero_right,← dist_zero_left]
  have hp := (norm_fst_le (K.w i)).trans (K.radius i)
  exact (dist_triangle 0 (K.w i).1 u).trans
    (add_le_add (by simpa only [dist_zero_left] using hp) hu)

def config (hd : 0 < d) (S : Set Plane) :
    Config Z B (region S R d) Φ T R l d r (2*d) where
  z := K.z
  w := K.w
  active := K.active
  compact := K.compact
  momentum := K.momentum
  radius := K.radius
  support := K.support S
  output₁ := K.output₁
  output₂ := K.output₂
  W := ![K.first.W,K.second.W,K.third.W]
  first := K.first.raw
  second := K.second.raw
  third := K.third.raw
  a := screen hd (K.w 1)
  b := screen hd (K.w 2)
  c := screen hd (K.w 5)
  e := screen hd (K.w 3)
  ha := screen_support hd _
  hb := screen_support hd _
  hc := screen_support hd _
  he := screen_support hd _

theorem prepared (hd : 0 < d) (S : Set Plane) : Prepared (K.config hd S) :=
  ⟨K.first.arm hd,K.second.center hd,K.third.arm hd⟩

def term (h : ℝ) (x : Plane) (t : Times) (A : ℂ) (q v : Func) :=
  A * P1S4Integral.term (side K.first.W h (-t 0) x) (side K.third.W h (-t 2) x)
    (hub K.second.W h (t 1)) q v

theorem original_eq (hd : 0 < d) (S : Set Plane) :
    original (K.config hd S) = K.term := rfl

#print axioms support
#print axioms config
#print axioms prepared
#print axioms original_eq
end PhysicalBox
end Helmholtz.P1S4Actual
end
