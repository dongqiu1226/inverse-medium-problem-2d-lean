import HourCGlobalized
import HourCMicrolocal

/-!
The concrete kernel is an ordinary left quantization with a fixed
spatial mask on the right. Its full, compact amplitude is estimated
in the usual four variables with no loss of scale.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol
open Helmholtz.Instability.Strip
open RigidStrip (medium Margin Optics select)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {J r p l m : ℕ} {h : LensData r p} {δ c : ℝ}
    {F : ℝ → DiskOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)} {A : Op ℂ LocalOp}
    {M : Model ℂ} {bg : M.Background} {hc : 0 < c}
    {T U : Operators J Directions X} {v u : Window J → X}

def amplitudeFull (hc : 0 < c) (u : Symbols M c) : Full := extend (cap hc) u []

theorem amplitude_masked (hc : 0 < c) (u : Symbols M c) (y : ℂ × ℂ) :
    evaluate (amplitudeFull hc u) y = masked hc u y := by
  change cap hc (splitCoordinates y) * RealWindow.Symbol.value u y.1 y.2 = _
  rw [cap,join_split,masked]

theorem amplitude_full (bg : M.Background) (hc : 0 < c) (u : Symbols M c) (y : ℂ × ℂ) :
    evaluate (amplitudeFull hc u) y = (gate hc y.2:ℂ)*RealWindow.Symbol.value u y.1 y.2 := by
  rw [amplitude_masked,masked]
  by_cases hx : y.1 ∈ tsupport M.χ
  · have hh : ‖y.1‖ ≤ 3/4 := by linarith [(bg.inside _ hx).1]
    rw [RigidStrip.posCap.one_of_mem_closedBall
      (by rw [Metric.mem_closedBall,dist_zero_right];exact hh),one_mul]
  rw [value_support u hx,mul_zero,mul_zero]

def CompactSymbol (M : Model ℂ) (f : Full) :=
  Lives (tsupport M.χ) f ∧ ∀ x : Space, x ∉ box → f x = 0

theorem amplitude_compact (hc : 0 < c) (u : Symbols M c) :
    CompactSymbol M (amplitudeFull hc u) := by
  refine ⟨⟨extend_smooth (compact_cap hc) u [],?_⟩,?_⟩
  · intro x hx
    change cap hc x * u.val.val [] x.1 x.2 = 0
    rw [u.property.1 _ _ _ hx,mul_zero]
  intro x hx
  exact (extend_zero (compact_cap hc) u [] (x := x) (Or.inl hx)).eq_of_nhds

theorem amplitude_size (hc : 0 < c) {f : Window J → Symbols M c}
    (hf : Size (diskJets M c) l 0 f) : FullSize l (fun w => amplitudeFull hc (f w)) := by
  intro t
  obtain ⟨C,hC,h⟩ := extension_constant M (compact_cap hc) t
  obtain ⟨D,hD,k⟩ := hf t
  refine ⟨C*D,by positivity,k.mono ?_⟩
  intro w hw α ha j hj x η
  rw [mul_assoc]
  exact h _ (mul_nonneg hD (weight_pos _ _ _).le) _ hw α ha j hj x η

/-- A generic left amplitude with a spatial mask on the right.
The identity is imposed on all L² inputs, not merely on probes. -/
def LeftKernel (s : ℝ) (f : Full) (T : P1Off.Op X) :=
  ∀ x : X, ∃ g : CompactTest, insertTest g = T x ∧
    ∀ z : ℂ, g.val z =
      superpose (fun y => carrier s y.1 y.2 * evaluate f y) (sampled s x) z

theorem amplitude_formula (bg : M.Background) (hc : 0 < c) (s : ℝ) (u : Symbols M c) :
    amplitude hc s u = fun y => carrier s y.1 y.2 * evaluate (amplitudeFull hc u) y := by
  funext y
  rw [amplitude,amplitude_full bg hc]
  ring

theorem amplitude_kernel (bg : M.Background) (hc : 0 < c) (w : Window J) (u : Symbols M c) :
    LeftKernel w.k⁻¹ (amplitudeFull hc u) (quantize bg hc w u) := by
  intro x
  refine ⟨asTest bg hc w.k⁻¹ u x,rfl,?_⟩
  intro z
  change superpose (amplitude hc w.k⁻¹ u) (sampled w.k⁻¹ x) z = _
  rw [amplitude_formula bg hc]

def CompactFamily (M : Model ℂ) (f : Window J → Full) (T : Operators J Directions X) :=
  (∀ w, CompactSymbol M (f w)) ∧ FullSize 0 f ∧ ∀ w, LeftKernel w.k⁻¹ (f w) (T w)

theorem unit_family (bg : M.Background) (hc : 0 < c) {f : Window J → Symbols M c}
    (hf : Size (diskJets M c) 0 0 f) :
    CompactFamily M (fun w => amplitudeFull hc (f w)) (fun w => quantize bg hc w (f w)) :=
  ⟨fun _ => amplitude_compact hc _,amplitude_size hc hf,fun w => amplitude_kernel bg hc w _⟩

#print axioms amplitude_size
#print axioms amplitude_kernel
#print axioms unit_family
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
