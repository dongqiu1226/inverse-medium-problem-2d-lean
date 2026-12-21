import Helmholtz.P1S4PhysicalLeg
import Helmholtz.P1S4Paired

/-! Lemma 4.7, C. Joint continuity of the genuine propagator
kernel in position and unscaled time, by the bounded clock. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1Path
open Helmholtz.P1S4RawProp
open scoped Real ComplexConjugate
namespace Helmholtz.P1S4Actual

variable {Φ : Flow} {T d h : ℝ} {p q : Phase}

def Joint (W : ℝ → ℝ → Pair → ℂ) (h : ℝ) : Prop :=
  Continuous (fun z : ℝ × Pair => W h z.1 z.2)

theorem PhysicalLeg.joint (L : PhysicalLeg T d Φ p q) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Joint L.W h := by
  filter_upwards [self_mem_nhdsWithin,paired_cont L.smooth L.energy L.out L.incoming
    continuous_id] with h hh hc
  have hp : 0 < h := hh
  let F := fun z : ℝ × Pair => (z.2,z.1/(2*π*h))
  have hF : Continuous F := by unfold F; fun_prop
  have he (t : ℝ) : h*tau (t/(2*π*h)) = t := by unfold tau; field_simp
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine (continuous_const (y:=((h:ℂ)^2)⁻¹) |>.mul (hc.comp hF)).congr ?_
  intro z
  simp only [F,Pi.mul_apply,Function.comp_apply,paired,id_eq,he,inv_mul_cancel_left₀ (pow_ne_zero 2 hn)]
  rfl

theorem Joint.side_cont {W : ℝ → ℝ → Pair → ℂ} (hw : Joint W h) {X : Type}
    [TopologicalSpace X] {t : X → ℝ} {x y : X → Plane}
    (ht : Continuous t) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => side W h (t z) (x z) (y z)) :=
  continuous_star.comp (hw.comp (ht.prodMk (hy.prodMk hx)))

theorem Joint.hub_cont {W : ℝ → ℝ → Pair → ℂ} (hw : Joint W h) {X : Type}
    [TopologicalSpace X] {t : X → ℝ} {x y : X → Plane}
    (ht : Continuous t) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => hub W h (t z) (x z) (y z)) :=
  hw.side_cont ht hx hy

#print axioms PhysicalLeg.joint
#print axioms Joint.side_cont
#print axioms Joint.hub_cont
end Helmholtz.P1S4Actual
end
