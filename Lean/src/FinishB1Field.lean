import FinishB1Readout
import NextB1Inverse

/-! The cut-off below is only on the coefficient value. It permits
a globally smooth superposition operator without altering any
coefficient in the positive neighborhood of a physical medium. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces.RayForms (PhaseState geodesicField)
open Helmholtz.P1S5Prior
open Helmholtz.WFB1.Rays (christoffel gauss)
open Helmholtz.Convexity (accelerationTerm)
open Helmholtz.Paper.WKB (laplace laplace_two)
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

structure Floor where
  d : ℝ
  pos : 0 < d

namespace Floor
variable (b : Floor)

def cap : ContDiffBump (0:ℝ) := ⟨b.d/2,b.d,half_pos b.pos,half_lt_self b.pos⟩

def liftVal (x : ℝ) := Real.sqrt (x^2 + b.cap x)

theorem square_pos (x : ℝ) : 0 < x^2 + b.cap x := by
  by_cases hx : x = 0
  · subst x
    have h : b.cap 0 = 1 := b.cap.one_of_mem_closedBall (mem_closedBall_self b.cap.rIn_pos.le)
    rw [h]
    norm_num
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) b.cap.nonneg

theorem lift_pos (x : ℝ) : 0 < b.liftVal x := Real.sqrt_pos.mpr (b.square_pos x)

theorem lift_eq {x : ℝ} (hx : b.d ≤ x) : b.liftVal x = x := by
  have h := b.pos.le.trans hx
  have hh : b.cap x = 0 := b.cap.zero_of_le_dist (by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg h]; exact hx)
  rw [liftVal,hh,add_zero,Real.sqrt_sq h]

def value (u : Model) (x : Plane) := b.liftVal (readout u x)

theorem value_pos (u : Model) (x : Plane) : 0 < b.value u x := b.lift_pos _

theorem value_smooth : ContDiff ℝ 4 (fun z : Mixed => b.value z.1 z.2) :=
  ((readout_smooth.pow 2).add (b.cap.contDiff.comp readout_smooth)).sqrt
    (fun z => (b.square_pos _).ne')

theorem value_derivative :
    ContDiff ℝ 3 (fun z : Mixed => fderiv ℝ (b.value z.1) z.2) := by
  let f : Mixed → ℝ := fun z => b.value z.1 z.2
  have hf : ContDiff ℝ 4 f := b.value_smooth
  convert! (hf.fderiv_right (m:=3) (by norm_num)).clm_comp
    (contDiff_const (c:=ContinuousLinearMap.inr ℝ Model Plane)) using 1
  funext z
  exact ((hf.differentiable (by norm_num) z).hasFDerivAt.comp (f:=fun y : Plane => (z.1,y)) z.2
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.1 z.2)).fderiv

def force (z : Model × PhaseState) :=
  let f := b.value z.1
  let x := z.2.1
  let v := z.2.2
  (fderiv ℝ f x v / f x) • v - (‖v‖ ^ 2 / (2 * f x)) • gradient f x

theorem force_smooth : ContDiff ℝ 3 b.force := by
  have hp : ContDiff ℝ 3 (fun z : Model × PhaseState => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hv : ContDiff ℝ 3 (fun z : Model × PhaseState => z.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hd := b.value_derivative.comp hp
  have hu := (b.value_smooth.of_le (by norm_num : (3:ℕ∞ω) ≤ 4)).comp hp
  have hg := (InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp hd
  exact (((hd.clm_apply hv).div hu (fun z => (b.value_pos _ _).ne')).smul hv).sub
    (((hv.norm_sq ℝ).div (contDiff_const.mul hu)
      (fun z => mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (b.value_pos _ _).ne')).smul hg)

def field (z : Model × PhaseState) := (z.2.2,-b.force z)

theorem field_smooth : ContDiff ℝ 3 b.field :=
  (contDiff_snd.comp contDiff_snd).prodMk b.force_smooth.neg

def curvature (z : Mixed) :=
  -laplace (fun y => Real.log (b.value z.1 y)) z.2 / (2 * b.value z.1 z.2)

theorem spatial_diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ∞ω} {f : Model → Plane → F} (hf : ContDiff ℝ (m+1) (Function.uncurry f)) :
    ContDiff ℝ m (fun z : Mixed => fderiv ℝ (f z.1) z.2) := by
  convert! (hf.fderiv_right (m:=m) le_rfl).clm_comp
    (contDiff_const (c:=ContinuousLinearMap.inr ℝ Model Plane)) using 1
  funext z
  exact ((hf.differentiable (by simp) z).hasFDerivAt.comp (f:=fun y : Plane => (z.1,y)) z.2
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.1 z.2)).fderiv

theorem curvature_smooth : ContDiff ℝ 2 b.curvature := by
  let f := fun u x => Real.log (b.value u x)
  have h : ContDiff ℝ 4 (Function.uncurry f) :=
    b.value_smooth.log (fun _ => (b.value_pos _ _).ne')
  have h₁ := spatial_diff (m:=3) (f:=f) (by convert! h using 1 <;> norm_num)
  have h₂ := spatial_diff (m:=2) (f:=fun u => fderiv ℝ (f u)) (by
    convert! h₁ using 1 <;> norm_num)
  have H (w : Plane) : ContDiff ℝ 2 (fun z : Mixed =>
      fderiv ℝ (fderiv ℝ (f z.1)) z.2 w w) :=
    (h₂.clm_apply contDiff_const).clm_apply contDiff_const
  unfold curvature
  simp_rw [laplace_two]
  exact ((H _).add (H _)).neg.div (contDiff_const.mul (b.value_smooth.of_le (by norm_num)))
    (fun _ => mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (b.value_pos _ _).ne')

def agrees (u : Model) (n : Medium) := b.value u = n.n

theorem agrees_code {n : Medium} (hn : ContDiff ℝ 4 n.n) (h : ∀ x, b.d ≤ n.n x) :
    b.agrees (code n hn) n := by
  funext x
  rw [value,read_code,b.lift_eq (h x)]

theorem force_actual {n : Medium} {u : Model} (hu : b.agrees u n) (z : PhaseState) :
    b.force (u,z) = christoffel n z := by
  unfold agrees at hu
  simp only [force,hu,christoffel,accelerationTerm]

theorem field_actual {n : Medium} {u : Model} (hu : b.agrees u n) (z : PhaseState) :
    b.field (u,z) = geodesicField n z := congrArg (fun v => (z.2,-v)) (b.force_actual hu z)

theorem curvature_actual {n : Medium} {u : Model} (hu : b.agrees u n) (x : Plane) :
    b.curvature (u,x) = gauss n x := by
  unfold agrees at hu
  simp only [curvature,hu,gauss]

end Floor
#print axioms Floor.field_smooth
#print axioms Floor.curvature_smooth
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
