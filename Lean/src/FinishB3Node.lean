import FinishB3Every

/-! Time and the unit launch vector are independent coordinates.
The angular vector field on the ambient space replaces a choice of
argument. The formulas below also hold across any branch cut. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.WKB
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Concentration (direction)
open Helmholtz.Simple.OpticalWKB (radial angular)
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

abbrev Node := ℝ × Joint

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {F : ι → Node → E} {f : Node → E}

def rk (u : ℝ) (y : Plane) (θ : ℝ) : Node := (u,y,direction θ)

def traceRay (y : Plane) (f : Node → E) (u θ : ℝ) := f (rk u y θ)

def swing (p : Node) : Node := (0,0,quarter p.2.2)

def dt (f : Node → E) (p : Node) := fderiv ℝ f p (1,0)
def dw (f : Node → E) (p : Node) := fderiv ℝ f p (swing p)

theorem Every.dt (h : Every (n+1) F) : Every n (fun i => Uniform.dt (F i)) :=
  h.derivative.applyL (Every.fixed (1,0))

theorem Every.dw (h : Every (n+1) F) : Every n (fun i => Uniform.dw (F i)) := by
  have h₁ : ContDiff ℝ ∞ swing :=
    contDiff_const.prodMk (contDiff_const.prodMk
      (quarter.contDiff.comp (contDiff_snd.comp contDiff_snd)))
  have h₂ : Every n (fun _ : ι => id (α:=Node)) :=
    fun R => Jets.ball R le_rfl zero_le_one
  exact h.derivative.applyL (h₂.smooth h₁)

theorem trace_dt (hf : Differentiable ℝ f) (y : Plane) :
    radial (traceRay y f) = traceRay y (dt f) := by
  funext u θ
  have h : HasDerivAt (fun t => rk t y θ) (1,0) u :=
    (hasDerivAt_id' u).prodMk (hasDerivAt_const u (y,direction θ))
  exact ((hf _).hasFDerivAt.comp_hasDerivAt u h).deriv

theorem trace_dw (hf : Differentiable ℝ f) (y : Plane) :
    angular (traceRay y f) = traceRay y (dw f) := by
  funext u θ
  have h : HasDerivAt (rk u y) (swing (rk u y θ)) θ :=
    (hasDerivAt_const θ u).prodMk
      ((hasDerivAt_const θ y).prodMk (direction_tangent θ))
  exact ((hf _).hasFDerivAt.comp_hasDerivAt θ h).deriv

def startVector (p : Node) : Joint := (p.2.1,p.1 • p.2.2)

theorem start_estimate : Every n (fun _ : ι => startVector) := by
  have h : Every n (fun _ : ι => id (α:=Node)) :=
    fun R => Jets.ball R le_rfl zero_le_one
  exact h.smooth (u:=startVector) (by unfold startVector; fun_prop)

def raw (m : Medium) (X : Node → Plane) (p : Node) :=
  m.n (X p) * inner ℝ (dw X p) (quarter (dt X p))

theorem raw_trace (m : Medium) {X : Node → Plane} (hx : Differentiable ℝ X)
    (y : Plane) : angularDensity m.n (traceRay y X) = traceRay y (raw m X) := by
  funext u θ
  rw [angularDensity,trace_dt hx,trace_dw hx] <;> rfl

theorem raw_estimate {S : Set Medium} {X : ↥S → Node → Plane}
    (hm : MetricJets S 5 0) (h : Every 4 X) :
    Every 3 (fun i => raw i.val (X i)) := by
  have hn : Every 3 (fun i : S => i.val.n) :=
    fun _ => (Jets.shrink hm (by decide : 3 ≤ 5)).mono (subset_univ _)
  have hg : Every 3 (fun i p => inner ℝ (dw (X i) p) (quarter (dt (X i) p))) :=
    fun R => (h.dw R).bilinear isOpen_ball ((h.dt R).linear isOpen_ball quarter) (innerSL ℝ)
  exact (hn.comp h.down).mul hg

end Helmholtz.Simple.Upper.Uniform
end
