import FrenetAlgebra

/-!
Appendix A. Actual local scalar functions on a parametrized curve
and the logarithmic conformal factor on the plane. T and U denote
partial derivatives in the first and second arguments. The angle
is only local; it need not be periodic as a real function.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace Helmholtz.Concentration.Shortening.Frenet

def T (f : Scalar) : Scalar := fun t u => deriv (fun z => f z u) t
def U (f : Scalar) : Scalar := fun t u => deriv (f t) u
def unpair (f : Scalar) (p : ℝ × ℝ) := f p.1 p.2

def C1At (f : Scalar) (t u : ℝ) := DifferentiableAt ℝ (unpair f) (t,u)

theorem path {f : Scalar} {x y : ℝ → ℝ} {s v w : ℝ}
    (hf : C1At f (x s) (y s)) (hx : HasDerivAt x v s) (hy : HasDerivAt y w s) :
    HasDerivAt (fun z => f (x z) (y z))
      (fderiv ℝ (unpair f) (x s,y s) (v,w)) s :=
  by
    have hd := (show DifferentiableAt ℝ (unpair f) (x s,y s) from hf).hasFDerivAt.comp_hasDerivAt s (hx.prodMk hy)
    exact hd

theorem C1At.first {f : Scalar} {t u : ℝ} (hf : C1At f t u) :
    HasDerivAt (fun z => f z u) (T f t u) t := by
  have h := path (f := f) (x := fun z => z) (y := fun _ => u)
    hf (hasDerivAt_id' t) (hasDerivAt_const t u)
  exact h.differentiableAt.hasDerivAt

theorem C1At.second {f : Scalar} {t u : ℝ} (hf : C1At f t u) :
    HasDerivAt (f t) (U f t u) u := by
  have h := path (f := f) (x := fun _ => t) (y := fun z => z)
    hf (hasDerivAt_const u t) (hasDerivAt_id' u)
  exact h.differentiableAt.hasDerivAt

theorem chain {f : Scalar} {x y : ℝ → ℝ} {s v w : ℝ}
    (hf : C1At f (x s) (y s)) (hx : HasDerivAt x v s) (hy : HasDerivAt y w s) :
    HasDerivAt (fun z => f (x z) (y z))
      (directional (T f (x s) (y s)) (U f (x s) (y s)) v w) s := by
  let L := fderiv ℝ (unpair f) (x s,y s)
  have h₁ : T f (x s) (y s) = L (1,0) :=
    (path (f := f) (x := fun z => z) (y := fun _ => y s)
      hf (hasDerivAt_id' (x s)) (hasDerivAt_const (x s) (y s))).deriv
  have h₂ : U f (x s) (y s) = L (0,1) :=
    (path (f := f) (x := fun _ => x s) (y := fun z => z)
      hf (hasDerivAt_const (y s) (x s)) (hasDerivAt_id' (y s))).deriv
  have he : directional (T f (x s) (y s)) (U f (x s) (y s)) v w = L (v,w) := by
    rw [directional,h₁,h₂]
    conv_rhs => rw [show (v,w) = v • ((1,0):ℝ × ℝ) + w • ((0,1):ℝ × ℝ) by ext <;> simp]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  rw [he]
  exact path hf hx hy

/-- Symmetry of the mixed partials is isolated as a local smoothness
requirement on the chart. It is not assumed for the limiting C¹,¹ metric. -/
structure Twice (f : Scalar) (t u : ℝ) : Prop where
  c1 : C1At f t u
  first : C1At (T f) t u
  second : C1At (U f) t u
  commute : U (T f) t u = T (U f) t u

structure Chart where
  X : Scalar
  Y : Scalar
  θ : Scalar
  «λ₀» : Scalar

namespace Chart

def eval (g : Chart) (f : Scalar) : Scalar := fun t u => f (g.X t u) (g.Y t u)
def scale (g : Chart) : Scalar := fun t u => Real.exp (g.eval g.«λ₀» t u)
def ω (g : Chart) : Scalar := fun t u =>
  connection (g.eval (T g.«λ₀») t u) (g.eval (U g.«λ₀») t u) (U g.X t u) (U g.Y t u)
def β (g : Chart) : Scalar := fun t u =>
  connection (g.eval (T g.«λ₀») t u) (g.eval (U g.«λ₀») t u) (T g.X t u) (T g.Y t u)
def gaussian (g : Chart) : Scalar := fun t u =>
  -(g.eval (T (T g.«λ₀»)) t u + g.eval (U (U g.«λ₀»)) t u)/(g.scale t u)^2

theorem time_eval {g : Chart} {f : Scalar} {t u : ℝ} (hx : C1At g.X t u)
    (hy : C1At g.Y t u) (hf : C1At f (g.X t u) (g.Y t u)) :
    HasDerivAt (fun z => g.eval f z u)
      (directional (g.eval (T f) t u) (g.eval (U f) t u) (T g.X t u) (T g.Y t u)) t :=
  chain (x := fun z => g.X z u) (y := fun z => g.Y z u) (s := t) hf hx.first hy.first

theorem spatial_eval {g : Chart} {f : Scalar} {t u : ℝ} (hx : C1At g.X t u)
    (hy : C1At g.Y t u) (hf : C1At f (g.X t u) (g.Y t u)) :
    HasDerivAt (g.eval f t)
      (directional (g.eval (T f) t u) (g.eval (U f) t u) (U g.X t u) (U g.Y t u)) u :=
  chain hf hx.second hy.second

end Chart

/-- Equalities are local in the differentiated variable. Thus no
choice of a global argument on a closed curve is required. -/
structure Moving (g : Chart) (w : ℝ → ℝ) (a k : Scalar) (t u : ℝ) : Prop where
  x : Twice g.X t u
  y : Twice g.Y t u
  theta : Twice g.θ t u
  metric : Twice g.«λ₀» (g.X t u) (g.Y t u)
  wp : 0 < w t
  dw : DifferentiableAt ℝ w t
  da : C1At a t u
  dk : C1At k t u
  ux : (fun z => g.scale z u * U g.X z u) =ᶠ[𝓝 t]
    fun z => w z * Real.cos (g.θ z u)
  uy : (fun z => g.scale z u * U g.Y z u) =ᶠ[𝓝 t]
    fun z => w z * Real.sin (g.θ z u)
  tx : (fun z => g.scale t z * T g.X t z) =ᶠ[𝓝 u]
    fun z => a t z * Real.cos (g.θ t z) - k t z * Real.sin (g.θ t z)
  ty : (fun z => g.scale t z * T g.Y t z) =ᶠ[𝓝 u]
    fun z => a t z * Real.sin (g.θ t z) + k t z * Real.cos (g.θ t z)
  curvature : U g.θ t u + g.ω t u = w t*k t u

variable {g : Chart} {w : ℝ → ℝ} {a k : Scalar} {t u : ℝ}

theorem Moving.frame (h : Moving g w a k t u) :
    Frame (g.scale t u) (w t) (a t u) (k t u) (Real.cos (g.θ t u))
      (Real.sin (g.θ t u)) (U g.X t u) (U g.Y t u) (T g.X t u) (T g.Y t u) :=
  ⟨Real.exp_pos _, h.wp, by linarith [Real.sin_sq_add_cos_sq (g.θ t u)],
    h.ux.self_of_nhds,h.uy.self_of_nhds,h.tx.self_of_nhds,h.ty.self_of_nhds⟩

theorem Moving.scale_time (h : Moving g w a k t u) :
    HasDerivAt (fun z => g.scale z u) (g.scale t u *
      directional (g.eval (T g.«λ₀») t u) (g.eval (U g.«λ₀») t u) (T g.X t u) (T g.Y t u)) t := by
  simpa only [Chart.scale, mul_comm] using
    (Chart.time_eval (g := g) h.x.c1 h.y.c1 h.metric.c1).exp

theorem Moving.scale_space (h : Moving g w a k t u) :
    HasDerivAt (g.scale t) (g.scale t u *
      directional (g.eval (T g.«λ₀») t u) (g.eval (U g.«λ₀») t u) (U g.X t u) (U g.Y t u)) u := by
  exact
    (Chart.spatial_eval (g := g) h.x.c1 h.y.c1 h.metric.c1).exp

theorem Moving.angular_velocity (h : Moving g w a k t u) :
    deriv w t = U a t u - w t*(k t u)^2 ∧
    T g.θ t u + g.β t u = U k t u / w t + a t u*k t u := by
  have h₁ := ((h.scale_time.mul h.x.second.first).congr_of_eventuallyEq h.ux.symm).unique
    (h.dw.hasDerivAt.mul h.theta.c1.first.cos)
  have h₂ := ((h.scale_time.mul h.y.second.first).congr_of_eventuallyEq h.uy.symm).unique
    (h.dw.hasDerivAt.mul h.theta.c1.first.sin)
  have h₃ := ((h.scale_space.mul h.x.first.second).congr_of_eventuallyEq h.tx.symm).unique
    ((h.da.second.mul h.theta.c1.second.cos).sub (h.dk.second.mul h.theta.c1.second.sin))
  have h₄ := ((h.scale_space.mul h.y.first.second).congr_of_eventuallyEq h.ty.symm).unique
    ((h.da.second.mul h.theta.c1.second.sin).add (h.dk.second.mul h.theta.c1.second.cos))
  rw [h.x.commute] at h₃
  rw [h.y.commute] at h₄
  refine h.frame.kinematics (xut := T (U g.X) t u) (yut := T (U g.Y) t u)
    (l₁ := g.eval (T g.«λ₀») t u) (l₂ := g.eval (U g.«λ₀») t u) h.curvature ?_ ?_ ?_ ?_
  · linarith only [h₁]
  · linarith only [h₂]
  · linarith only [h₃]
  · linarith only [h₄]

#print axioms path
#print axioms C1At.first
#print axioms C1At.second
#print axioms chain
#print axioms Chart.time_eval
#print axioms Chart.spatial_eval
#print axioms Moving.frame
#print axioms Moving.scale_time
#print axioms Moving.scale_space
#print axioms Moving.angular_velocity

end Helmholtz.Concentration.Shortening.Frenet
end
