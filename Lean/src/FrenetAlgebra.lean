import CurvatureBarrier

/-!
Appendix A. Algebra for an oriented local chart. The metric is
exp(2λ) dx². The Euclidean tangent and inward normal are (c,s)
and (-s,c). w is the length density in the periodic parameter,
k the signed curvature, a the unrestricted tangential speed.
-/
noncomputable section
namespace Helmholtz.Concentration.Shortening.Frenet

def directional (l₁ l₂ x y : ℝ) := l₁*x + l₂*y
def connection (l₁ l₂ x y : ℝ) := l₁*y - l₂*x

structure Frame (r w a k c s xu yu xt yt : ℝ) : Prop where
  scale : 0 < r
  length : 0 < w
  unit : c^2 + s^2 = 1
  ux : r*xu = w*c
  uy : r*yu = w*s
  tx : r*xt = a*c-k*s
  ty : r*yt = a*s+k*c

variable {r w a k c s xu yu xt yt : ℝ}

theorem Frame.components (h : Frame r w a k c s xu yu xt yt) :
    w*xt = a*xu-k*yu ∧ w*yt = a*yu+k*xu := by
  constructor
  · apply mul_left_cancel₀ h.scale.ne'
    linear_combination w*h.tx-a*h.ux+k*h.uy
  · apply mul_left_cancel₀ h.scale.ne'
    linear_combination w*h.ty-a*h.uy-k*h.ux

theorem Frame.jacobian (h : Frame r w a k c s xu yu xt yt) :
    r^2*(xu*yt-yu*xt) = w*k := by
  calc
    _ = (r*xu)*(r*yt)-(r*yu)*(r*xt) := by ring
    _ = _ := by
      rw [h.ux,h.uy,h.tx,h.ty]
      linear_combination w*k*h.unit

theorem Frame.log_relation (h : Frame r w a k c s xu yu xt yt) (l₁ l₂ : ℝ) :
    w*directional l₁ l₂ xt yt - a*directional l₁ l₂ xu yu =
      -k*connection l₁ l₂ xu yu := by
  unfold directional connection
  linear_combination l₁*h.components.1+l₂*h.components.2

theorem Frame.connection_relation (h : Frame r w a k c s xu yu xt yt) (l₁ l₂ : ℝ) :
    w*connection l₁ l₂ xt yt = a*connection l₁ l₂ xu yu + k*directional l₁ l₂ xu yu := by
  unfold directional connection
  linear_combination l₁*h.components.2-l₂*h.components.1

/-- The component equations come from commuting derivatives of
position. The two factors r*xut and r*yut are common to the derivatives
in either order and disappear before projection onto the frame. -/
theorem Frame.kinematics (h : Frame r w a k c s xu yu xt yt)
    {l₁ l₂ wt au ku θt θu xut yut : ℝ}
    (hκ : θu + connection l₁ l₂ xu yu = w*k)
    (htx : r*directional l₁ l₂ xt yt*xu + r*xut = wt*c + w*(-s*θt))
    (hty : r*directional l₁ l₂ xt yt*yu + r*yut = wt*s + w*(c*θt))
    (hux : r*directional l₁ l₂ xu yu*xt + r*xut =
      (au*c + a*(-s*θu)) - (ku*s + k*(c*θu)))
    (huy : r*directional l₁ l₂ xu yu*yt + r*yut =
      (au*s + a*(c*θu)) + (ku*c + k*(-s*θu))) :
    wt = au-w*k^2 ∧ θt+connection l₁ l₂ xt yt = ku/w+a*k := by
  let T := directional l₁ l₂ xt yt
  let U := directional l₁ l₂ xu yu
  have hx : (wt-w*T-au+k*θu+a*U)*c - (w*θt-ku-a*θu+k*U)*s = 0 := by
    unfold T U
    linear_combination -htx + hux + directional l₁ l₂ xt yt*h.ux -
      directional l₁ l₂ xu yu*h.tx
  have hy : (wt-w*T-au+k*θu+a*U)*s + (w*θt-ku-a*θu+k*U)*c = 0 := by
    unfold T U
    linear_combination -hty + huy + directional l₁ l₂ xt yt*h.uy -
      directional l₁ l₂ xu yu*h.ty
  have h₁ : wt-w*T-au+k*θu+a*U = 0 := by
    linear_combination c*hx + s*hy - (wt-w*T-au+k*θu+a*U)*h.unit
  have h₂ : w*θt-ku-a*θu+k*U = 0 := by
    linear_combination -s*hx+c*hy - (w*θt-ku-a*θu+k*U)*h.unit
  unfold T U at h₁
  unfold U at h₂
  constructor
  · linear_combination h₁ + h.log_relation l₁ l₂ - k*hκ
  · apply mul_left_cancel₀ h.length.ne'
    have hw := h.length
    rw [mul_add w (ku/w),show w*(ku/w) = ku by field_simp]
    linear_combination h₂ + h.connection_relation l₁ l₂ + a*hκ

theorem Frame.curvature_commutator (h : Frame r w a k c s xu yu xt yt)
    (l₁ l₂ l₁₁ l₁₂ l₂₂ xut yut : ℝ) :
    ((l₁₁*xt+l₁₂*yt)*yu+l₁*yut - ((l₁₂*xt+l₂₂*yt)*xu+l₂*xut)) -
    ((l₁₁*xu+l₁₂*yu)*yt+l₁*yut - ((l₁₂*xu+l₂₂*yu)*xt+l₂*xut)) =
      (-(l₁₁+l₂₂)/r^2)*w*k := by
  have hr := h.scale
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  linear_combination -(l₁₁+l₂₂)*h.jacobian

/-- Compatibility of arc and time derivatives. The a_u term cancels
before division by w. -/
theorem evolve {w wt k kt ku kuu a au Ωt βu θut K : ℝ} (hw : 0 < w)
    (hl : wt = au-w*k^2) (hκ : θut+Ωt = wt*k+w*kt)
    (hs : θut+βu = kuu/w+(au*k+a*ku)) (hr : Ωt-βu = K*w*k) :
    kt = (1/w^2)*kuu + (a/w)*ku + (K+k^2)*k := by
  apply mul_left_cancel₀ hw.ne'
  calc
    _ = kuu/w + a*ku + K*w*k + w*k^3 := by
      linear_combination -hκ + hs + hr - k*hl
    _ = _ := by field_simp; ring

#print axioms Frame.components
#print axioms Frame.jacobian
#print axioms Frame.log_relation
#print axioms Frame.connection_relation
#print axioms Frame.kinematics
#print axioms Frame.curvature_commutator
#print axioms evolve

end Helmholtz.Concentration.Shortening.Frenet
end
