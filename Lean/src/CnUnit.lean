import CnMixed

/-!
Appendix A. Signed curvature and tangential speed are defined from
the same material coordinates. The inner normal is the left rotation
of the unit tangent, in the positively oriented initial gauge.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

def conformal (m : Fn) (x : Plane) := Real.exp (Real.log (m x)/2)
def normalize (m : Fn) (P : ℝ → ℝ) (Y : Family) : Scalar :=
  fun t u => conformal m (Y t u)/(2*P t)
def direction (m : Fn) (P : ℝ → ℝ) (Y : Family) : Family :=
  fun t u => normalize m P Y t u • tangent Y t u
def slip (m : Fn) (P : ℝ → ℝ) (Y : Family) : Scalar :=
  fun t u => conformal m (Y t u)*inner ℝ (direction m P Y t u) (velocityAt Y t u)
def curvature (m : Fn) (P : ℝ → ℝ) (Y : Family) : Scalar :=
  fun t u => conformal m (Y t u)*wedge (direction m P Y t u) (velocityAt Y t u)
def component (Y : Family) (i : Fin 2) : Scalar := fun t u => Y t u i

variable {m : Fn} {P : ℝ → ℝ} {Y : Family} {I : Set ℝ} {C t u : ℝ}

theorem conformal_sq (hm : Coefficient m C) (x : Plane) :
    conformal m x ^ 2 = m x := by
  rw [conformal,sq,← Real.exp_add,add_halves,Real.exp_log (hm.pos _)]

theorem unit_dir (hm : Coefficient m C) (g : ShorteningLaw m I Y P) (ht : t ∈ I)
    (u : ℝ) : ‖direction m P Y t u‖ = 1 := by
  have hp := g.positive t ht
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [direction,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,normalize,div_pow,
    conformal_sq hm,div_mul_eq_mul_div,g.unit t ht u,div_self (by positivity),one_pow]

theorem curvature_wedge (hm : Coefficient m C) (P : ℝ → ℝ) (Y : Family) (t u : ℝ) :
    curvature m P Y t u =
      m (Y t u)/(2*P t) * wedge (tangent Y t u) (velocityAt Y t u) := by
  have ha (v w : Plane) (a : ℝ) : wedge (a • v) w = a*wedge v w := by
    simp only [wedge,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [curvature,direction,ha,normalize,← conformal_sq hm (Y t u)]
  ring

theorem conformal_smooth (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C) :
    ContDiff ℝ ∞ (conformal m) :=
  ((hs.log (fun x => (hm.pos x).ne')).div_const 2).exp

theorem normalization_smooth (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : t ∈ I) (u : ℝ) :
    ContDiffAt ℝ ∞ (unpair (normalize m P Y)) (t,u) :=
  ((conformal_smooth hs hm).contDiffAt.comp _ (h.smooth t ht u)).div
    (contDiffAt_const.mul ((g.smooth t ht).comp _ contDiffAt_fst))
    (mul_ne_zero (by norm_num) (g.positive _ ht).ne')

theorem direction_smooth (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : t ∈ I) (u : ℝ) :
    ContDiffAt ℝ ∞ (joint (direction m P Y)) (t,u) :=
  (normalization_smooth hs hm h g ht u).smul (h.tangent t ht u)

theorem speeds_smooth (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : t ∈ I) (u : ℝ) :
    ContDiffAt ℝ ∞ (unpair (slip m P Y)) (t,u) ∧
      ContDiffAt ℝ ∞ (unpair (curvature m P Y)) (t,u) := by
  have hd := direction_smooth hs hm h g ht u
  have hv := h.velocity t ht u
  have hc := (conformal_smooth hs hm).contDiffAt.comp (t,u) (h.smooth t ht u)
  exact ⟨hc.mul (hd.inner ℝ hv),hc.mul (((component_smooth hd 0).mul
    (component_smooth hv 1)).sub ((component_smooth hd 1).mul (component_smooth hv 0)))⟩

theorem component_U (h : Classical I Y) (ht : t ∈ I) (u : ℝ) (i : Fin 2) :
    U (component Y i) t u = tangent Y t u i := by
  have hd := ((proj i).hasFDerivAt.comp_hasDerivAt u (h.along ht u)).deriv
  simpa only [Function.comp_def,proj_eval,U,component] using! hd

theorem component_T (h : Classical I Y) (ht : t ∈ I) (u : ℝ) (i : Fin 2) :
    T (component Y i) t u = velocityAt Y t u i := by
  have hd := ((proj i).hasFDerivAt.comp_hasDerivAt t (h.speed ht u)).deriv
  simpa only [Function.comp_def,proj_eval,T,component] using hd

theorem log_axes (hm : Coefficient m C) (x y : ℝ) :
    T (logFactor m) x y = force m (pair x y) 0/2 ∧
    U (logFactor m) x y = force m (pair x y) 1/2 := by
  have hx : HasDerivAt (fun a => pair a y) (basis 0) x := by
    simpa only [pair,one_smul] using
      ((hasDerivAt_id' x).smul_const (basis 0)).add_const (y • basis 1)
  have hy : HasDerivAt (fun b => pair x b) (basis 1) y := by
    simpa only [pair,one_smul] using
      ((hasDerivAt_id' y).smul_const (basis 1)).const_add (x • basis 0)
  have hx' := (((hm.diff _).hasFDerivAt.comp_hasDerivAt x hx).log (hm.pos _).ne').div_const 2
  have hy' := (((hm.diff _).hasFDerivAt.comp_hasDerivAt y hy).log (hm.pos _).ne').div_const 2
  have he (i) : force m (pair x y) i = fderiv ℝ m (pair x y) (basis i) / m (pair x y) := by
    rw [← proj_eval]
    change inner ℝ (basis i) (force m (pair x y)) = _
    rw [force_inner]
    ring
  rw [he,he]
  exact ⟨hx'.deriv,hy'.deriv⟩

theorem lambda_smooth (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C) (x y : ℝ) :
    smoothNear (logFactor m) (x,y) := by
  have hc : ContDiff ℝ ∞ (fun z : Axes => pair z.1 z.2) := by
    unfold pair
    fun_prop
  have hd : ContDiff ℝ ∞ (unpair (logFactor m)) :=
    ((hs.comp hc).log (fun z => (hm.pos _).ne')).div_const 2
  exact Eventually.of_forall (fun z => hd.contDiffAt)

#print axioms conformal_sq
#print axioms unit_dir
#print axioms curvature_wedge
#print axioms conformal_smooth
#print axioms normalization_smooth
#print axioms direction_smooth
#print axioms speeds_smooth
#print axioms component_U
#print axioms component_T
#print axioms log_axes
#print axioms lambda_smooth

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
