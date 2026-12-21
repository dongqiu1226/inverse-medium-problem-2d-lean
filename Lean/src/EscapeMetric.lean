import EscapeIteration
import StableLayers

/-!
Lemma 4.8, bridge to Lemma 2.1. The Hamiltonian is |p|²/m.
Use Positive only on the oriented segment of the trajectory.
The medium is not differentiated twice and no bound on the time
derivative of a propagated operator is needed for the geometric gain.
The manuscript line interval is pending inspection of the original.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open Set
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding

variable {m : Plane → ℝ} {C : ℝ} {X P : ℝ → Plane}

def velocity (m : Plane → ℝ) (X P : ℝ → Plane) (t : ℝ) : Plane :=
  (2/m (X t)) • P t

theorem same_vector {x y : Plane} (h : ∀ v, inner ℝ x v = inner ℝ y v) : x = y := by
  have hz : inner ℝ (x-y) (x-y) = 0 := by
    rw [inner_sub_left,h,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- The inverse of the real Riesz identification, as a bounded map.
Its value on the derivative is the Euclidean gradient. -/
theorem plane_riesz :
    ∃ J : (Plane →L[ℝ] ℝ) →L[ℝ] Plane, ∀ A v, inner ℝ (J A) v = A v := by
  let e := (InnerProductSpace.toDual ℝ Plane).symm
  have h (A : Plane →L[ℝ] ℝ) (v : Plane) : inner ℝ (e A) v = A v := by
    exact congrArg (fun B : Plane →L[ℝ] ℝ => B v)
      ((InnerProductSpace.toDual ℝ Plane).apply_symm_apply A)
  let L : (Plane →L[ℝ] ℝ) →ₗ[ℝ] Plane := {
    toFun := e
    map_add' := by
      intro A B
      apply same_vector
      intro v
      rw [inner_add_left,h,h,h,ContinuousLinearMap.add_apply]
    map_smul' := by
      intro c A
      change e (c • A) = c • e A
      apply same_vector
      intro v
      rw [real_inner_smul_left,h,h,ContinuousLinearMap.smul_apply,smul_eq_mul] }
  have hb (A : Plane →L[ℝ] ℝ) : ‖L A‖ ≤ 1*‖A‖ := by
    rw [one_mul]
    exact (e.norm_map A).le
  exact ⟨L.mkContinuous 1 hb,h⟩

theorem reverse_orbit (sol : solves m X P) :
    solves m (fun t => X (-t)) (fun t => -P (-t)) := by
  intro t
  obtain ⟨dx,v,dv,hv⟩ := sol (-t)
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  constructor
  · simpa only [Function.comp_def,smul_neg,neg_smul,one_smul] using dx.scomp t hneg
  · refine ⟨v,?_,?_⟩
    · simpa only [Function.comp_def,neg_smul,one_smul,neg_neg] using! (dv.scomp t hneg).neg
    · intro w
      simpa only [norm_neg] using hv w

theorem unit_force (hm : Coefficient m C) (sol : solves m X P)
    (he : energy m X P 0 = 1) (t : ℝ) :
    HasDerivAt P (force m (X t)) t := by
  obtain ⟨v,dv,hv⟩ := (sol t).2
  have hvf : v = force m (X t) := by
    apply same_vector
    intro y
    have sym (u w : Plane) : inner ℝ u w = inner ℝ w u := real_inner_comm _ _
    rw [sym v y,sym (force m (X t)) y,hv,force_inner,
      momentum_square hm.diff hm.pos sol he t]
    field_simp [(hm.pos (X t)).ne'] <;> ring
  exact hvf ▸ dv

theorem speed_square (hm : Coefficient m C) (sol : solves m X P)
    (he : energy m X P 0 = 1) (t : ℝ) :
    ‖velocity m X P t‖^2 = 4/m (X t) := by
  rw [velocity,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    momentum_square hm.diff hm.pos sol he t]
  field_simp [(hm.pos (X t)).ne'] <;> ring

theorem velocity_derivative (hm : Coefficient m C) (sol : solves m X P)
    (he : energy m X P 0 = 1) (t : ℝ) :
    HasDerivAt (velocity m X P)
      ((‖velocity m X P t‖^2/2) • force m (X t) -
       (fderiv ℝ m (X t) (velocity m X P t) / m (X t)) • velocity m X P t) t := by
  let b := fderiv ℝ m (X t) (velocity m X P t)
  have hd : HasDerivAt (fun s => m (X s)) b t :=
    (hm.diff (X t)).hasFDerivAt.comp_hasDerivAt t (sol t).1
  have hc := ((hasDerivAt_const t (2:ℝ)).div hd (hm.pos (X t)).ne').smul (unit_force hm sol he t)
  have hcoef : (0*m (X t)-2*b)/(m (X t))^2 = -(b / m (X t))*(2/m (X t)) := by
    field_simp [(hm.pos (X t)).ne'] <;> ring
  have hs : ‖velocity m X P t‖^2/2 = 2/m (X t) := by
    rw [speed_square hm sol he]
    ring
  rw [hs]
  rw [hcoef,mul_smul,neg_smul] at hc
  rw [sub_eq_add_neg]
  exact hc


variable {J : (Plane →L[ℝ] ℝ) →L[ℝ] Plane}

theorem euclidean_derivative (hr : ∀ A v, inner ℝ (J A) v = A v)
    {f : Plane → ℝ} {x : Plane} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (J (fderiv ℝ f x))) x := by
  have he : innerSL ℝ (J (fderiv ℝ f x)) = fderiv ℝ f x := by
    ext y
    exact hr _ y
  rw [he]
  exact hf.hasFDerivAt

theorem acceleration_eq (hr : ∀ A v, inner ℝ (J A) v = A v)
    (m : Plane → ℝ) (x q : Plane) :
    conformalAcceleration (m x) (J (fderiv ℝ m x)) q =
      (‖q‖^2/2) • force m x - (fderiv ℝ m x q / m x) • q := by
  have hF : force m x = (1/m x) • J (fderiv ℝ m x) := by
    apply same_vector
    intro y
    rw [show inner ℝ (force m x) y = inner ℝ y (force m x) by exact real_inner_comm _ _,
      force_inner,real_inner_smul_left,hr]
  rw [conformalAcceleration,hr,hF,← mul_smul]
  have he : (‖q‖^2/2)*(1/m x) = ‖q‖^2/(2*m x) := by ring
  rw [he]

theorem curvature_eq (hr : ∀ A v, inner ℝ (J A) v = A v)
    (m f : Plane → ℝ) (x q : Plane) :
    inner ℝ (J (fderiv ℝ (fderiv ℝ f) x q)) q +
      inner ℝ (J (fderiv ℝ f x)) (conformalAcceleration (m x) (J (fderiv ℝ m x)) q) =
      metricHessian m f x q := by
  rw [hr,hr,acceleration_eq hr,metricHessian,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  ring

/-- Uniform acceleration lower bound for Hamilton time. The factor
four is forced by the derivative of |p|²/m with respect to p. -/
theorem positive_along_orbit {f : Plane → ℝ} {δ : ℝ}
    (hm : Coefficient m C) (sol : solves m X P)
    (he : energy m X P 0 = 1) (hδ : 0 < δ) {s : ℝ}
    (hv : Positive m f δ (X s)) :
    4*δ/C ≤ metricHessian m f (X s) (velocity m X P s) := by
  refine le_trans ?_ (hv.2 (velocity m X P s))
  rw [speed_square hm sol he]
  calc
    4*δ/C = δ*(4/C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (hm.pos _) (hm.upper _)) hδ.le

theorem adjust_velocity {g q : Plane} {b : ℝ}
    (hb : 0 ≤ b) (ha : -b ≤ inner ℝ g q) :
    ∃ u : Plane, 0 ≤ inner ℝ g u ∧ ‖g‖*‖u-q‖ ≤ b := by
  by_cases hn : 0 ≤ inner ℝ g q
  · exact ⟨q,hn,by simpa using hb⟩
  have hg : g ≠ 0 := fun hz => hn (by simp [hz])
  have hp : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let c := -(inner ℝ g q) / ‖g‖^2
  have hc : 0 ≤ c := div_nonneg (neg_nonneg.mpr (lt_of_not_ge hn).le) (sq_nonneg _)
  refine ⟨q + c • g,?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    unfold c
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')]
    linarith
  · rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
    calc
      ‖g‖*(c*‖g‖) = c*‖g‖^2 := by ring
      _ = -(inner ℝ g q) := div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')
      _ ≤ b := by linarith

/-- The trajectory is an actual solution at energy one. A reversed
branch can use reverse_orbit with the initial momentum negated. -/
theorem trace_of_hamilton {ι : Type*} {v : ι → Plane → ℝ} {i : ι}
    {τ δ t : ℝ} (hm : Coefficient m C) (sol : solves m X P)
    (he : energy m X P 0 = 1) (hδ : 0 < δ) (hτ : 0 < τ) (ht : τ ≤ t)
    (hconv : ∀ s ∈ Icc 0 t, Positive m (v i) δ (X s))
    (hangle : -((4*δ/C)*τ/4) ≤ fderiv ℝ (v i) (X 0) (velocity m X P 0)) :
    ConformalTrace v τ (4*δ/C) (i,X 0,X t) := by
  obtain ⟨J,hJ⟩ := plane_riesz
  let dm := fun x => J (fderiv ℝ m x)
  let g := fun x => J (fderiv ℝ (v i) x)
  let H := fun x => J.comp (fderiv ℝ (fderiv ℝ (v i)) x)
  let q := velocity m X P
  have hp : 0 < C := hm.cp
  have ha : -((4*δ/C)*τ/4) ≤ inner ℝ (g (X 0)) (q 0) := by
    unfold g q
    rw [hJ]
    exact hangle
  obtain ⟨u,href,hclose⟩ := adjust_velocity (by positivity) ha
  refine ⟨t,‖g (X 0)‖,X,q,m,dm,g,H,u,ht,rfl,rfl,fun s _ => hm.pos _,
    fun s _ => euclidean_derivative hJ (hm.diff _),fun s _ => (sol s).1,?_,?_,?_,?_,
    le_rfl,href,hclose⟩
  · intro s _
    unfold dm
    rw [acceleration_eq hJ]
    exact velocity_derivative hm sol he s
  · intro s hs
    exact euclidean_derivative hJ (hconv s hs).1.first
  · intro s hs
    exact (J.hasFDerivAt).comp (X s) (hconv s hs).1.second.hasFDerivAt
  · intro s hs _
    exact (positive_along_orbit hm sol he hδ (hconv s hs)).trans_eq
      (curvature_eq hJ m (v i) (X s) (q s)).symm


/-- A momentum aperture chosen before the spatial point, medium and
times. The reference momentum p has the favorable orientation. -/
def capRadius (C D δ τ : ℝ) := δ*τ / (2*C^2*(D+1))

theorem cap_positive {D δ τ : ℝ} (hC : 0 < C) (hd : 0 ≤ D)
    (hδ : 0 < δ) (hτ : 0 < τ) : 0 < capRadius C D δ τ := by
  unfold capRadius
  positivity

theorem cap_angle {D δ τ : ℝ} {f : Plane → ℝ} {x p q : Plane}
    (hm : Coefficient m C) (hδ : 0 < δ) (hτ : 0 < τ)
    (hd : ‖fderiv ℝ f x‖ ≤ D) (hp : 0 ≤ fderiv ℝ f x p)
    (hq : ‖p-q‖ ≤ capRadius C D δ τ) :
    -((4*δ/C)*τ/4) ≤ fderiv ℝ f x ((2/m x) • q) := by
  have hC := hm.cp
  have hx := hm.pos x
  have hD := (norm_nonneg _).trans hd
  have hb : 2/m x ≤ 2*C := by
    rw [show 2/m x = 2*(1/m x) by ring]
    exact mul_le_mul_of_nonneg_left (hm.inv x) (by norm_num)
  let L := fderiv ℝ f x
  have hdiff : L p - L q ≤ (D+1)*capRadius C D δ τ := by
    rw [← map_sub]
    exact (le_abs_self _).trans ((L.le_opNorm (p-q)).trans
      (mul_le_mul (hd.trans (le_add_of_nonneg_right zero_le_one)) hq
        (norm_nonneg _) (by positivity)))
  have hs : (2/m x)*(L p - L q) ≤ (4*δ/C)*τ/4 := by
    calc
      _ ≤ (2/m x)*((D+1)*capRadius C D δ τ) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ ≤ (2*C)*((D+1)*capRadius C D δ τ) :=
        mul_le_mul_of_nonneg_right hb (mul_nonneg (by positivity)
          (cap_positive hC hD hδ hτ).le)
      _ = _ := by
        unfold capRadius
        field_simp [hC.ne',(by positivity : D+1 ≠ 0)] <;> ring
  rw [map_smul,smul_eq_mul]
  have hplus : 0 ≤ (2/m x)*(L p) := mul_nonneg (by positivity) hp
  change -((4*δ/C)*τ/4) ≤ (2/m x)*(L q)
  linarith only [hplus,hs]

/-- Bound for the physical position of a unit energy trajectory.
Only the upper bound on the inverse metric is used after the speed
identity. The scalar projection is taken on its actual displacement. -/
theorem path_radius (hm : Coefficient m C) (sol : solves m X P)
    (he : energy m X P 0 = 1) {s : ℝ} (hs : 0 ≤ s) :
    dist (X s) (X 0) ≤ 2*C*s := by
  have hC := hm.cp
  have hv (z : ℝ) : ‖velocity m X P z‖ ≤ 2*C := by
    have hsq := speed_square hm sol he z
    have h₀ := hm.inv (X z)
    apply le_of_sq_le_sq _ (by positivity)
    rw [hsq,show 4/m (X z) = 4*(1/m (X z)) by ring]
    linarith only [h₀,mul_nonneg hC.le (sub_nonneg.mpr hm.one)]
  let w := X s-X 0
  let F := fun z : ℝ => (‖w‖*(2*C))*z - inner ℝ w (X z)
  let d := fun z => ‖w‖*(2*C) - inner ℝ w (velocity m X P z)
  have hf (z : ℝ) (_ : z ∈ Icc 0 s) : HasDerivAt F (d z) z := by
    have hinner : HasDerivAt (fun r => inner ℝ w (X r))
        (inner ℝ w (velocity m X P z)) z :=
      (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt z (sol z).1
    simpa only [F,d,mul_one] using! ((hasDerivAt_id' z).const_mul (‖w‖*(2*C))).sub hinner
  have hn (z : ℝ) (_ : z ∈ Icc 0 s) : 0 ≤ d z :=
    sub_nonneg.mpr (((le_abs_self _).trans (abs_real_inner_le_norm w (velocity m X P z))).trans
      (mul_le_mul_of_nonneg_left (hv z) (norm_nonneg _)))
  have hstep := increase_of_derivative hs hf hn
  have hw : ‖w‖^2 ≤ ‖w‖*(2*C*s) := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ w (X s - X 0) ≤ _
    rw [inner_sub_right]
    unfold F at hstep
    linarith only [hstep]
  rw [dist_eq_norm_sub]
  change ‖w‖ ≤ _
  rcases (norm_nonneg w).eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  rw [sq] at hw
  exact le_of_mul_le_mul_left hw hp


/-- Construct a branch directly from an incoming covector. The ball
condition is an optional sufficient way to check the trajectory
hypothesis of trace_of_hamilton. It need not hold outside this ball. -/
theorem trace_from_cap {ι : Type*} {v : ι → Plane → ℝ} {i : ι}
    {τ δ D T : ℝ} {x p q : Plane} (hm : Coefficient m C)
    (hδ : 0 < δ) (hτ : 0 < τ) (ht : τ ≤ T)
    (hd : ‖fderiv ℝ (v i) x‖ ≤ D) (hp : 0 ≤ fderiv ℝ (v i) x p)
    (hq : ‖p-q‖ ≤ capRadius C D δ τ) (he : ‖q‖^2 = m x)
    (hconv : ∀ y ∈ Metric.closedBall x (2*C*T), Positive m (v i) δ y) :
    ∃ X P : ℝ → Plane, X 0 = x ∧ P 0 = q ∧ solves m X P ∧
      (∀ s, energy m X P s = 1) ∧
      ∀ t ∈ Icc τ T, ConformalTrace v τ (4*δ/C) (i,x,X t) := by
  obtain ⟨X,P,hx,hp₀,sol,hunit⟩ := hamilton_exists hm x q he
  refine ⟨X,P,hx,hp₀,sol,hunit,?_⟩
  intro t hmem
  have ha : -((4*δ/C)*τ/4) ≤ fderiv ℝ (v i) (X 0) (velocity m X P 0) := by
    rw [velocity,hx,hp₀]
    exact cap_angle hm hδ hτ hd hp hq
  have hc (s : ℝ) (hs : s ∈ Icc 0 t) : Positive m (v i) δ (X s) := by
    apply hconv
    rw [Metric.mem_closedBall,← hx]
    exact (path_radius hm sol (hunit 0) hs.1).trans
      (mul_le_mul_of_nonneg_left (hs.2.trans hmem.2) (mul_nonneg (by norm_num) hm.cp.le))
  have htrace := trace_of_hamilton (v := v) (i := i) hm sol (hunit 0) hδ hτ hmem.1 hc ha
  rw [hx] at htrace
  exact htrace

/-- The invariant used by the ordered kernel and its iteration. -/
theorem rise_of_hamilton {ι : Type*} {v : ι → Plane → ℝ} {i : ι}
    {τ δ t : ℝ} (hm : Coefficient m C) (sol : solves m X P)
    (he : energy m X P 0 = 1) (hδ : 0 < δ) (hτ : 0 < τ) (ht : τ ≤ t)
    (hconv : ∀ s ∈ Icc 0 t, Positive m (v i) δ (X s))
    (hangle : -((4*δ/C)*τ/4) ≤ fderiv ℝ (v i) (X 0) (velocity m X P 0)) :
    δ*τ^2/C ≤ v i (X t) - v i (X 0) := by
  have hC := hm.cp
  obtain ⟨T,D,r,q,m',dm,g,H,u,hT,hx,hy,hpos,_,hr,hq,hw,hh,conv,hg,href,hclose⟩ :=
    trace_of_hamilton (v := v) (i := i) hm sol he hδ hτ ht hconv hangle
  rw [show δ*τ^2/C = (4*δ/C)*τ^2/4 by ring]
  exact conformal_trajectory (i := i) v hτ (by positivity : 0 < 4*δ/C) hT r q m' dm g H u
    hx hy hpos hr hq hw hh conv hg href hclose

#print axioms same_vector
#print axioms plane_riesz
#print axioms reverse_orbit
#print axioms unit_force
#print axioms speed_square
#print axioms velocity_derivative
#print axioms euclidean_derivative
#print axioms acceleration_eq
#print axioms curvature_eq
#print axioms positive_along_orbit
#print axioms adjust_velocity
#print axioms trace_of_hamilton
#print axioms cap_positive
#print axioms cap_angle
#print axioms path_radius
#print axioms trace_from_cap
#print axioms rise_of_hamilton

end Helmholtz.Nontrapping.EscapeGraph
end
