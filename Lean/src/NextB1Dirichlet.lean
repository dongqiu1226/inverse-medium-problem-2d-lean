import NextB1Variation

/-! Identify all three Jacobi determinants on one time axis. Rebase
the scalar field at an arbitrary point of that axis before reading
off the shorter determinant. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (solution components)
open Helmholtz.WFB1.Rays (gauss gauss_regular)
open Helmholtz.WFB1.Jacobi (Path FieldAt field_value)
open Helmholtz.Paper.Stationary.Critical (OrderedJacobi ForwardJacobi)
open Helmholtz.Simple.FiniteMorse.RealArc (JacobiOn BasisPair)
open scoped Topology Real ContDiff unitInterval
set_option maxHeartbeats 2800000

variable {n : Medium} {b r R T t u : ℝ} {x y v : Plane} {Z : Orbit} {s : Survey}
  {j p c k : ℝ → ℝ}

theorem UnitRay.curved (h : UnitRay b n x v Z) (hn : ContDiff ℝ 4 n.n) :
    Continuous (curvatureTime n Z) :=
  (gauss_regular hn).continuous.comp (continuous_iff_continuousAt.mpr
    fun t => (components h.sol t).1.continuousAt)

theorem dirichlet {K : ℝ → ℝ} (hc : Continuous K) (hT : 0 < T) :
    ∃ j p, JacobiOn K j p T ∧ j 0 = 0 ∧ p 0 = 1 := by
  let Q : Path := ⟨fun u => K (T*u),hc.comp (continuous_const.mul continuous_subtype_val)⟩
  obtain ⟨_,F,j,p,_,he,hj,hp,h₀,h₁,_⟩ := Jacobi.field hT Q
  refine ⟨j,p,?_,h₀,h₁⟩
  intro u hu
  let z : I := ⟨u/T,div_nonneg hu.1 hT.le,(div_le_one hT).mpr hu.2⟩
  have hh : K (T*(u/T)) = F (T*(u/T)) := he z
  rw [mul_div_cancel₀ _ hT.ne'] at hh
  exact ⟨hj u hu,by rw [hh,neg_mul]; exact hp u hu⟩

theorem UnitRay.field_read (h : UnitRay b n x v Z) (hn : ContDiff ℝ 4 n.n)
    (hj : JacobiOn (curvatureTime n Z) j p T) (h₀ : j 0 = 0) (h₁ : p 0 = 1)
    (ht : t ∈ Ioc 0 T) (he : (Z t).1 = y) (hy : ‖y‖ ≤ b) (hxy : x ≠ y) (hR : b < R) :
    localJ R n x y = j t := by
  have hp : ValidPair n b x y := ⟨h.simple,h.start,hy⟩
  have hd := (h.axis_at ht.1 he hy).1
  have hf : FieldAt t (curvature n x y) (j t) := by
    refine ⟨ht.1,curvatureTime n Z,j,p,(h.curved hn).continuousOn,?_,?_,?_,h₀,h₁,rfl⟩
    · intro u
      rw [hp.curvature_eq hn,path,h.link_at he hy,rescaleOrbit]
      rfl
    · exact fun u hu => (hj u ⟨hu.1,hu.2.trans ht.2⟩).1
    intro u hu
    rw [← neg_mul]
    exact (hj u ⟨hu.1,hu.2.trans ht.2⟩).2
  rw [localJ_eq (h.start.trans_lt hR) (hy.trans_lt hR) hxy,spreading,hd]
  exact (field_value hf).symm

theorem moved {K : ℝ → ℝ} (hj : JacobiOn K j p T) (ht : t ∈ Icc 0 T) :
    JacobiOn (fun r => K (t+r)) (fun r => j (t+r)) (fun r => p (t+r)) (T-t) := by
  intro r hr
  obtain ⟨hh,hi⟩ := hj (t+r) ⟨add_nonneg ht.1 hr.1,by linarith [hr.2]⟩
  have hd := (hasDerivAt_id' r).const_add t
  exact ⟨by simpa only [Function.comp_def,mul_one] using hh.comp r hd,
    by simpa only [Function.comp_def,mul_one] using hi.comp r hd⟩

theorem UnitRay.ordered (h : UnitRay b n x v Z) (hn : ContDiff ℝ 4 n.n)
    (hg : BasisPair (curvatureTime n Z) c k j p T) (hR : b < R)
    (ht : t ∈ Icc 0 T) (hL : t < u) (hU : u ≤ T)
    (ha : ‖(Z t).1‖ ≤ b) (hb : ‖(Z u).1‖ ≤ b) (he : (Z t).1 ≠ (Z u).1) :
    ForwardJacobi (curvatureTime n Z) T t u (localJ R n (Z t).1 (Z u).1) := by
  let f := fun w => c t*j w + (-j t)*c w
  let g := fun w => c t*p w + (-j t)*k w
  have hf : JacobiOn (curvatureTime n Z) f g T := combine hg.2.1 hg.1 (c t) (-j t)
  have h₀ : f t = 0 := by unfold f; ring
  have h₁ : g t = 1 := by unfold g; linear_combination hg.determinant ht
  refine ⟨f,g,hf,h₀,h₁,?_⟩
  have hh := (h.shift ha).field_read hn (moved hf ht) (by simpa using h₀)
    (by simpa using h₁) (show u-t ∈ Ioc (0:ℝ) (T-t) from
      ⟨sub_pos.mpr hL,sub_le_sub_right hU t⟩)
    (by rw [translate,show t+(u-t) = u by ring]) hb he hR
  simpa only [show t+(u-t) = u by ring] using hh.symm

theorem UnitRay.ordered_both (h : UnitRay b n x v Z) (hn : ContDiff ℝ 4 n.n)
    (hg : BasisPair (curvatureTime n Z) c k j p T) (hR : b < R)
    (hf : Jets.Unfocal n R) (hD : SimpleDisc n R)
    (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (ha : ‖(Z t).1‖ ≤ b) (hb : ‖(Z u).1‖ ≤ b) (he : (Z t).1 ≠ (Z u).1) :
    OrderedJacobi (curvatureTime n Z) T t u (localJ R n (Z t).1 (Z u).1) := by
  refine ⟨?_,?_⟩
  · rw [localJ_eq (ha.trans_lt hR) (hb.trans_lt hR) he]
    exact hf _ _ (ha.trans hR.le) (hb.trans hR.le) he
  rcases lt_or_gt_of_ne (show t ≠ u from fun h => he (by rw [h])) with hL|hL
  · rw [min_eq_left hL.le,max_eq_right hL.le]
    exact h.ordered hn hg hR ht hL hu.2 ha hb he
  rw [min_eq_right hL.le,max_eq_left hL.le,localJ_symmetric hD hn]
  exact h.ordered hn hg hR hu hL ht.2 hb ha he.symm

#print axioms UnitRay.field_read
#print axioms UnitRay.ordered_both
end Helmholtz.Simple.Upper.Incoming.Boundary
end
