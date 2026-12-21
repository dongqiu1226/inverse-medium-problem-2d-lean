import HourFKinetic

/-! A compactly cut solution can be tested against every smooth function
on the whole plane. There is no artificial boundary source at |z|=4.
The two first derivatives below are local weak derivatives. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open InnerProductSpace Laplacian
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

abbrev interior := Metric.ball (0:ℂ) 3

theorem interior_small : closure interior ⊆ Metric.ball (0:ℂ) 4 :=
  (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by norm_num))

variable {φ : C(ℂ,ℝ)}

def cutTest (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ interior) (g : SmoothPlane) :
    CompactTest :=
  ⟨⟨cplx φ * (g.val : ℂ → ℂ),(cplx_smooth hs).continuous.mul g.val.continuous⟩,
    (cplx_smooth hs).mul g.property,by
      intro z hz
      have h : φ z = 0 := by
        by_contra hn
        have h' := hh (subset_tsupport _ hn)
        rw [interior,Metric.mem_ball,dist_zero_right] at h'
        linarith
      change (φ z:ℂ) * g.val z = 0
      rw [h,Complex.ofReal_zero,zero_mul]⟩

theorem cut_support (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ interior) (g : SmoothPlane) :
    tsupport (cutTest hs hh g).val ⊆ interior := by
  apply Subset.trans _ hh
  apply closure_mono
  intro z hz
  change (φ z:ℂ) * g.val z ≠ 0 at hz
  exact fun he => hz (by rw [he,Complex.ofReal_zero,zero_mul])

theorem cut_insert (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ interior) (g : SmoothPlane) :
    insertTest (cutTest hs hh g) = spatial φ (projectSmooth g) := by
  rw [spatial,projectSmooth,pointwise_embed]
  rfl

theorem dcut_support (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ interior) (e : ℂ) :
    tsupport (derivCut φ hs e) ⊆ interior :=
  (tsupport_fderiv_apply_subset ℝ e).trans hh

def sideTest (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ interior)
    (g : SmoothPlane) (e : ℂ) :=
  cutTest (dcut_smooth hs e) (dcut_support hs hh e) g

def freeSmooth (s : ℝ) (g : SmoothPlane) : C(ℂ,ℂ) :=
  ⟨kinetic s g.val,by
    have hd : Continuous (Δ (g.val : ℂ → ℂ)) := by
      have he : Δ (g.val : ℂ → ℂ) =
          diff 1 (diff 1 g.val) + diff Complex.I (diff Complex.I g.val) :=
        funext (lap_sides g.property)
      rw [he]
      exact (diff_smooth 1 (diff_smooth 1 g.property)).continuous.add
        (diff_smooth _ (diff_smooth _ g.property)).continuous
    exact ((continuous_const (y:=-(s^2:ℝ))).smul hd).sub g.val.continuous⟩

abbrev freeTrace (s : ℝ) (g : SmoothPlane) := embed area ((freeSmooth s g).comp coordinates)

theorem cut_kinetic (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ interior)
    (g : SmoothPlane) (s : ℝ) :
    freeDifferential s (cutTest hs hh g) = spatial φ (freeTrace s g) +
      ((s^2:ℝ):ℂ) • (spatial (lapCut φ hs) (projectSmooth g) -
        (2:ℂ) • (testDiff (sideTest hs hh g 1) 1 +
          testDiff (sideTest hs hh g Complex.I) Complex.I)) := by
  unfold freeDifferential freeTrace spatial projectSmooth testDiff
  rw [pointwise_embed,pointwise_embed,← map_add,← map_smul,← map_sub,← map_smul,← map_add]
  apply congrArg (embed area)
  apply ContinuousMap.ext
  intro z
  let x := coordinates z
  change kinetic s (cplx φ * (g.val : ℂ → ℂ)) x =
    cplx φ x * kinetic s g.val x + ((s^2:ℝ):ℂ) •
      (cplx (lapCut φ hs) x * g.val x - (2:ℂ) •
        (diff 1 (cplx (derivCut φ hs 1) * (g.val : ℂ → ℂ)) x +
          diff Complex.I (cplx (derivCut φ hs Complex.I) * (g.val : ℂ → ℂ)) x))
  rw [kinetic_product (cplx_smooth hs) g.property,lap_cplx hs,diff_cplx hs,diff_cplx hs,
    Complex.real_smul]
  rfl

def forcing (M : Model ℂ) (s : ℝ) (hs : ContDiff ℝ ∞ φ) (u g a b : Waves area) :=
  spatial φ (g + baseOp area coordinates M u) -
    ((s^2:ℝ):ℂ) • (spatial (lapCut φ hs) u + (2:ℂ) •
      (spatial (derivCut φ hs 1) a + spatial (derivCut φ hs Complex.I) b))

theorem side_ibp (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ interior)
    (f : SmoothPlane) {e : ℂ} {u a : Waves area} (ha : DerivativeOn interior u a e) :
    inner ℂ (testDiff (sideTest hs hh f e) e) u =
      -inner ℂ (projectSmooth f) (spatial (derivCut φ hs e) a) := by
  have he := ha (sideTest hs hh f e)
    (cut_support (dcut_smooth hs e) (dcut_support hs hh e) f)
  rw [sideTest,cut_insert,← adjoint_inner_right,spatial_self] at he
  exact (neg_eq_iff_eq_neg.mp he.symm)

set_option maxHeartbeats 1500000 in
theorem weak_cut (M : Model ℂ) {s : ℝ} {u g a b : Waves area}
    (hw : Weak insertTest (freeDifferential s) (baseOp area coordinates M) u g)
    (ha : DerivativeOn interior u a 1) (hb : DerivativeOn interior u b Complex.I)
    (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ interior) (f : SmoothPlane) :
    inner ℂ (freeTrace s f) (spatial φ u) =
      inner ℂ (projectSmooth f) (forcing M s hs u g a b) := by
  have he := hw (cutTest hs hh f)
  rw [differential,inner_sub_left,← adjoint_inner_right,self_base,cut_insert,
    ← adjoint_inner_right,spatial_self,← adjoint_inner_right,spatial_self,
    cut_kinetic,inner_add_left,← adjoint_inner_right,spatial_self,
    inner_smul_left,Complex.conj_ofReal,inner_sub_left,← adjoint_inner_right,spatial_self,
    inner_smul_left,map_ofNat,inner_add_left,side_ibp hs hh f ha,side_ibp hs hh f hb] at he
  rw [forcing,inner_sub_right,map_add,inner_add_right,inner_smul_right,inner_add_right,
    inner_smul_right,inner_add_right]
  linear_combination he

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
