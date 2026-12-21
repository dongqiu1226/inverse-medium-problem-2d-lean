import NextB2Adjoint

/-! Recover the normal kernel on two copies of the larger disk.
The single-source formula in HourEPolar cannot be applied directly
because a dual test need not be supported on the unit disk. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.P1S5Gain (cap cap_bound cap_same)
open MeasureTheory Filter Set Metric
open scoped Real ENNReal
set_option maxHeartbeats 2100000

variable {s : Survey} {a : Medium} {S : Set Medium}

theorem radial_int (hs : s.Valid S) (ha : a ∈ S) (v : Contrast) :
    ∀ᵐ x ∂insideE s, Integrable (fun y => localized s v y / s.j a x y) volume := by
  have hg := hs.geom a ha
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae ((cap_bound s.D).row v)] with x hx hrow
  have hm : Measurable (s.j a x) := hg.2.2.1.comp (measurable_const.prodMk measurable_id)
  refine (hrow.1.norm.const_mul s.c⁻¹).mono'
    ((local_meas _ _).div hm).aestronglyMeasurable ?_
  filter_upwards [(show ∀ᵐ y : Plane, y ≠ x from ae_iff.mpr (by simp))] with y hy
  change ‖localized s v y/s.j a x y‖ ≤ s.c⁻¹ * ‖cap s.D (x-y)*v y‖
  by_cases h : y ∈ ball (0:Plane) s.D
  · have hq : Distinct s.D (x,y) := ⟨hx,h,hy.symm⟩
    have ht : s.c*‖x-y‖ ≤ s.j a x y := (hg.2.2.2.2 _ hq).1
    have hm' : 0 < s.c*‖x-y‖ := mul_pos s.hc hq.gap
    have hu : ‖x-y‖ ≤ 2*s.D := by
      linarith [mem_ball_zero_iff.mp h,mem_ball_zero_iff.mp hx,norm_sub_le x y]
    rw [localized,norm_div,norm_mul,Real.norm_of_nonneg (cut_nonneg _ _),
      Real.norm_of_nonneg (hm'.trans_le ht).le,cap_same _ _ hu,norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖x-y‖⁻¹)]
    exact (div_le_div₀ (norm_nonneg _) (mul_le_of_le_one_left (norm_nonneg _) (cut_le s y))
      hm' ht).trans_eq (by rw [div_eq_mul_inv,mul_inv_rev] <;> ring)
  have hh : radiusMid s ≤ ‖y‖ := (mid_lt s).le.trans (by simpa [mem_ball] using h)
  rw [localized,cut_zero hh,zero_mul,zero_div,norm_zero]
  exact mul_nonneg (inv_nonneg.mpr s.hc.le) (norm_nonneg _)

def halfChord (s : Survey) (a : Medium) (v : Contrast) (x : Plane)
    (σ : Bool) (θ : ℝ) :=
  ∫ t in Ioc 0 (fanDuration s a x σ θ),
    localized s v (fanMap s a x σ (θ,t)) / a.n (fanMap s a x σ (θ,t))

theorem whole_disk (hs : s.Valid S) (ha : a ∈ S) (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (v : Contrast) :
    ∀ᵐ x ∂insideE s, angularE s a (J s a v) x =
      ∫ y, (2/s.j a x y)*localized s v y := by
  obtain ⟨T,ht⟩ := flight_exists h
  have hr := ht.optical_rep (filtered s v) (local_meas s v) (local_mem s v).coeFn_toLp.symm
  have hp : ∀ᵐ x ∂insideE s, ∀ σ : Bool, Coarea s.b a (fanMap s a x σ)
      (fanDuration s a x σ) (s.j a x) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball s.hb.le) h.coordinates
  filter_upwards [h.change.null _ hr,h.change.through,hp,radial_int hs ha v]
    with x hx htime hpolar hi
  have hsplit : (fun θ => J s a v (s.entry a x θ)) =ᵐ[circle]
      fun θ => halfChord s a v x true θ + halfChord s a v x false θ := by
    filter_upwards [hx,htime] with θ hθ he
    exact hθ.2.trans (split_interval _ he.1 he.2 hθ.1)
  have hj : Measurable (s.j a x) :=
    (hs.geom a ha).2.2.1.comp (measurable_const.prodMk measurable_id)
  let f := fun y => (localized s v y/s.j a x y)/a.n y
  have hf : Measurable f := ((local_meas _ _).div hj).div a.cont.measurable
  have hsup (y : Plane) (hy : s.D ≤ ‖y‖) : f y = 0 := by
    simp only [f,localized,cut_zero ((mid_lt s).le.trans hy),zero_mul,zero_div]
  have hcancel : (fun y => f y*a.n y) = fun y => localized s v y/s.j a x y := by
    funext y
    exact div_mul_cancel₀ _ (a.pos y).ne'
  have hgi : Integrable (fun y => f y*a.n y) volume := by rw [hcancel];exact hi
  have hhalf (σ : Bool) : Integrable (halfChord s a v x σ) circle ∧
      (∫ θ, halfChord s a v x σ θ ∂circle) = ∫ y, localized s v y/s.j a x y := by
    obtain ⟨hI,hV⟩ := (hpolar σ).formula s.hb.le f hf hsup hgi
    let H := fun θ => ∫ t in Ioc 0 (fanDuration s a x σ θ),
        f (fanMap s a x σ (θ,t))*s.j a x (fanMap s a x σ (θ,t))
    have hH : H =ᵐ[circle] halfChord s a v x σ := by
      filter_upwards [(hpolar σ).nonzero] with θ hθ
      apply integral_congr_ae
      filter_upwards [hθ] with t hne
      let y := fanMap s a x σ (θ,t)
      have hn : s.j a x y ≠ 0 := hne
      change (localized s v y / s.j a x y / a.n y)*s.j a x y = localized s v y / a.n y
      field_simp [hn,(a.pos y).ne']
    refine ⟨hI.congr hH,(integral_congr_ae hH.symm).trans ?_⟩
    exact hV.trans (by rw [hcancel])
  unfold angularE
  rw [integral_congr_ae hsplit,integral_add (hhalf true).1 (hhalf false).1,
    (hhalf true).2,(hhalf false).2,← two_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

def normalPair (s : Survey) (a : Medium) (v : Contrast) (w : Plane × Plane) :=
  localized s v w.1*((2/s.j a w.1 w.2)*localized s v w.2)

theorem pair_normal (hs : s.Valid S) (ha : a ∈ S) (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (v : Contrast) :
    ‖J s a v‖^2 = ∫ x, ∫ y, normalPair s a v (x,y) := by
  rw [← real_inner_self_eq_norm_sq,back_pair h]
  apply integral_congr_ae
  have he := (ae_restrict_iff' measurableSet_ball).mp (whole_disk hs ha h v)
  filter_upwards [he] with x hx
  by_cases hm : x ∈ ball (0:Plane) s.D
  · rw [back,hx hm,← mul_assoc,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold normalPair localized
    ring
  have hh := cut_zero ((mid_lt s).le.trans (show s.D ≤ ‖x‖ by simpa [mem_ball] using hm))
  simp [back,normalPair,localized,hh]

end Helmholtz.Simple.Upper.HalfOrder
end
