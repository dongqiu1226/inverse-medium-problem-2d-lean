import HourERecovery

/-! The reverse map in the test identity must be integrated on the
support of the cutoff, which can be larger than the contrast disk.
Here both polar changes of variables are made on that larger set.
No a.e. assertion in the unit disk is used outside its domain. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open MeasureTheory Set Filter Metric
open scoped Real
set_option maxHeartbeats 2200000

variable {s : Survey} {S : Set Medium} {a b : Medium} {x : Plane}

abbrev insideE (s : Survey) := (volume : Measure Plane).restrict (ball (0:Plane) s.D)

structure DiskChangeE (s : Survey) (a : Medium) : Prop where
  null : ∀ p : EndsE → Prop, (∀ᵐ q ∂incomingMeasure s.b, p q) →
    ∀ᵐ x ∂insideE s, ∀ᵐ θ ∂circle, p (s.entry a x θ)
  through : ∀ᵐ x ∂insideE s, ∀ᵐ θ ∂circle, 0 ≤ s.center a x θ ∧
    s.center a x θ ≤ actualExit s.b a (s.entry a x θ)
  polar : ∀ᵐ x ∂insideE s, ∀ σ : Bool,
    (∀ᵐ θ ∂circle, ∀ᵐ t ∂(volume.restrict
        (Ioc 0 (duration a (actualExit s.b) (s.entry a) (s.center a) x θ σ))),
      s.j a x (point a (actualFlow s.b) (s.entry a) (s.center a) x θ σ t) ≠ 0) ∧
    ∀ g : Plane → ℝ, Measurable g → (∀ y, 1 ≤ ‖y‖ → g y = 0) →
      Integrable (fun y => g y*a.n y) volume →
      let H := fun θ => ∫ t in Ioc 0 (duration a (actualExit s.b) (s.entry a) (s.center a) x θ σ),
        let y := point a (actualFlow s.b) (s.entry a) (s.center a) x θ σ t
        g y*s.j a x y
      Integrable H circle ∧ (∫ θ, H θ ∂circle) = ∫ y, g y*a.n y

theorem radialE_integrable (hs : s.Valid S) (ha : a ∈ S) (b : Medium)
    (hx : x ∈ ball (0:Plane) s.D) :
    Integrable (fun y => source (contrast a b) y / s.j a x y) volume := by
  have hg := hs.geom a ha
  have hm : Measurable (s.j a x) := hg.2.2.1.comp (measurable_const.prodMk measurable_id)
  obtain ⟨_,_,hu⟩ := Helmholtz.Paper.Schur.radial_schur s.hd
  have hi := (hu 1 le_rfl x hx).2.2.1
  let M := uniformError a b
  have hn : 0 ≤ M := norm_nonneg _
  have hp := s.hc
  have hj : Integrable ((ball (0:Plane) s.D).indicator (fun y => (M/s.c)*‖x-y‖⁻¹)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (hi.const_mul _)
  refine hj.mono' ((source_meas _).div hm).aestronglyMeasurable ?_
  filter_upwards [contrast_uniform a b,show ∀ᵐ y : Plane, y ≠ x from ae_iff.mpr (by simp)] with y hy hne
  by_cases h : y ∈ D
  · have hq : Distinct s.D (x,y) := ⟨hx,disk_subset s.hd h,hne.symm⟩
    have ht : s.c*‖x-y‖ ≤ s.j a x y := (hg.2.2.2.2 _ hq).1
    have hm' : 0 < s.c*‖x-y‖ := mul_pos s.hc hq.gap
    rw [indicator_of_mem (disk_subset s.hd h),source,indicator_of_mem h,
      Real.norm_eq_abs,abs_div,abs_of_pos (hm'.trans_le ht),← div_eq_mul_inv,div_div]
    exact div_le_div₀ hn hy hm' ht
  simp only [source,indicator_of_notMem h,zero_div,norm_zero]
  exact indicator_nonneg (fun _ _ => by positivity) _

def angularE (s : Survey) (a : Medium) (g : InData s.b) (x : Plane) :=
  ∫ θ, g (s.entry a x θ) ∂circle

theorem DiskChangeE.normal (p : DiskChangeE s a) (hs : s.Valid S)
    (ha : a ∈ S) (b : Medium) :
    ∀ᵐ x ∂insideE s, angularE s a (datum s a b) x =
      normalApply (s.model a) (contrast a b) x := by
  let u := actualFlow s.b
  let τ := actualExit s.b
  let Q := s.entry a
  let P := s.center a
  let v := contrast a b
  have hv : Supported v := contrast_supported a b
  have he : ∀ᵐ q ∂incomingMeasure s.b,
      IntegrableOn (rayTrace a u v q) (Icc 0 (τ a q)) ∧
      datum s a b q = ∫ t in Icc 0 (τ a q), rayTrace a u v q t :=
    hs.rays.2.2.1 a ha v hv _ (source_meas v) (source_ae hv)
  filter_upwards [p.null _ he,p.through,p.polar,ae_restrict_mem measurableSet_ball]
    with x hx ht hp hx'
  have hsplit : (fun θ => datum s a b (Q x θ)) =ᵐ[circle]
      fun θ => segment a u τ Q P v x true θ + segment a u τ Q P v x false θ := by
    filter_upwards [hx,ht] with θ hθ hP
    exact hθ.2.trans (split_interval _ hP.1 hP.2 hθ.1)
  have hj : Measurable (s.j a x) :=
    (hs.geom a ha).2.2.1.comp (measurable_const.prodMk measurable_id)
  let g := fun y => (source v y / s.j a x y) / a.n y
  have hg : Measurable g := ((source_meas v).div hj).div a.cont.measurable
  have hsup (y : Plane) (hy : 1 ≤ ‖y‖) : g y = 0 := by
    have hy' : y ∉ D := by simpa [D,mem_ball] using hy
    simp [g,source,hy']
  have hcancel : (fun y => g y*a.n y) = fun y => source v y / s.j a x y := by
    funext y
    exact div_mul_cancel₀ _ (a.pos y).ne'
  have hgi : Integrable (fun y => g y*a.n y) volume := by
    rw [hcancel]
    exact radialE_integrable hs ha b hx'
  have hhalf (σ : Bool) : Integrable (segment a u τ Q P v x σ) circle ∧
      (∫ θ, segment a u τ Q P v x σ θ ∂circle) = radialRow (s.j a) v x := by
    obtain ⟨hI,hV⟩ := (hp σ).2 g hg hsup hgi
    let H := fun θ => ∫ t in Ioc 0 (duration a τ Q P x θ σ),
        g (point a u Q P x θ σ t)*s.j a x (point a u Q P x θ σ t)
    have hH : H =ᵐ[circle] segment a u τ Q P v x σ := by
      filter_upwards [(hp σ).1] with θ hθ
      apply integral_congr_ae
      filter_upwards [hθ] with t h
      let y := point a u Q P x θ σ t
      have hn : s.j a x y ≠ 0 := h
      change (source v y / s.j a x y / a.n y)*s.j a x y = source v y / a.n y
      field_simp [hn,(a.pos y).ne']
    refine ⟨hI.congr hH,(integral_congr_ae hH.symm).trans ?_⟩
    exact hV.trans (by rw [hcancel] <;> rfl)
  unfold angularE
  rw [integral_congr_ae hsplit,integral_add (hhalf true).1 (hhalf false).1,
    (hhalf true).2,(hhalf false).2,← two_mul,radialRow,← integral_const_mul]
  unfold normalApply
  apply integral_congr_ae
  filter_upwards [source_ae hv] with y hy
  change 2*(source v y/s.j a x y) = (2/s.j a x y)*v y
  rw [hy]
  ring

end Helmholtz.Simple.Upper
end
