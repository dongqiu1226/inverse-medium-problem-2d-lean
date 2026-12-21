import HourETrace
import WFB3ArcMeasure

/-! Lemma 5.1, direction needed for the lower bounds. Use a single
free incident field for both media. The common term on the diagonal
cancels without choosing a diagonal value for the Hankel function. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Real
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.Data (Medium Forward mismatch arcPair)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Paper.SmoothRows (cutResolvent)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Simple.Upper (Survey Observation pointField pointMass Sources)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint nearObservation measureCost sigSq)
open Helmholtz.Simple.ContinuousBand (endpoints)
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Concentration.P1S5Geometry (arc_area_exact)
set_option maxHeartbeats 3000000

local notation "ArcPt" => ℝ × ℝ
variable {k B M : ℝ} {H : Profile} {S : Set Medium} {F : Forward}
  {s : Survey} {o : Observation} {u v : Medium}

theorem endpointE_eq (B : ℝ) : endpoints (period B) = boundaryMeasure B := by
  symm
  unfold boundaryMeasure
  dsimp only
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,restrict_Ico_eq_restrict_Ioc] <;> rfl

def angleE (hb : 0 < B) : ArcPt ≃ₜ ArcPt where
  toFun z := B⁻¹ • z
  invFun z := B • z
  left_inv z := smul_inv_smul₀ hb.ne' z
  right_inv z := inv_smul_smul₀ hb.ne' z
  continuous_toFun := (continuous_const (y := B⁻¹)).smul (continuous_id (X := ArcPt))
  continuous_invFun := (continuous_const (y := B)).smul (continuous_id (X := ArcPt))

theorem angleE_map (hb : 0 < B) :
    Measure.map (angleE hb) (boundaryMeasure B) = ENNReal.ofReal (B^2) • arcPair := by
  ext U hU
  rw [Measure.map_apply (angleE hb).continuous.measurable hU,Measure.smul_apply]
  exact arc_area_exact hb U

theorem angleE_integral (hb : 0 < B) (f : ArcPt → ℝ) :
    (∫ z, f (z.1/B,z.2/B) ∂boundaryMeasure B) = B^2 * ∫ z, f z ∂arcPair := by
  have he : (fun z : ArcPt => f (z.1/B,z.2/B)) = fun z => f (angleE hb z) := by
    funext z
    rw [div_eq_inv_mul,div_eq_inv_mul] <;> rfl
  rw [he,← (angleE hb).measurableEmbedding.integral_map f,angleE_map hb,
    integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

theorem boundaryE_integral (hb : 0 < B) (hk : 0 < k)
    (P : Bool → ℝ → ℝ → ℂ) {U V : ℝ → ℝ → ℂ}
    (h : ∀ t r, U t r - V t r =
      (Real.sqrt k:ℂ) * (P false (t/B) (r/B) - P true (t/B) (r/B))) :
    measureCost (period B) U V = k * boundaryErrorSq B P := by
  let f := fun z : ArcPt => ‖P false z.1 z.2 - P true z.1 z.2‖^2
  have he : sigSq (U-V) = fun z : ArcPt => k*f (z.1/B,z.2/B) := by
    funext z
    rw [sigSq,Pi.sub_apply,Pi.sub_apply,h,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Real.sq_sqrt hk.le] <;> rfl
  rw [measureCost,he,endpointE_eq,integral_const_mul,angleE_integral hb f,
    boundary_scale hb.le,arc_sq,areaEnergy,← arcE_eq] <;> rfl

theorem pointE_axis (B t : ℝ) : boundaryPoint B t = B • axis (t/B) := by
  ext i
  fin_cases i <;> simp [axis,boundaryPoint]

/-- Point mass equations with the fundamental solution as common
singular part. Only its values in the open unit disk are prescribed. -/
def pointSourcesE (H : Profile) (s : Survey) (o : Observation) (S : Set Medium)
    (k : ℝ) : Prop :=
  ∃ w : ℝ → Wave, ∀ t,
    equation (1/k) 1 (w t) (pointMass s k t) ∧ radiates (1/k) (w t) ∧
    (∀ᵐ x ∂unitDisk, w t x = (Real.sqrt k:ℂ)*pointKernel H k s.b (t/s.b) x) ∧
    ∀ n ∈ S, equation (1/k) n.n (pointField s o n k t) (pointMass s k t) ∧
      radiates (1/k) (pointField s o n k t) ∧ Continuous (pointField s o n k t-w t)

theorem pointSourcesE.sources (h : pointSourcesE H s o S k) : Sources s o S k := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,fun n hn t => (hw t).2.2.2 n hn⟩

theorem boundaryE_point (c : ClassicalFacts H) (hm : 0 ≤ M) (hk : 1 ≤ k)
    (hp : pointSourcesE H s o S k)
    (hu : u ∈ S) (hv : v ∈ S) (hu' : MaterialBound M u.n) (hv' : MaterialBound M v.n)
    {R T : WholeMap} (hr : cutResolvent R u.n k 7 7) (ht : cutResolvent T v.n k 7 7) :
    let p := source c.relations c.nicholson (inv_lt_one_of_one_lt₀ (s.hd.trans s.hb))
      (zero_lt_one.trans_le hk) (zero_lt_one.trans (s.hd.trans s.hb)) (full_geometry (s.hd.trans s.hb))
    ∀ t r, nearObservation o.green u s.b k t r - nearObservation o.green v s.b k t r =
      (Real.sqrt k:ℂ) * (near hm hu' H k s.b (compress R) p (t/s.b) (r/s.b) -
        near hm hv' H k s.b (compress T) p (t/s.b) (r/s.b)) := by
  dsimp only
  obtain ⟨w,hw⟩ := hp
  have hb₀ : 1 < s.b := s.hd.trans s.hb
  have hb := zero_lt_one.trans hb₀
  have hq := inv_lt_one_of_one_lt₀ hb₀
  have hz := full_geometry hb₀
  have hk' := zero_lt_one.trans_le hk
  let p := source c.relations c.nicholson hq hk' hb hz
  have hP : ∀ β, ∀ᵐ x ∂unitDisk, p β x = pointKernel H k s.b β x :=
    source_value c.relations c.nicholson hq hk' hb hz
  intro t r
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hw r
  have hw' : ∀ᵐ x ∂unitDisk, w r x = (Real.sqrt k:ℂ)*p (r/s.b) x := by
    filter_upwards [h₅,hP (r/s.b)] with x hx hy
    rw [hx,hy]
  obtain ⟨hu₁,hu₂,hu₃⟩ := h₆ u hu
  obtain ⟨hv₁,hv₂,hv₃⟩ := h₆ v hv
  have gu := sourceE_trace c hm hu' hk' hr hu₁ hu₂ h₃ h₄ hu₃ hw' s.b (t/s.b)
  have gv := sourceE_trace c hm hv' hk' ht hv₁ hv₂ h₃ h₄ hv₃ hw' s.b (t/s.b)
  rw [← pointE_axis] at gu gv
  simp only [nearObservation,near]
  unfold pointField at gu gv
  linear_combination gu - gv

theorem boundaryE_eq (c : ClassicalFacts H) (hm : 0 ≤ M) (hk : 1 ≤ k)
    (hp : pointSourcesE H s o S k)
    (hu : u ∈ S) (hv : v ∈ S) (hu' : MaterialBound M u.n) (hv' : MaterialBound M v.n)
    {R T : WholeMap} (hr : cutResolvent R u.n k 7 7) (ht : cutResolvent T v.n k 7 7) :
    let p := source c.relations c.nicholson (inv_lt_one_of_one_lt₀ (s.hd.trans s.hb))
      (zero_lt_one.trans_le hk) (zero_lt_one.trans (s.hd.trans s.hb)) (full_geometry (s.hd.trans s.hb))
    measureCost (period s.b) (nearObservation o.green u s.b k) (nearObservation o.green v s.b k) =
      k * boundaryErrorSq s.b (pairData (near hm hu' H k s.b (compress R) p)
        (near hm hv' H k s.b (compress T) p)) := by
  exact boundaryE_integral (zero_lt_one.trans (s.hd.trans s.hb)) (zero_lt_one.trans_le hk)
    _ (boundaryE_point c hm hk hp hu hv hu' hv' hr ht)

theorem reverseE (c : ClassicalFacts H) (s : Survey)
    (hf : ForwardProblem S F) (hm : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (o : Observation) (k : ℝ), 1 ≤ k → pointSourcesE H s o S k →
      ∀ u ∈ S, ∀ v ∈ S, MaterialBound M u.n → MaterialBound M v.n →
      ContDiff ℝ 1 u.n → ContDiff ℝ 1 v.n →
      ∀ R T : WholeMap, cutResolvent R u.n k 7 7 → cutResolvent T v.n k 7 7 →
      mismatch F u v k^2 ≤ A * measureCost (period s.b)
        (nearObservation o.green u s.b k) (nearObservation o.green v s.b k) := by
  have hb₀ : 1 < s.b := s.hd.trans s.hb
  have hb := zero_lt_one.trans hb₀
  have hq := inv_lt_one_of_one_lt₀ hb₀
  have hz := full_geometry hb₀
  obtain ⟨A,hA,h⟩ := two_sided c.relations c.nicholson (by positivity) hq hb zero_lt_one
  refine ⟨A,hA,?_⟩
  intro o k hk hp u hu v hv hu' hv' h₁ h₂ R T hr ht
  have hk' := zero_lt_one.trans_le hk
  let p := source c.relations c.nicholson hq hk' hb hz
  have hP : ∀ β, ∀ᵐ x ∂unitDisk, p β x = pointKernel H k s.b β x :=
    source_value c.relations c.nicholson hq hk' hb hz
  let Q := pairData (volumeE (n:=u) hm hu' k R) (volumeE (n:=v) hm hv' k T)
  let G := pairData (far hm hu' k (compress R)) (far hm hv' k (compress T))
  let P := pairData (near hm hu' H k s.b (compress R) p) (near hm hv' H k s.b (compress T) p)
  have hQ := same_of_pair c.relations c.nicholson hq hk' hb hz Q G P (freeTrace H k s.b)
    (by
      intro i
      cases i
      · exact farE_measure (n:=u) hm hu' k R
      · exact farE_measure (n:=v) hm hv' k T)
    (by
      intro i β α
      cases i
      · exact nearE_measure (n:=u) hm hu' H k s.b R hP β α
      · exact nearE_measure (n:=v) hm hv' H k s.b T hP β α)
  have he := (h k hk (c.graf k s.b hk' hb) unitDisk hz _ G P hQ).1
  have hfar : mismatch F u v k ^ 2 = arcError G^2 :=
    mismatchE_sq (farE_ae c hf hu hm hu' h₁ hk' hr) (farE_ae c hf hv hm hv' h₂ hk' ht)
  rw [hfar]
  exact he.trans_eq (congrArg (A * ·) (boundaryE_eq c hm hk hp hu hv hu' hv' hr ht).symm)

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
