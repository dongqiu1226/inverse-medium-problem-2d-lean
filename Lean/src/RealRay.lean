import CloseRay
import WFB1OpticalArea

/- Lemma 5.5, equations normalray and rieszsplit.
   Uniform Jacobi correction from an actual compact set of curvature
   profiles. Bounded sets in the Banach space of profiles need not be
   compact. Compactness is used only after taking the continuous image. -/
noncomputable section
namespace Helmholtz.WFB1.Jacobi
open Helmholtz.Data Helmholtz.P1S5Polar Helmholtz.P1S5Symbol
open Helmholtz.Interfaces.RayForms Helmholtz.Interfaces.RayCompactness
open Set Metric MeasureTheory
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2000000

variable {A : Type*} [MetricSpace A]

def scaled (G : A → Coeffs) (K : A → Polar → Path) (q : A × Polar) : Path :=
  (q.2.2.1*q.2.2.1) • (((G q.1).D q.2 * (G q.1).D q.2) • K q.1 q.2)

/-- The distance and weight Taylor coefficients and curvature jets
    are inputs. Neither the Jacobi correction nor its jets occur here. -/
structure PolarData (s B : ℝ) (G : A → Coeffs) (K : A → Polar → Path)
    (Ω : Set (A × Polar)) : Prop where
  compact : IsCompact Ω
  cover : ∀ a : A, ∀ p : Joint, p.1 ≠ p.2 → ‖p.1‖ ≤ s → ‖p.2‖ ≤ s → (a,coords p) ∈ Ω
  speed : ContinuousOn (fun q : A × Polar => (G q.1).a q.2) Ω
  distance : ContinuousOn (fun q : A × Polar => (G q.1).D q.2) Ω
  curvature : ContinuousOn (fun q : A × Polar => K q.1 q.2) Ω
  pos : ∀ q ∈ Ω, 0 < (G q.1).a q.2 ∧ 0 < (G q.1).D q.2 ∧ 0 < solve (scaled G K q) 1
  jets : ∀ a : A, ∀ p : Polar, (a,p) ∈ Ω →
    Bounded B (G a).a p ∧ Bounded B (G a).l p ∧ Bounded B (G a).b₀ p ∧
    Bounded B (G a).b₂ p ∧ Bounded B (G a).D p ∧ Bounded B (K a) p

variable {s B : ℝ} {G : A → Coeffs} {K : A → Polar → Path} {Ω : Set (A × Polar)}

theorem scaled_cont (h : PolarData s B G K Ω) : ContinuousOn (scaled G K) Ω :=
  (continuous_snd.snd.fst.mul continuous_snd.snd.fst).continuousOn.smul
    ((h.distance.mul h.distance).smul h.curvature)

private theorem bounded_pair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : F →L[ℝ] F →L[ℝ] ℝ) (ht : ∀ X Y, ‖T X Y‖ ≤ ‖X‖ * ‖Y‖)
    {X Y : Polar → F} {a b : ℝ} {x : Polar} (hx : Bounded a X x) (hy : Bounded b Y x) :
    Bounded (4*a*b) (fun y ↦ T (X y) (Y y)) x := by
  apply bounded_bilinear T _ hx hy
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (ht z)

theorem correction_bound (h : PolarData s B G K Ω) :
    ∃ C : ℝ, ∀ a : A, ∀ p : Polar, (a,p) ∈ Ω → Bounded C (coeff (G a) (K a)).b₁ p := by
  obtain ⟨L,_,hl⟩ := compact_bound (h.compact.image_of_continuousOn (scaled_cont h))
    (f:=solve) (fun x _ => solve_regular (system_unit_all x))
  have hr : ContDiff ℝ 2 (fun p : Polar => p.2.1) := by fun_prop
  obtain ⟨R,_,hr'⟩ := compact_bound (h.compact.image (continuous_snd : Continuous
    (fun q : A × Polar => q.2))) (fun _ _ => hr.contDiffAt)
  let M := 4*(4*B*B)*B
  let N := 4*(4*R*R)*M
  refine ⟨4*M*(2*L*(N+1)^2),?_⟩
  intro a p hp
  obtain ⟨_,_,_,_,hd,hk⟩ := h.jets a p hp
  have hx : Bounded R (fun z : Polar => z.2.1) p :=
    hr' _ (mem_image_of_mem _ hp)
  let U := fun z : Polar => ((G a).D z * (G a).D z) • K a z
  let V := fun z : Polar => (z.2.1*z.2.1) • U z
  have hu : Bounded M U p := bounded_scale (hd.mul hd) hk
  have hv : Bounded N V p := bounded_scale (hx.mul hx) hu
  have hy : Bounded L solve (V p) := hl _ (mem_image_of_mem _ hp)
  exact bounded_pair (F:=Path) endpointForm endpointForm_norm hu (hy.comp hv)

theorem uniform_lower (h : PolarData s B G K Ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Ω, c ≤ (G q.1).a q.2 ∧ c ≤ (G q.1).D q.2 ∧
      c ≤ solve (scaled G K q) 1 := by
  let f := fun q : A × Polar => min ((G q.1).a q.2)
    (min ((G q.1).D q.2) (solve (scaled G K q) 1))
  have hs : Continuous solve := continuous_iff_continuousAt.mpr fun F =>
    (solve_regular (m:=2) (system_unit_all F)).continuousAt
  have hf : ContinuousOn f Ω := h.speed.inf (h.distance.inf
    (((ContinuousMap.evalCLM ℝ (1:I) : Path →L[ℝ] ℝ).continuous.comp hs).comp_continuousOn
      (scaled_cont h)))
  by_cases hn : Ω.Nonempty
  · obtain ⟨q,hq,hm⟩ := h.compact.exists_isMinOn hn hf
    obtain ⟨ha,hd,hj⟩ := h.pos q hq
    refine ⟨f q,lt_min ha (lt_min hd hj),?_⟩
    intro p hp
    exact ⟨(le_min_iff.mp (hm hp)).1,le_min_iff.mp (le_min_iff.mp (hm hp)).2⟩
  exact ⟨1,one_pos,fun p hp => (hn ⟨p,hp⟩).elim⟩

theorem uniform_coefficients (h : PolarData s B G K Ω) :
    ∃ c L : ℝ, 0 < c ∧ (∀ a, (coeff (G a) (K a)).OnDisk s c L) ∧
      VariableArea s (fun a => coeff (G a) (K a)) := by
  obtain ⟨C,hC⟩ := correction_bound h
  obtain ⟨c,hc,hmin⟩ := uniform_lower h
  refine ⟨c,max B C,hc,?_,variable_area G K ?_ ?_⟩
  · intro a p he hx hy
    have hp := h.cover a p he hx hy
    obtain ⟨ha,hl,h₀,h₂,_,_⟩ := h.jets a _ hp
    obtain ⟨h₁,hd,hj⟩ := hmin _ hp
    refine ⟨ha.mono (le_max_left _ _),hl.mono (le_max_left _ _),
      h₀.mono (le_max_left _ _),(hC a _ hp).mono (le_max_right _ _),
      h₂.mono (le_max_left _ _),h₁,hd,?_⟩
    change c ≤ 1 + (coords p).2.1 * (coords p).2.1 *
      correction (coords p).2.1 (((G a).D (coords p) * (G a).D (coords p)) • K a (coords p))
    rw [← endpoint_expansion (system_unit_all _)]
    exact hj
  · intro p he hx hy
    exact h.distance.comp_continuous (continuous_id.prodMk continuous_const)
      (fun a => h.cover a p he hx hy)
  · intro p he hx hy
    exact h.curvature.comp_continuous (continuous_id.prodMk continuous_const)
      (fun a => h.cover a p he hx hy)

/-- Before the normal kernel is identified, require only polar change of
    variables, the Jacobi IVP and reversibility of length and curvature. -/
def OpticalRows (n : Medium) (r b : ℝ) (g : Coeffs) (k : Polar → Path) : Prop :=
  ∃ (Q : Entry) (P : Center) (j : Helmholtz.Interfaces.RayForms.Kernel),
    FullLiouville n b (actualFlow b) (actualExit b) Q ∧
    Through n (actualExit b) Q P ∧
    InteriorPolar r n (actualFlow b) (actualExit b) Q P j ∧ Measurable (Function.uncurry j) ∧
    (∀ x ∈ ball (0:Plane) r, ∀ y ∈ D, x ≠ y →
      FieldAt (radius (x,y) * g.D (coords (x,y))) (k (coords (x,y))) (j y x)) ∧
    (∀ x ∈ ball (0:Plane) r, ∀ y ∈ D, x ≠ y →
      (fourth n x)⁻¹ * (fourth n y)⁻¹ = g.W (coords (x,y))) ∧
    (∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      radius (x,y) * g.D (coords (x,y)) = radius (y,x) * g.D (coords (y,x)) ∧
      ∀ t : I, k (coords (x,y)) (unitInterval.symm t) = k (coords (y,x)) t)

theorem raw_of_rows {n : Medium} {r b : ℝ} {g : Coeffs} {k : Polar → Path}
    (hr : 1 < r) (h : OpticalRows n r b g k) :
    RawChart n r b (actualFlow b) (actualExit b) (coeff g k) := by
  obtain ⟨Q,P,j,hL,hT,hP,hm,hf,hw,hrev⟩ := h
  refine ⟨Q,P,j,hL,hT,hP,hm,?_,optical_identity g k hf hw⟩
  intro x hx y hy hxy
  obtain ⟨hd,hk⟩ := hrev x hx y hy hxy
  have h₁ := hf y (ball_subset_ball hr.le hy) x hx hxy.symm
  have h₂ := hf x (ball_subset_ball hr.le hx) y hy hxy
  rw [hd] at h₂
  exact field_flip h₁ h₂ hk
end Helmholtz.WFB1.Jacobi

namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.P1S5Prior Helmholtz.Simple
open Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Polar (Polar Coeffs)
open Helmholtz.WFB1.Jacobi (PolarData OpticalRows uniform_coefficients raw_of_rows coeff)
open Set MeasureTheory
set_option maxHeartbeats 2000000

theorem uniform_ray_of_polar_data {S : Set Medium} (hs : SimpleFamily S) (hne : S.Nonempty)
    (charts : ∀ b : ℝ, 1 < b → (∀ a, SimpleDisc (media hs a) b) →
      ∃ r s B : ℝ, 1 < r ∧ r < b ∧ r < s ∧
      ∃ (G : Param S → Coeffs) (K : Param S → Polar → Helmholtz.WFB1.Jacobi.Path)
        (Ω : Set (Param S × Polar)),
      (@Helmholtz.WFB1.Jacobi.PolarData (Param S) (TopologicalSpace.metrizableSpaceMetric _) s B G K Ω) ∧
      (∀ a, OpticalRows (media hs a) r b (G a) (K a)) ∧
      ∃ (E : Param S → EndpointChange b) (X : Param S → Cylinder) (T : Param S → ℝ),
      (∀ a, CylinderChart (X a) (E a) (media hs a) (actualFlow b) (actualExit b) (T a)) ∧
      (∀ a, BoundaryLaunchFamily b (media hs a)) ∧
      (∀ a, ∃ γ p, BoundaryGeometry b (media hs a) γ p ∧
        AffineParameter (X a) (T a) (media hs a) γ)) :
    ∃ b C : ℝ, 1 < b ∧ 0 < C ∧ ∀ n ∈ S, ∀ v : Contrast, Supported v →
      ∀ f : Plane → ℝ, Measurable f → f =ᵐ[volume] (v : Plane → ℝ) →
      (∀ᵐ q ∂incomingMeasure b, IntegrableOn
        (fun t => f (actualFlow b n q t).1 / n.n (actualFlow b n q t).1) (Icc 0 (actualExit b n q))) ∧
      MemLp (rayIntegral n (actualFlow b) (actualExit b) f) 2 (incomingMeasure b) ∧
      negativeHalf v ≤ C * raySize b n f := by
  refine uniform_ray_from_charts hs hne ?_
  intro b hb hd
  obtain ⟨r,s,B,hr,hrb,hrs,G,K,Ω,hg,ho,hrest⟩ := charts b hb hd
  letI : MetricSpace (Param S) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨c,L,hc,hL,ha⟩ := uniform_coefficients hg
  exact ⟨r,s,c,L,hr,hrb,hrs,hc,fun a => coeff (G a) (K a),hL,ha,
    fun a => raw_of_rows hr (ho a),hrest⟩
end Helmholtz.Interfaces.RayForms
end
