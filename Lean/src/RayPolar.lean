import RayLocalBound

/-!
Lemmas 5.5 and 5.7. From incoming rays to a real quadratic form.
The two orientations use the same positive Jacobi factor. Classification C.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Real

abbrev D := ball (0:Plane) 1
abbrev area := (volume : Measure Plane).restrict D
abbrev circle := (volume : Measure ℝ).restrict (Ioc 0 (2*π))

def source (v : Contrast) : Plane → ℝ := D.indicator (v : Plane → ℝ)

theorem source_ae {v : Contrast} (hv : Supported v) :
    source v =ᵐ[volume] (v : Plane → ℝ) := by
  filter_upwards [hv] with x hx
  by_cases h : x ∈ D
  · exact indicator_of_mem h _
  · have ho : 1 ≤ ‖x‖ := by simpa [D,mem_ball] using h
    exact (indicator_of_notMem h _).trans (hx ho).symm

theorem source_meas (v : Contrast) : Measurable (source v) :=
  (Lp.stronglyMeasurable v).measurable.indicator measurableSet_ball

def rayTrace (n : Medium) (u : Rays) (v : Contrast) (q : ℝ × ℝ) (t : ℝ) :=
  source v (u n q t).1 / n.n (u n q t).1

abbrev Entry := Plane → ℝ → ℝ × ℝ
abbrev Center := Plane → ℝ → ℝ

def alongTime (P : Center) (x : Plane) (θ : ℝ) (forward : Bool) (s : ℝ) :=
  if forward then P x θ + s else P x θ - s

def duration (n : Medium) (τ : ExitTimes) (Q : Entry) (P : Center)
    (x : Plane) (θ : ℝ) (forward : Bool) :=
  if forward then τ n (Q x θ) - P x θ else P x θ

def point (n : Medium) (u : Rays) (Q : Entry) (P : Center)
    (x : Plane) (θ : ℝ) (forward : Bool) (s : ℝ) : Plane :=
  (u n (Q x θ) (alongTime P x θ forward s)).1

def segment (n : Medium) (u : Rays) (τ : ExitTimes) (Q : Entry) (P : Center)
    (v : Contrast) (x : Plane) (forward : Bool) (θ : ℝ) :=
  ∫ s in Ioc 0 (duration n τ Q P x θ forward),
    rayTrace n u v (Q x θ) (alongTime P x θ forward s)

/-- Splitting a genuine time integral at the interior point.
The incoming representation is on Icc, whereas polar integrals use Ioc. -/
theorem split_interval (f : ℝ → ℝ) {m L : ℝ}
    (hm : 0 ≤ m) (hL : m ≤ L) (hi : IntegrableOn f (Icc 0 L)) :
    (∫ t in Icc 0 L, f t) =
      (∫ s in Ioc 0 (L-m), f (m+s)) + (∫ s in Ioc 0 m, f (m-s)) := by
  have hl := hm.trans hL
  have h₁ : IntervalIntegrable f volume 0 m :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hm).mpr
      (hi.mono_set fun _ h => ⟨h.1.le,h.2.trans hL⟩)
  have h₂ : IntervalIntegrable f volume m L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr
      (hi.mono_set fun _ h => ⟨hm.trans h.1.le,h.2⟩)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr hL),
    ← intervalIntegral.integral_of_le hm,intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left,add_zero,
    show m+(L-m) = L by ring,sub_self,sub_zero,add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals h₁ h₂).symm

/-- Joint change of variables transfers null sets from incoming data.
This does not require absolute continuity of an angular slice at a fixed x
with respect to a two-dimensional incoming measure. -/
def PullbackNull (b : ℝ) (Q : Entry) : Prop :=
  ∀ p : ℝ × ℝ → Prop, (∀ᵐ q ∂incomingMeasure b, p q) →
    ∀ᵐ x ∂area, ∀ᵐ θ ∂circle, p (Q x θ)

def Through (n : Medium) (τ : ExitTimes) (Q : Entry) (P : Center) : Prop :=
  ∀ᵐ x ∂area, ∀ᵐ θ ∂circle, 0 ≤ P x θ ∧ P x θ ≤ τ n (Q x θ)

theorem split_ray {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) {Q : Entry} {P : Center}
    (hq : PullbackNull b Q) (hp : Through n τ Q P)
    {v : Contrast} (hv : Supported v) :
    ∀ᵐ x ∂area, ∀ᵐ θ ∂circle, J n v (Q x θ) =
      segment n u τ Q P v x true θ + segment n u τ Q P v x false θ := by
  have he : ∀ᵐ q ∂incomingMeasure b, IntegrableOn (rayTrace n u v q) (Icc 0 (τ n q)) ∧
      J n v q = ∫ t in Icc 0 (τ n q), rayTrace n u v q t :=
    hrep n hn v hv _ (source_meas v) (source_ae hv)
  filter_upwards [hq _ he,hp] with x hx hp'
  filter_upwards [hx,hp'] with θ ht hm
  exact ht.2.trans (split_interval _ hm.1 hm.2 ht.1)

/-- Optical area change for arbitrary supported real g. The Jacobian j
is a function of the physical points. Neither J nor a quadratic estimate
appears in this hypothesis. Both orientations must satisfy the formula. -/
def PolarLaw (n : Medium) (u : Rays) (τ : ExitTimes) (Q : Entry) (P : Center)
    (j : Plane → Plane → ℝ) : Prop :=
  ∀ᵐ x ∂area, ∀ σ : Bool,
    (∀ᵐ θ ∂circle, ∀ᵐ t ∂(volume.restrict (Ioc 0 (duration n τ Q P x θ σ))),
      j x (point n u Q P x θ σ t) ≠ 0) ∧
    ∀ g : Plane → ℝ, Measurable g → (∀ y, 1 ≤ ‖y‖ → g y = 0) →
      Integrable (fun y => g y * n.n y) volume →
      let H := fun θ => ∫ t in Ioc 0 (duration n τ Q P x θ σ),
        g (point n u Q P x θ σ t) * j x (point n u Q P x θ σ t)
      Integrable H circle ∧ (∫ θ, H θ ∂circle) = ∫ y, g y * n.n y

def radialRow (j : Plane → Plane → ℝ) (v : Contrast) (x : Plane) :=
  ∫ y : Plane, source v y / j x y

/-- Conversion for each orientation, with n and j canceled separately.
The only singular row hypothesis concerns ordinary planar integration. -/
theorem polar_row {n : Medium} {u : Rays} {τ : ExitTimes} {Q : Entry} {P : Center}
    {j : Plane → Plane → ℝ} (hl : PolarLaw n u τ Q P j)
    (hm : ∀ᵐ x ∂area, Measurable (j x)) {v : Contrast}
    (hi : ∀ᵐ x ∂area, Integrable (fun y => source v y / j x y) volume) :
    ∀ᵐ x ∂area, ∀ σ : Bool, Integrable (segment n u τ Q P v x σ) circle ∧
      (∫ θ, segment n u τ Q P v x σ θ ∂circle) = radialRow j v x := by
  filter_upwards [hl,hm,hi] with x hx hmx hix
  intro σ
  let g := fun y => (source v y / j x y) / n.n y
  have hg : Measurable g := ((source_meas v).div hmx).div n.cont.measurable
  have hsup (y : Plane) (hy : 1 ≤ ‖y‖) : g y = 0 := by
    have hy' : y ∉ D := by simpa [D,mem_ball] using hy
    simp [g,source,hy']
  have hcancel : (fun y => g y * n.n y) = fun y => source v y / j x y := by
    funext y
    exact div_mul_cancel₀ _ (n.pos y).ne'
  have hgi : Integrable (fun y => g y * n.n y) volume := by rw [hcancel]; exact hix
  let H := fun θ => ∫ t in Ioc 0 (duration n τ Q P x θ σ),
      g (point n u Q P x θ σ t) * j x (point n u Q P x θ σ t)
  obtain ⟨hI,hV⟩ := (hx σ).2 g hg hsup hgi
  have hH : H =ᵐ[circle] segment n u τ Q P v x σ := by
    filter_upwards [(hx σ).1] with θ hθ
    apply integral_congr_ae
    filter_upwards [hθ] with t ht
    let y := point n u Q P x θ σ t
    have hj : j x y ≠ 0 := ht
    change (source v y / j x y / n.n y) * j x y = source v y / n.n y
    field_simp [hj,(n.pos y).ne']
  refine ⟨hI.congr hH,(integral_congr_ae hH.symm).trans ?_⟩
  exact hV.trans (by rw [hcancel] <;> rfl)

#print axioms source_ae
#print axioms source_meas
#print axioms split_interval
#print axioms split_ray
#print axioms polar_row
end Helmholtz.Interfaces.RayForms
end
