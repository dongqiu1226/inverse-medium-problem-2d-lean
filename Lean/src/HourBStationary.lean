import HourBFinite
import HourBProbe
import GeStationaryPhysical
import P1S5RawControl
import WFB3NormBridge

/-! main.tex 1852–1914 and 2006–2012. The same physical distance, Jacobi
field and measured WKB kernel are used for all test positions. The finite
regularity of the medium does not require a smooth test here. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open MeasureTheory Filter Set Metric
open scoped Real ENNReal
set_option maxHeartbeats 1600000

def contrast (a b : Medium) := a.l2-b.l2
def weakError (a b : Medium) := negativeHalf (contrast a b)

theorem weak_nonneg (a b : Medium) : 0 ≤ weakError a b := Real.sqrt_nonneg _

theorem contrast_ae (a b : Medium) :
    ∀ᵐ x ∂(volume : Measure Plane), contrast a b x = a.n x - b.n x := by
  filter_upwards [a.l2_ae,b.l2_ae,Lp.coeFn_sub a.l2 b.l2] with x hx hy hz
  rw [contrast,hz,Pi.sub_apply,hx,hy]
  ring

theorem contrast_supported (a b : Medium) : Supported (contrast a b) := by
  filter_upwards [contrast_ae a b] with x hx
  intro hu
  rw [hx,a.exterior x hu,b.exterior x hu,sub_self]

theorem contrast_uniform (a b : Medium) :
    ∀ᵐ x ∂(volume : Measure Plane), |contrast a b x| ≤ uniformError a b := by
  have h := ae_le_lpNorm_exponent_top (Lp.memLp (a.linf-b.linf))
  rw [← toReal_eLpNorm (Lp.memLp (a.linf-b.linf)).aestronglyMeasurable,← Lp.norm_def] at h
  filter_upwards [contrast_ae a b,h,a.linf_ae,b.linf_ae,Lp.coeFn_sub a.linf b.linf]
    with x hx hy hz hw hv
  rw [hv,Pi.sub_apply,hz,hw,Real.norm_eq_abs,sub_sub_sub_cancel_right] at hy
  rw [hx]
  exact hy

/-- Fixed geometry. No frequency, pairwise data estimate or stability rate. -/
structure Survey where
  b : ℝ
  D : ℝ
  A : ℝ
  c : ℝ
  δ : ℝ
  hd : 1 < D
  hb : D < b
  hc : 0 < c
  hδ : 0 < δ
  j : Medium → Helmholtz.Interfaces.RayForms.Kernel
  correct : Medium → RealEdge
  cosine : Medium → RealEdge
  endpoint : Medium → Endpoints
  entry : Medium → Entry
  center : Medium → Center

def Survey.model (s : Survey) (n : Medium) :=
  physical s.b n (s.j n) (s.correct n) (s.cosine n) (s.endpoint n)

def Survey.signal (s : Survey) (a b : Medium) (k : ℝ) :=
  observed (s.model a) s.D (arclength s.b) k (contrast a b)

def Survey.response (s : Survey) (a b : Medium) (g : Scalar) :=
  ∫ x, normalApply (s.model a) (contrast a b) x * g x

theorem Survey.signal_nonneg (s : Survey) (a b : Medium) (k : ℝ) :
    0 ≤ s.signal a b k := observed_nonneg _ _ _ _ _

structure Survey.Valid (s : Survey) (S : Set Medium) : Prop where
  fresnel : FiniteMorse.RealArc.FresnelLimit
  rays : RayInput S s.b (actualFlow s.b) (actualExit s.b) (actualTransform s.b)
  geom : ∀ n ∈ S, Geometry (s.model n) s.D s.c
  jets : ∀ n ∈ S, (s.model n).Regular s.D s.A
  periodic : ∀ n ∈ S, PeriodicOptics (s.model n) s.D (arclength s.b)
  charts : ∀ T : ℝ, 0 < T → ∃ h : ChartSizes, ∀ n ∈ S,
    LocalCharts h (s.model n) (patch (arclength s.b) s.δ) s.D (arclength s.b) T
  null : ∀ n ∈ S, PullbackNull s.b (s.entry n)
  crossing : ∀ n ∈ S, Through n (actualExit s.b) (s.entry n) (s.center n)
  change : ∀ n ∈ S, Santalo n s.b (actualFlow s.b) (actualExit s.b) (s.entry n)
  incoming : ∀ n ∈ S, EntranceLaw n s.b (actualFlow s.b)
  polar : ∀ n ∈ S, PolarLaw n (actualFlow s.b) (actualExit s.b)
    (s.entry n) (s.center n) (s.j n)
  orientation : ∀ n ∈ S, Oriented (s.model n) n s.b (actualFlow s.b)
    (actualExit s.b) (s.entry n) (s.center n)

theorem Survey.stationary {s : Survey} {S : Set Medium} (h : s.Valid S) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ b : Medium, ∀ k : ℝ, 1 ≤ k →
      weakError a b ≤ C * (s.signal a b k + k⁻¹^((1:ℝ)/2)*energyError a b) ∧
      ∀ g : Scalar, Continuous g → HasCompactSupport g → tsupport g ⊆ ball (0:Plane) s.D →
        |s.response a b g| ≤ C*s.signal a b k*Real.sqrt (testRiesz g) +
          C*k⁻¹*uniformError a b*(∫ x, |g x|) := by
  obtain ⟨T,hT,ht⟩ := stationary_original (A:=s.A) s.hd s.hb s.hc s.hδ h.rays
  obtain ⟨z,hz⟩ := h.charts T hT
  obtain ⟨C,hC,hfinite⟩ := finite_from_charts s.hd h.fresnel z
  obtain ⟨V,hV,hv⟩ := ht C hC.le
  refine ⟨V,hV,?_⟩
  intro a ha b k hk
  have hw := h.periodic a ha
  have hg := h.geom a ha
  have hs := contrast_supported a b
  have hu := contrast_uniform a b
  obtain ⟨h₁,h₂⟩ := hv a ha (s.entry a) (s.center a) (h.null a ha) (h.crossing a ha)
    (h.change a ha) (h.incoming a ha) (s.model a) (h.jets a ha) hw hg (h.polar a ha)
    (h.orientation a ha) k hk (hfinite hw (hz a ha) k hk) (contrast a b) hs
  constructor
  · have hk₀ := zero_le_one.trans hk
    rw [Real.inv_rpow hk₀,← Real.rpow_neg hk₀]
    exact h₁
  intro g hc hd he
  have h₃ := h₂ (uniformError a b) (norm_nonneg _) hu g hc hd
  rw [test_pairing s.hd hg hs hu hc hd he,riesz_whole he] at h₃
  exact h₃

theorem Survey.probes {s : Survey} {S : Set Medium} (h : s.Valid S) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ b : Medium, ∀ k : ℝ, 1 ≤ k →
      weakError a b ≤ C * (s.signal a b k + k⁻¹^((1:ℝ)/2)*energyError a b) ∧
      ∀ p : MultiplierProbe s.D A, ∀ R : ℝ, 1 ≤ R → ∀ x : Plane,
        |s.response a b (p.test R x)| ≤ C *
          (R^((3:ℝ)/2)*s.signal a b k + R*k⁻¹*uniformError a b) := by
  obtain ⟨C,hC,hc⟩ := Survey.stationary h
  let M := massCost (A^2)
  let P := probeCost M
  let U := max C (max (C*P) (C*M))
  have hu : C ≤ U := le_max_left _ _
  have hp : C*P ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hm : C*M ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨U,hC.trans_le hu,?_⟩
  intro a ha b k hk
  obtain ⟨h₁,h₂⟩ := hc a ha b k hk
  have ho := s.signal_nonneg a b k
  have hx : 0 ≤ energyError a b := norm_nonneg _
  have hz : 0 ≤ uniformError a b := norm_nonneg _
  have hk₀ := zero_lt_one.trans_le hk
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hu (by positivity)),?_⟩
  intro p R hr x
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨hg,hs,hd,hi,hj⟩ := p.control hr x
  refine (h₂ _ hg hs hd).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ C*s.signal a b k))
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ C*k⁻¹*uniformError a b))).trans ?_
  calc
    _ = C*P*(R^((3:ℝ)/2)*s.signal a b k)+C*M*(R*k⁻¹*uniformError a b) := by
      unfold P M
      ring
    _ ≤ _ := by
      rw [mul_add U]
      exact add_le_add (mul_le_mul_of_nonneg_right hp (by positivity))
        (mul_le_mul_of_nonneg_right hm (by positivity))

#print axioms Survey.stationary
#print axioms Survey.probes
end Helmholtz.Simple.Upper
end
