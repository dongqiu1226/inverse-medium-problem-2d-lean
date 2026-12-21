import HourBShift

/-! The separated outer source is propagated by the free resolvent
first. Apply three and two integrations by parts to the two pieces,
then take a cutoff in the receiver variable. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Plane)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.SmoothRows Helmholtz.Paper.WKB
open Helmholtz.Direct.Cut (Space)
open MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff
set_option maxHeartbeats 1600000

variable {k L A B : ℝ} {U : Wave}

def radiusMass (L : ℝ) := Real.sqrt (volume.real (closedBall (0:Plane) L))

theorem radiusMass_nn (L : ℝ) : 0 ≤ radiusMass L := Real.sqrt_nonneg _

theorem disk_vector (hA : 0 ≤ A) (hu : Measurable U)
    (hb : ∀ x, ‖x‖ ≤ L → ‖U x‖ ≤ A) :
    ∃ g : Space, (∀ᵐ x : Plane, g x = (closedBall (0:Plane) L).indicator U x) ∧
      ‖g‖ ≤ radiusMass L*A := by
  let Q := closedBall (0:Plane) L
  let f := Q.indicator U
  let g := Q.indicator (fun _ ↦ A^2)
  have hm : MeasurableSet Q := measurableSet_closedBall
  have hi : Integrable g volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const
      (isCompact_closedBall (0:Plane) L).measure_lt_top.ne)
  have he (x : Plane) : ‖f x‖^2 ≤ g x := by
    by_cases hx : x ∈ Q
    · simp only [f,g,indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb x (by simpa [Q,mem_closedBall] using hx)) _
    simp [f,g,hx]
  have hf : Measurable f := hu.indicator hm
  have hj : Integrable (fun x ↦ ‖f x‖^2) volume :=
    hi.mono_nonneg (hf.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (fun _ ↦ sq_nonneg _)) (Eventually.of_forall he)
  have hmem := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hj
  refine ⟨hmem.toLp f,hmem.coeFn_toLp,?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (radiusMass_nn _) hA)
  rw [Columns.energy_repr hmem]
  refine (integral_mono hj hi he).trans_eq ?_
  rw [show g = Q.indicator (fun _ ↦ A^2) from rfl,integral_indicator hm,
    setIntegral_const,smul_eq_mul,mul_pow,radiusMass,Real.sq_sqrt measureReal_nonneg]

theorem core_vector (hk : 0 < k) (hB : 0 ≤ B) (hu : Measurable U)
    (hb : ∀ x, ‖U x‖ ≤ B/Real.sqrt k) (hf : ∀ x, 7 < ‖x‖ → U x = 0) :
    ∃ f : Space, (∀ᵐ x : Plane, f x = U x) ∧ ‖f‖ ≤ radiusMass 7*B/Real.sqrt k := by
  obtain ⟨f,he,hg⟩ := disk_vector (L:=7)
    (div_nonneg hB (Real.sqrt_nonneg k)) hu (fun x _ ↦ hb x)
  refine ⟨f,?_,by rw [mul_div_assoc]; exact hg⟩
  filter_upwards [he] with x hx
  rw [hx]
  by_cases h : x ∈ closedBall (0:Plane) 7
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,hf x (by simpa [mem_closedBall] using h)]

structure Outer where
  region : Set Plane
  ho : IsOpen region
  hf : volume region ≠ ⊤
  A : ℝ
  B : ℝ
  D : ℝ
  ha : 0 ≤ A
  hb : 0 ≤ B
  hd : 0 ≤ D

def Outer.price (d : Outer) := tailCost d.region d.A d.B d.D

theorem Outer.nonneg (d : Outer) : 0 ≤ d.price := by
  have h₁ := parts_nonneg 3 d.ha
  have h₂ := parts_nonneg 2 d.ha
  have h₃ := d.hb
  have h₄ := d.hd
  unfold price tailCost
  positivity

def Outer.phase (d : Outer) (k : ℝ) (y : ℂ) : Prop :=
  ∃ (Y : Velocity) (r ψ : ScalarField) (a c p q : Amplitude),
    ContDiffOn ℝ 1 (normalizedField Y r) d.region ∧
    ContDiffOn ℝ 1 ψ d.region ∧
    (∀ z ∈ d.region, r z * transport Y ψ z = 1) ∧
    jetBound Y d.region 2 d.A (asComplex r) ∧
    jetBound Y d.region 2 d.A (drift Y r) ∧
    jetBound Y d.region 3 d.B a ∧ jetBound Y d.region 2 d.B c ∧
    jetBound Y d.region 3 d.D p ∧ jetBound Y d.region 2 d.D q ∧
    HasCompactSupport p ∧ HasCompactSupport q ∧
    tsupport p ⊆ d.region ∧ tsupport q ⊆ d.region ∧
    y = outerIntegral d.region k ψ a c p q

theorem Outer.estimate {d : Outer} {y : ℂ} (hk : 0 < k) (h : DivergenceRule)
    (hy : d.phase k y) : ‖y‖ ≤ d.price/(k^2*Real.sqrt k) := by
  obtain ⟨Y,r,ψ,a,c,p,q,hY,hψ,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hp,hq,he⟩ := hy
  rw [he]
  exact outer_five_halves h d.ho d.hf hY hψ h₁ d.ha d.hb d.hd h₂ h₃ h₄ h₅ h₆ h₇
    h₈ h₉ hp hq hk

theorem Outer.vector {d : Outer} (hk : 0 < k) (h : DivergenceRule) (hu : Continuous U)
    (ht : ∀ x, ‖x‖ ≤ L → d.phase k (U x)) :
    ∃ g : Space, agreesOn U g L ∧ ‖g‖ ≤ radiusMass L*d.price/(k^2*Real.sqrt k) := by
  obtain ⟨g,hg,hb⟩ := disk_vector (L:=L)
    (div_nonneg d.nonneg (by positivity : 0 ≤ k^2*Real.sqrt k))
    hu.measurable (fun x hx ↦ estimate hk h (ht x hx))
  refine ⟨g,?_,by rw [mul_div_assoc]; exact hb⟩
  filter_upwards [hg] with x hx hy
  rw [hx,indicator_of_mem (show x ∈ closedBall (0:Plane) L by simpa [mem_closedBall] using hy)]

#print axioms core_vector
#print axioms Outer.vector
end Helmholtz.Simple.Upper.Defect
end
