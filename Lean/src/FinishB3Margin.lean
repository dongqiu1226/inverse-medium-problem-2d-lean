import FinishB3Ray

/-! The positive margin applies on the entire segment, including the
free initial cross section. It is chosen before the pole or the ray. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.WKB
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.OpticalWKB (angular radial)
open Incoming.Boundary Incoming.Boundary.Flow Defect.Cone
open Set Filter Metric
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {r R D c : ℝ}

def Margin (S : Set Medium) (r D c : ℝ) :=
  ∀ (i : S) (y : Plane) (p : Source i.val y r D),
    1 ≤ ‖y‖ → ‖y‖ < D → OrbitLaw i.val y p.X →
    ∀ u θ, (u,θ) ∈ p.region → ∀ t ∈ Icc r u, c < p.J t θ

theorem Geometry.margin (h : Geometry hs R) (hm : MetricJets S 5 0)
    (hr : 0 < r) (hD : 1 ≤ D) (hR : D < R) :
    ∃ c, 0 < c ∧ Margin S r D c := by
  obtain ⟨P,h₁,h₂⟩ := exists_between hR
  have hv := h.launch (n:=3) h₂ hm le_rfl zero_le_one
  obtain ⟨B,hB,hv'⟩ := hv.derivative.step.1
  obtain ⟨a,ha,_,hl⟩ := h.positive
  let K := (B+1)*(Real.sqrt a)⁻¹
  have hK : 0 < K := by unfold K; positivity
  refine ⟨r/(K+1),by positivity,?_⟩
  intro i y p hy hY ho u θ hu t ht
  have hsimp := (h.disk i).simple
  have hZ := (segment_inside ho (smaller hsimp hD hR.le) hy hY hu ht).trans_lt h₁
  have hP : (y,p.X t θ) ∈ ball (0:Joint) P :=
    mem_ball_zero_iff.mpr (by rw [Prod.norm_def]; exact max_lt (hY.trans h₁) hZ)
  have hT := ht.2.trans_lt (p.start _ hu).2
  have ht₀ := hr.trans_le ht.1
  have hs' := (p.launch.restrict hT.le θ).1
  have hτ : t ∈ Icc (0:ℝ) t := ⟨ht₀.le,le_rfl⟩
  have hz := hs'.2 t hτ
  have hJ : 0 < p.J t θ :=
    p.launch.positive i.val.exterior ⟨hr,ht.1⟩ hT
      (by linarith [p.inner]) (fun v hv => p.noFocus _ hu _ ⟨hv.1,hv.2.trans ht.2⟩)
  have hlow : t ≤ (B+1) * ‖angular p.X t θ‖ :=
    angular_lower ho hsimp (hY.trans hR) (hZ.trans h₂) ht₀ hz (hv.diff i hP)
      ((hv' i _ hP).trans (le_add_of_nonneg_right zero_le_one))
  have hhigh : ‖angular p.X t θ‖ ≤ p.J t θ * (Real.sqrt a)⁻¹ := by
    have hp : 0 < angularDensity i.val.n p.X t θ := hJ
    rw [hs'.transverse hτ,norm_smul,Real.norm_of_nonneg hp.le,quarter_norm]
    exact mul_le_mul_of_nonneg_left (radial_upper hz ha (hl i _)) hJ.le
  rw [div_lt_iff₀ (by positivity : 0 < K+1)]
  calc
    r ≤ t := ht.1
    _ ≤ (B+1)*‖angular p.X t θ‖ := hlow
    _ ≤ (B+1)*(p.J t θ*(Real.sqrt a)⁻¹) :=
      mul_le_mul_of_nonneg_left hhigh (by positivity)
    _ = p.J t θ*K := by unfold K; ring
    _ < p.J t θ*(K+1) := by rw [mul_add,mul_one]; linarith

#print axioms Geometry.margin
end Helmholtz.Simple.Upper.Uniform
end
