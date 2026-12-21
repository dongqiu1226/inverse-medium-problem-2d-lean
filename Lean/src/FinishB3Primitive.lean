import FinishB3Flux

/-! The moving upper limit in the transport integral is implemented by
an affine change of parameter on [0,1] followed by a bounded linear
functional. The estimate uses only one derivative of the forcing. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Paper.WKB
open Helmholtz.Simple.OpticalWKB
open Helmholtz.WFB2.Paths (integrate integrate_apply clamp clamp_mem)
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {c : ℝ} {a : ι → Node → ℝ}

def scaleTime : Node →ₗ[ℝ] C(I,Node) where
  toFun p := ⟨fun t => (p.1 * t,p.2),by fun_prop⟩
  map_add' p q := by
    apply ContinuousMap.ext
    intro t
    exact Prod.ext (add_mul _ _ _) rfl
  map_smul' z p := by
    apply ContinuousMap.ext
    intro t
    exact Prod.ext (mul_assoc _ _ _) rfl

def sampleTime : Node →L[ℝ] C(I,Node) :=
  scaleTime.mkContinuous 1 fun p => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖(p.1 * (t:ℝ),p.2)‖ ≤ ‖p‖
    rw [Prod.norm_def,Prod.norm_def p,norm_mul,Real.norm_of_nonneg t.property.1]
    exact max_le_max (mul_le_of_le_one_right (norm_nonneg _) t.property.2) le_rfl

def samplePath (r : ℝ) (p : Node) :=
  ContinuousMap.const (↥I) (r,(0:Helmholtz.P1S5Polar.Joint)) +
    sampleTime (p - (r,0))

theorem sample_value (r : ℝ) (p : Node) (t : I) :
    samplePath r p t = (r+(p.1-r)*t,p.2) := by
  change (r+(p.1-r)*t,0+(p.2-0)) = _
  rw [zero_add,sub_zero]

theorem sample_estimate (r : ℝ) :
    Every 1 (fun _ : ι => samplePath r) := by
  have h₁ : Every 1 (fun _ : ι => fun p : Node => p-(r,0)) :=
    fun R => (Jets.ball R le_rfl zero_le_one).sub isOpen_ball (Jets.constant _ (r,0))
  exact (Every.fixed _).add ((Every.linear sampleTime).comp h₁)

def integrateTime : C(I,ℝ) →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ (1:I)).comp integrate

def windowIntegral (r : ℝ) (f : Node → ℝ) (p : Node) :=
  ∫ t in r..p.1, f (t,p.2)

theorem change_time (r : ℝ) (f : C(Node,ℝ)) (p : Node) :
    windowIntegral r f p = (p.1-r) * integrateTime (f.comp (samplePath r p)) := by
  have he : integrateTime (f.comp (samplePath r p)) =
      ∫ t in (0:ℝ)..1, f (r+(p.1-r)*t,p.2) := by
    change (∫ t in (0:ℝ)..1, f (samplePath r p (clamp t))) = _
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [sample_value,clamp_mem ht]
  rw [windowIntegral,he]
  by_cases h : p.1-r = 0
  · rw [h,zero_mul,sub_eq_zero.mp h,intervalIntegral.integral_same]
  rw [intervalIntegral.integral_comp_mul_left (fun u => f (r+u,p.2)) h,
    intervalIntegral.integral_comp_add_left (fun x => f (x,p.2)) r,mul_zero,mul_one,add_zero,
    show r+(p.1-r) = p.1 by ring,smul_eq_mul,mul_inv_cancel_left₀ h]

theorem Every.window (h : Every 1 a) (r : ℝ) :
    Every 1 (fun i => windowIntegral r (a i)) := by
  let f : ι → C(Node,ℝ) := fun i => ⟨_,(h.contDiff i).continuous⟩
  have hh : Every 1 (fun i => ((f i).comp : C(I,Node) → C(I,ℝ))) :=
    fun R => Jets.paths (f:=f) (h R) le_rfl (fun i => h.contDiff i)
  have h₁ := (Every.linear integrateTime).comp (hh.comp (sample_estimate r))
  have h₂ : Every 1 (fun _ : ι => fun p : Node => p.1-r) :=
    fun R => (Jets.dilation R (ContinuousLinearMap.fst ℝ ℝ Helmholtz.P1S5Polar.Joint)
      le_rfl zero_le_one).sub isOpen_ball (Jets.constant _ r)
  intro R
  apply (h₂.mul h₁ R).congr
  exact fun i _ _ => Eventually.of_forall fun p => change_time r (f i) p

def principalNode (j : Node → ℝ) (p : Node) := factor * leadNode j p

def correctionNode (r : ℝ) (j : Node → ℝ) (p : Node) :=
  -factor * (leadNode j p * (seed r + windowIntegral r (flux j) p))

theorem Every.principal (h : Every 3 a) (hc : 0 < c) :
    Every 3 (fun i => principalNode (densityGuard hc (a i))) :=
  (Every.fixed factor).mul (h.guarded_lead hc)

theorem Every.correction (h : Every 3 a) (hc : 0 < c) (r : ℝ) :
    Every 1 (fun i => correctionNode r (densityGuard hc (a i))) :=
  (Every.fixed (-factor)).mul ((h.guarded_lead hc).down.down.mul
    ((Every.fixed (seed r)).add ((h.guarded_flux hc).window r)))

#print axioms Every.window
#print axioms Every.correction
end Helmholtz.Simple.Upper.Uniform
end
