import HourBCollar

/-! Single-normalized travel data suffice for all pairwise phase estimates.
Subtract the common Euclidean singularity before taking any derivatives. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data (Medium Plane)
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open MeasureTheory Set Metric
open scoped Real ContDiff
set_option maxHeartbeats 2100000

variable {s : Survey} {o : Observation} {a b : Medium}
    {p q : Phase} {M H β : ℝ} {ℓ : ℕ}

def chordTime (s : Survey) : Phase := fun x y ↦ dist (boundaryPoint s.b x) (boundaryPoint s.b y)
def regularTime (s : Survey) (n : Medium) := times s n - chordTime s

theorem relative (s : Survey) (a b : Medium) :
    timeGap s a b = regularTime s a - regularTime s b := by
  unfold regularTime timeGap
  abel

theorem doubled {E : Type*} [NormedAddCommGroup E] {x y z w : E} {v : ℝ}
    (h : ‖x-y‖ ≤ M*v) (k : ‖z-w‖ ≤ M*v) :
    ‖(x-z)-(y-w)‖ ≤ (2*M)*v := by
  rw [show (x-z)-(y-w) = (x-y)-(z-w) by abel]
  exact (norm_sub_le _ _).trans (by linarith)

theorem holder_sub (hp : HolderTop p ℓ β H) (hq : HolderTop q ℓ β H) :
    HolderTop (p-q) ℓ β (2*H) := by
  have he : Function.uncurry (p-q) = Function.uncurry p - Function.uncurry q := rfl
  rw [HolderTop,he]
  refine ⟨hp.1.sub hq.1,?_⟩
  intro x y
  rw [iteratedFDeriv_sub hp.1 hq.1,Pi.sub_apply,Pi.sub_apply]
  exact doubled (hp.2 x y) (hq.2 x y)

private theorem subtract_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Pair → E} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    fderiv ℝ (f-g) = fderiv ℝ f - fderiv ℝ g :=
  funext fun x ↦ fderiv_sub (hf x) (hg x)

section
set_option synthInstance.maxSize 4096
private abbrev Jet₁ := Pair →L[ℝ] ℝ
private abbrev Jet₂ := Pair →L[ℝ] Jet₁
private abbrev Jet₃ := Pair →L[ℝ] Jet₂
local instance : NormedAddCommGroup Jet₁ := inferInstance
local instance : NormedSpace ℝ Jet₁ := inferInstance
local instance : NormedAddCommGroup Jet₂ := inferInstance
local instance : NormedSpace ℝ Jet₂ := inferInstance
local instance : NormedAddCommGroup Jet₃ := inferInstance
local instance : NormedSpace ℝ Jet₃ := inferInstance

theorem regular_sub (hp : PhaseLift.Regular p M) (hq : PhaseLift.Regular q M) :
    PhaseLift.Regular (p-q) (2*M) := by
  obtain ⟨p₀,p₁,p₂,p₃,p₄⟩ := hp
  obtain ⟨q₀,q₁,q₂,q₃,q₄⟩ := hq
  have h₁ : D₁ (p-q) = D₁ p-D₁ q := subtract_deriv p₀ q₀
  have h₂ : D₂ (p-q) = D₂ p-D₂ q := by
    rw [D₂,h₁]
    exact subtract_deriv p₁ q₁
  have g₃ := subtract_deriv (f := D₂ p) (g := D₂ q) p₂ q₂
  have h₃ := (congrArg (fun f => fderiv ℝ f) h₂).trans g₃
  have g₄ := subtract_deriv (f := D₃ p) (g := D₃ q) p₃ q₃
  have h₄ := (congrArg (fun f => fderiv ℝ f) h₃).trans g₄
  unfold PhaseLift.Regular
  simp only [PhaseLift.D₄,PhaseLift.D₃]
  rw [h₄,h₃,h₁,h₂]
  exact ⟨p₀.sub q₀,p₁.sub q₁,p₂.sub q₂,p₃.sub q₃,fun x y ↦ doubled (p₄ x y) (q₄ x y)⟩

end

def enlarged (s : Survey) (o : Observation) (B : ℝ) : Observation :=
  {o with
    H := 2*o.H
    M := 2*o.M
    W := Real.sqrt (B+1)*(2*s.b)
    hH := mul_nonneg (by norm_num) o.hH
    hM := mul_nonneg (by norm_num) o.hM
    hW := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num)
      (zero_le_one.trans (s.hd.trans s.hb).le))}

structure SingleTime (s : Survey) (o : Observation) (n : Medium) : Prop where
  regular : PhaseLift.Regular (regularTime s n) o.M
  top : HolderTop (regularTime s n) (o.degree+1) o.β o.H
  exit : ∃ U, ExitChart s.b n U

theorem SingleTime.of_calibration (hn : Helmholtz.Interfaces.SimpleDisc a s.b)
    (hr : PhaseLift.Regular (regularTime s a) o.M)
    (ht : HolderTop (regularTime s a) (o.degree+1) o.β o.H)
    {U : Rigidity.Traces} (hu : CalibratedExit s.b a U) : SingleTime s o a :=
  ⟨hr,ht,U,hu.chart (s.hd.trans s.hb) hn⟩

theorem SingleTime.bounds (ha : SingleTime s o a) (hb : SingleTime s o b) {B : ℝ}
    (ha' : ∀ x, |a.n x-1| ≤ B) (hb' : ∀ x, |b.n x-1| ≤ B) :
    PhaseLift.Regular (timeGap s a b) (enlarged s o B).M ∧
    HolderTop (timeGap s a b) (o.degree+1) o.β (enlarged s o B).H ∧
    ∀ x y, |timeGap s a b x y| ≤ (enlarged s o B).W := by
  refine ⟨?_,?_,?_⟩
  · rw [relative]
    exact regular_sub ha.regular hb.regular
  · rw [relative]
    exact holder_sub ha.top hb.top
  have ceiling (n : Medium) (hn : ∀ x, |n.n x-1| ≤ B) :
      Rigidity.ceilingAt s.b (B+1) n.n := by
    intro x _
    linarith [(le_abs_self _).trans (hn x)]
  exact Rigidity.gap_bound (s.hd.trans s.hb) (collar a s.b) (collar b s.b)
    (ceiling a ha') (ceiling b hb')

#print axioms SingleTime.of_calibration
#print axioms SingleTime.bounds
end Helmholtz.Simple.Upper.Incoming
end
