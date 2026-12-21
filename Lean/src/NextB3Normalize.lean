import NextB3Phase

/-! Uniform pinching on a common Morse window. A linear term in the
comparison phase fixes its stationary point at the origin. This leaves
its Hessian unchanged, and the reference integral is auxiliary. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1000000

structure Stage (L : ℝ) extends Scale L where
  shrink : β * R ≤ α

variable {L c m W H B t ρ : ℝ} {f g : ℝ → ℝ} {U : ArcParam} {s : Stage L}

theorem stage_exists (hL : 0 < L) (hc : 0 < c) (hm : 0 < m) (hm' : m ≤ 1)
    (hw : 1 ≤ W) (H : ℝ) :
    ∃ s : Stage L, s.m = m ∧ s.W = W ∧ H ≤ s.β ∧ 3*s.α ≤ c*m^2 := by
  let α := c*m^2/3
  let β := max α H
  let R := min (α/β) (L/2/W)
  let u := R*Real.sqrt α/2
  have hW := zero_lt_one.trans_le hw
  have ha : 0 < α := by unfold α; positivity
  have hb := ha.trans_le (le_max_left α H)
  have hb' : 0 < β := hb
  have hr : 0 < R := by unfold R; positivity
  have hu : 0 < R*Real.sqrt α := by positivity
  have h₁ : W*R ≤ L/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hW).mp (min_le_right _ _)
  have h₂ : β*R ≤ α := by
    rw [mul_comm]
    exact (le_div_iff₀ hb').mp (min_le_left _ _)
  let p : Scale L := ⟨R,α,β,u,m,W,hr,ha,le_max_left _ _,half_pos hu,half_lt_self hu,
    hm,hm',hw,h₁⟩
  exact ⟨⟨p,h₂⟩,rfl,rfl,le_max_right _ _,by change 3*α ≤ _; unfold α; linarith⟩

def signAt (f : ℝ → ℝ) (t : ℝ) := if d2 f t < 0 then (-1:ℝ) else 1
theorem sign_norm (f : ℝ → ℝ) (t : ℝ) : |signAt f t| = 1 := by
  unfold signAt
  split <;> simp

theorem signed (f : ℝ → ℝ) (t : ℝ) : signAt f t * d2 f t = |d2 f t| := by
  unfold signAt
  split
  · rename_i h; rw [abs_of_neg h]; ring
  rename_i h
  rw [abs_of_nonneg (le_of_not_gt h),one_mul]

def orient (U : ArcParam) (f : ℝ → ℝ) (t : ℝ) :=
  scaleBy (signAt f t) (pullback U f t)

theorem orient_zero (hf : Controlled 4 H f) (hw : Controlled 3 W U.w)
    (ht : deriv f t = 0) :
    deriv (orient U f t) 0 = 0 ∧ d2 (orient U f t) 0 = |d2 f t| * U.w 0 ^ 2 := by
  have hh := ctrl_pull hf hw t
  obtain ⟨hv,hv'⟩ := critical_pull hf.down.down hw.down.down ht
  constructor
  · rw [orient,scale_d _ (ctrl_diff hh),scaleBy,hv,mul_zero]
  rw [orient,scale_d2 _ hh.down.down,scaleBy,hv',← mul_assoc,signed]

theorem reverse_orient (U : ArcParam) (f : ℝ → ℝ) (t x : ℝ) :
    pullback U f t x = pullback U f t 0 +
      signAt f t*(orient U f t x - orient U f t 0) := by
  unfold orient scaleBy signAt
  split <;> ring

def Elevated (s : Stage L) (f : ℝ → ℝ) : Prop :=
  Controlled 4 s.β f ∧ deriv f 0 = 0 ∧ 3*s.α ≤ d2 f 0

theorem elevate (hf : Controlled 4 H f) (hU : s.toScale.Speed U)
    (hc : 0 < c) (ht : deriv f t = 0) (h₁ : c ≤ |d2 f t|)
    (h₂ : 3*s.α ≤ c*s.m^2) (h₃ : composeCost H s.W 4 ≤ s.β) :
    Elevated s (orient U f t) := by
  obtain ⟨h,h'⟩ := orient_zero hf hU.1 ht
  refine ⟨(ctrl_sign (sign_norm f t) (ctrl_pull hf hU.1 t)).mono h₃,h,?_⟩
  rw [h']
  have hz := hU.2 0 ⟨neg_lt_zero.mpr s.pos,s.pos⟩
  exact h₂.trans (mul_le_mul h₁ (pow_le_pow_left₀ s.slow.le hz 2) (sq_nonneg _)
    (abs_nonneg _))

theorem pinching (hf : Controlled 4 s.β f) (h : 2*s.α ≤ d2 f 0) :
    ∀ x ∈ zone s.R, s.α ≤ d2 f x ∧ d2 f x ≤ s.β := by
  intro x hx
  have hp := ctrl_d2 hf
  have h₀ : (0:ℝ) ∈ zone s.R := ⟨neg_lt_zero.mpr s.pos,s.pos⟩
  have hv := uniform_slope (f:=d2 f) (M:=s.β) hx h₀
    (fun y _ => ⟨_,(ctrl_diff hp y).hasDerivAt,(ctrl_next hp).value y⟩)
  rw [sub_zero] at hv
  have hr := hv.trans ((mul_le_mul_of_nonneg_left (abs_lt.mpr hx).le s.toScale.beta.le).trans
    s.shrink)
  exact ⟨by linarith [(abs_le.mp hr).1],(le_abs_self _).trans (hp.value _)⟩

def Elevated.morse (hf : Elevated s f) : Morse s.R s.α s.β where
  φ := f
  v := deriv f
  h := d2 f
  critical := hf.2.1
  dφ := fun x _ => (ctrl_diff hf.1 x).hasDerivAt
  dv := fun x _ => (ctrl_diff (ctrl_next hf.1) x).hasDerivAt
  continuous := (ctrl_d2 hf.1).cont.continuousOn
  pinched := pinching hf.1 (by linarith [s.lower,hf.2.2])

/-- The auxiliary phase need not be compared in value. Its Morse
change of variable depends only on the second derivative. -/
def tangentFree (s : Stage L) (hg : Controlled 4 s.β g)
    (h : 2*s.α ≤ d2 g 0) : Morse s.R s.α s.β where
  φ := fun x => g x - deriv g 0 * x
  v := fun x => deriv g x - deriv g 0
  h := d2 g
  critical := sub_self _
  dφ := fun x _ => by
    simpa only [Pi.sub_def,mul_one] using! (ctrl_diff hg x).hasDerivAt.sub
      ((hasDerivAt_id' x).const_mul (deriv g 0))
  dv := fun x _ => (ctrl_diff (ctrl_next hg) x).hasDerivAt.sub_const (deriv g 0)
  continuous := (ctrl_d2 hg).cont.continuousOn
  pinched := pinching hg h

theorem compare_zero (hf : Elevated s f) (hg : Controlled 4 s.β g)
    (hh : Controlled 3 (s.β*ρ) (fun x => f x-g x))
    (hρ : s.β*ρ ≤ s.α) : 2*s.α ≤ d2 g 0 := by
  have h := ctrl_d2 hh
  rw [minus_d2 hf.1.down.down hg.down.down] at h
  have h' : |d2 f 0 - d2 g 0| ≤ s.α := (h.value 0).trans hρ
  linarith [(abs_le.mp h').2,hf.2.2]

#print axioms stage_exists
#print axioms elevate
#print axioms Elevated.morse
#print axioms tangentFree
#print axioms compare_zero
end Helmholtz.Simple.Upper.Adaptive
end
