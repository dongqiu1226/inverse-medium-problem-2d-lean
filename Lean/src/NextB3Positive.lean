import NextB3Heading

/-! Finite-order estimates for positive arclength fields. Inverse
derivatives are obtained by a recursion with the same lower bound at
every point, irrespective of the number of arclength laps. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Paper.Stationary.Critical Helmholtz.Paper.WKB
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Topology Real ContDiff
set_option maxHeartbeats 1500000

variable {f g : ℝ → ℝ} {a A B R b : ℝ} {n : ℕ}

def inverseCap (a A : ℝ) : ℕ → ℝ
  | 0 => a⁻¹
  | j+1 =>
    let L := inverseCap a A j
    max L (2^j * (2^j*A*L)*L)

theorem inverse_ctrl (ha : 0 < a) (hf : Controlled n A f) (hl : ∀ x, a ≤ f x) :
    Controlled n (inverseCap a A n) (fun x => (f x)⁻¹) := by
  have hp (x : ℝ) := ha.trans_le (hl x)
  induction n with
  | zero =>
    rw [Controlled,inverseCap]
    refine ⟨hf.cont.inv₀ (fun x => (hp x).ne'),?_⟩
    intro x
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp x))]
    simpa only [one_div] using one_div_le_one_div_of_le ha (hl x)
  | succ n ih =>
    have hv := ih hf.down
    have hd (x : ℝ) : HasDerivAt (fun z => (f z)⁻¹)
        (-(deriv f x * (f x)⁻¹ * (f x)⁻¹)) x := by
      simp_rw [← one_div]
      convert ((hasDerivAt_const x (1:ℝ)).div (ctrl_diff hf x).hasDerivAt (hp x).ne') using 1 <;> try rfl
      field_simp [(hp x).ne']
      <;> ring
    rw [Controlled,inverseCap]
    refine ⟨fun x => (hd x).differentiableAt,hv.mono (le_max_left _ _),?_⟩
    rw [show deriv (fun x => (f x)⁻¹) = fun x => -(deriv f x*(f x)⁻¹*(f x)⁻¹)
      from funext fun x => (hd x).deriv]
    exact (((ctrl_next hf).multiply hv).multiply hv).negate.mono (le_max_right _ _)

def rootCap (a A : ℝ) : ℕ → ℝ
  | 0 => Real.sqrt A
  | j+1 =>
    let L := rootCap a A j
    max L (2^j*A*inverseCap (2*Real.sqrt a) (|2| * L) j)

theorem root_ctrl (ha : 0 < a) (hf : Controlled n A f) (hl : ∀ x, a ≤ f x) :
    Controlled n (rootCap a A n) (fun x => Real.sqrt (f x)) := by
  induction n with
  | zero =>
    rw [Controlled,rootCap]
    refine ⟨hf.cont.sqrt,?_⟩
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hf.value x))
  | succ n ih =>
    have hv := ih hf.down
    have hd (x : ℝ) := (ctrl_diff hf x).hasDerivAt.sqrt (ha.trans_le (hl x)).ne'
    have hw := inverse_ctrl (show 0 < 2*Real.sqrt a by positivity) (ctrl_scale 2 hv)
      (fun t => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hl t)) zero_le_two)
    rw [Controlled,rootCap]
    refine ⟨fun x => (hd x).differentiableAt,hv.mono (le_max_left _ _),?_⟩
    rw [show deriv (fun t => Real.sqrt (f t)) =
        fun t => deriv f t * (2*Real.sqrt (f t))⁻¹ from
      funext fun x => by rw [← div_eq_mul_inv]; exact (hd x).deriv]
    exact ((ctrl_next hf).multiply hw).mono (le_max_right _ _)

def baseCap (a A : ℝ) :=
  inverseCap (Real.sqrt (8*π*a)) (rootCap (8*π*a) (|8*π| * A) 3) 3
def cosCap (a A : ℝ) := rootCap (a^2) (1+2^3*A*A) 3

variable {F : Optics} {V : Directions} {x : Plane} {N : Plane → ℝ}

theorem base_ctrl (ha : 0 < a) (hf : Controlled 3 A (F.fromBoundary x))
    (hl : ∀ t, a ≤ F.fromBoundary x t) : Controlled 3 (baseCap a A) (F.base x) := by
  have h : ∀ t, 8*π*a ≤ 8*π*F.fromBoundary x t :=
    fun t => mul_le_mul_of_nonneg_left (hl t) (by positivity)
  have hh := root_ctrl (by positivity : 0 < 8*π*a) (ctrl_scale (8*π) hf) h
  exact inverse_ctrl (show 0 < Real.sqrt (8*π*a) by positivity) hh
    (fun t => Real.sqrt_le_sqrt (h t))

theorem cos_sq (h : Heading F b R N V) (hr : 1 < R) (hb : R < b)
    (hx : x ∈ ball (0:Plane) R) (t : ℝ) :
    F.cosine x t ^ 2 = 1 - deriv (F.travel x) t ^ 2 := by
  have hw := frame_squares (V x t) (Helmholtz.Simple.Rigidity.arcTangent b t)
  rw [tangent_unit,((h.2 x hx).2.2.2 t).1.1] at hw
  rw [(h.cosine hr hb hx t).1,normalPart,inward,(h.time hr hb hx t).deriv]
  nlinarith

theorem cos_ctrl (h : Heading F b R N V) (hr : 1 < R) (hb : R < b)
    (hx : x ∈ ball (0:Plane) R) (ha : 0 < a) (hl : a ≤ angleFloor b R)
    (hf : Controlled 4 A (F.travel x)) : Controlled 3 (cosCap a A) (F.cosine x) := by
  let f := fun t => 1 + -(deriv (F.travel x) t * deriv (F.travel x) t)
  have he (t : ℝ) : f t = F.cosine x t ^ 2 := by
    rw [cos_sq h hr hb hx]
    unfold f
    ring
  have h₀ (t : ℝ) := hl.trans (h.cosine hr hb hx t).2.1
  have hv : Controlled 3 (1+2^3*A*A) f :=
    (controlled_const 3 (1:ℝ) (A:=1) (by simp)).sum
      (((ctrl_next hf).multiply (ctrl_next hf)).negate)
  have hc := root_ctrl (sq_pos_of_pos ha) hv (fun t =>
    (pow_le_pow_left₀ ha.le (h₀ t) 2).trans_eq (he t).symm)
  rw [show (fun t => Real.sqrt (f t)) = F.cosine x from funext fun t => by
    rw [he,Real.sqrt_sq (ha.le.trans (h₀ t))]] at hc
  exact hc

#print axioms inverse_ctrl
#print axioms root_ctrl
#print axioms cos_ctrl
end Helmholtz.Simple.Upper.Adaptive
end
