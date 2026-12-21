import NextB3Mixed

/-! The first spatial variation in a ray angle is a shifted cosine.
Unlike arclength, this coordinate gives a smooth comparison phase
without differentiating the direction map five times. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1400000

variable {f : ℝ → ℝ} {a b m W H J D ρ : ℝ} {F : Optics} {q : PairX} {U : ArcParam}

def cosine (a b x : ℝ) := a*Real.cos (x+b)
def sine (a b x : ℝ) := a*Real.sin (x+b)

theorem cosine_diff (a b x : ℝ) : HasDerivAt (cosine a b) (-sine a b x) x := by
  simpa only [cosine,sine,mul_one,mul_neg] using!
    (((hasDerivAt_id' x).add_const b).cos.const_mul a)

theorem sine_diff (a b x : ℝ) : HasDerivAt (sine a b) (cosine a b x) x := by
  simpa only [cosine,sine,mul_one] using!
    (((hasDerivAt_id' x).add_const b).sin.const_mul a)

theorem trig_ctrl (n : ℕ) (a b : ℝ) :
    Controlled n |a| (cosine a b) ∧ Controlled n |a| (sine a b) := by
  induction n with
  | zero =>
    simp only [Controlled]
    refine ⟨⟨by unfold cosine; fun_prop,?_⟩,⟨by unfold sine; fun_prop,?_⟩⟩
    · intro x
      rw [cosine,Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    intro x
    rw [sine,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  | succ n ih =>
    have he : deriv (cosine a b) = fun x => -sine a b x :=
      funext fun x => (cosine_diff a b x).deriv
    have he' : deriv (sine a b) = cosine a b :=
      funext fun x => (sine_diff a b x).deriv
    constructor
    · rw [Controlled,he]
      exact ⟨fun x => (cosine_diff a b x).differentiableAt,ih.1,ih.2.negate⟩
    rw [Controlled,he']
    exact ⟨fun x => (sine_diff a b x).differentiableAt,ih.2,ih.1⟩

theorem trig_nonflat (a b : ℝ) :
    |a| ≤ |deriv (cosine a b) 0| + |d2 (cosine a b) 0| := by
  have he : deriv (cosine a b) = fun x => -sine a b x :=
    funext fun x => (cosine_diff a b x).deriv
  rw [d2,he]
  change |a| ≤ |-sine a b 0| + |deriv (-sine a b) 0|
  rw [(sine_diff a b 0).neg.deriv,abs_neg,abs_neg,sine,cosine,zero_add,
    abs_mul,abs_mul,← mul_add]
  have hs : 1 ≤ |Real.sin b| + |Real.cos b| := by
    nlinarith [Real.sin_sq_add_cos_sq b,sq_abs (Real.sin b),sq_abs (Real.cos b),
      abs_nonneg (Real.sin b),abs_nonneg (Real.cos b),
      mul_nonneg (abs_nonneg (Real.sin b)) (abs_nonneg (Real.cos b))]
  exact le_mul_of_one_le_right (abs_nonneg _) hs

theorem compose_hom (hρ : 0 ≤ ρ) (H W : ℝ) (n : ℕ) :
    composeCost (H*ρ) W n = composeCost H W n * ρ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [composeCost,ih,← mul_assoc]
    rcases le_total (composeCost H W n) ((2:ℝ)^n * W * composeCost H W n) with h|h
    · rw [max_eq_right (mul_le_mul_of_nonneg_right h hρ),max_eq_right h]
    rw [max_eq_left (mul_le_mul_of_nonneg_right h hρ),max_eq_left h]

/-- Centering the lifted angle at an arbitrary point avoids a seam
and allows the same choice of angle chart in the nondegeneracy test. -/
def AngleLaw (F : Optics) (q : PairX) (m W H : ℝ) :=
  ∀ t, ∃ (U : ArcParam) (a b : ℝ), Controlled 3 W U.w ∧ (∀ x, m ≤ U.w x) ∧
    m ≤ |a| ∧ |a| ≤ H ∧ pullback U (firstModel F q) t = cosine a b

theorem angle_jet (h : AngleLaw F q m W H) (hm : Mixed F D H) (hq : Distinct D q)
    (hJ : H ≤ J) (hK : composeCost H W 3 ≤ J) (e : Bool) :
    Angular F q e m W J := by
  obtain ⟨U,a,b,hw,hu,_,ha,he⟩ := h (F.endpoint q e)
  refine ⟨U,cosine a b,hw,hu,(trig_ctrl 5 a b).1.mono (ha.trans hJ),?_⟩
  rw [← he]
  have hh := ctrl_compose (U:=U) (hm.taylor hq) hw (F.endpoint q e)
  rw [compose_hom hq.gap.le] at hh
  exact hh.mono (mul_le_mul_of_nonneg_right hK hq.gap.le)

def pairSize (f : ℝ → ℝ) (x : ℝ) := |deriv f x| + |d2 f x|

theorem pair_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ pairSize f x :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem pair_pull (hf : Controlled 2 H f) (hw : Controlled 1 W U.w) (t : ℝ) :
    pairSize (pullback U f t) 0 ≤ (2*W+W^2)*pairSize f t := by
  have hd := (ctrl_diff hw 0).hasDerivAt.mul
    (ctrl_diff (ctrl_pull (ctrl_next hf) hw.down t) 0).hasDerivAt
  unfold pairSize
  rw [d2,pull_d U t (ctrl_diff hf)]
  change |U.w 0 * pullback U (deriv f) t 0| + |deriv (U.w * pullback U (deriv f) t) 0| ≤ _
  rw [hd.deriv,pull_d U t (ctrl_diff (ctrl_next hf))]
  simp only [pullback,U.centered,zero_add,d2]
  have hw₀ : |U.w 0| ≤ W := hw.value _
  have hw₁ : |deriv U.w 0| ≤ W := (ctrl_next hw).value _
  have hW := (abs_nonneg _).trans hw₀
  apply le_trans (add_le_add le_rfl (abs_add_le _ _))
  simp only [abs_mul]
  calc
    _ ≤ W * |deriv f t| + (W * |deriv f t| + W*(W*|deriv (deriv f) t|)) := by gcongr
    _ ≤ _ := by
      nlinarith [mul_nonneg (sq_nonneg W) (abs_nonneg (deriv f t)),
        mul_nonneg hW (abs_nonneg (deriv (deriv f) t))]

theorem angular_nonflat (h : AngleLaw F q m W H) (hm : Mixed F D H)
    (hq : Distinct D q) (hW : 1 ≤ W) (t : ℝ) :
    m/(2*W+W^2) ≤ pairSize (firstModel F q) t := by
  obtain ⟨U,a,b,hw,_,ha,_,he⟩ := h t
  have h₁ := zero_lt_one.trans_le hW
  rw [div_le_iff₀ (by positivity : 0 < 2*W+W^2),mul_comm]
  have hh := pair_pull (hm.first q hq).down hw.down.down t
  rw [he] at hh
  exact ha.trans ((trig_nonflat _ _).trans hh)

theorem near_nonflat (h : AngleLaw F q m W H) (hm : Mixed F D H)
    (hq : Distinct D q) (hW : 1 ≤ W) (t : ℝ) :
    m/(2*W+W^2) ≤ pairSize (reducedPhase F q) t + 2*H*gapRadius q := by
  have hh := ctrl_next (hm.taylor hq)
  rw [minus_d (ctrl_diff (hm.fourth hq)) (ctrl_diff (hm.first q hq))] at hh
  have hh' := ctrl_next hh
  rw [minus_d (ctrl_diff (ctrl_next (hm.fourth hq)))
    (ctrl_diff (ctrl_next (hm.first q hq)))] at hh'
  refine (angular_nonflat h hm hq hW t).trans ?_
  have ha := (abs_sub_abs_le_abs_sub (deriv (firstModel F q) t)
    (deriv (reducedPhase F q) t))
  have hb := (abs_sub_abs_le_abs_sub (d2 (firstModel F q) t)
    (d2 (reducedPhase F q) t))
  rw [abs_sub_comm] at ha hb
  have he : |deriv (reducedPhase F q) t - deriv (firstModel F q) t| ≤ H*gapRadius q :=
    hh.value t
  have he' : |d2 (reducedPhase F q) t - d2 (firstModel F q) t| ≤ H*gapRadius q :=
    hh'.value t
  unfold pairSize
  linarith
#print axioms angle_jet
#print axioms pair_pull
#print axioms near_nonflat
end Helmholtz.Simple.Upper.Adaptive
end
