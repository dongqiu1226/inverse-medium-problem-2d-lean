import NextB3Off

/-! Uniform size of the preimages of the two ends of a Morse window,
both for the exact and the comparison phase. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1000000

structure Scale (L : ℝ) where
  R : ℝ
  α : ℝ
  β : ℝ
  u : ℝ
  m : ℝ
  W : ℝ
  pos : 0 < R
  lower : 0 < α
  order : α ≤ β
  sub : 0 < u
  win : u < R * Real.sqrt α
  slow : 0 < m
  straight_min : m ≤ 1
  straight_max : 1 ≤ W
  narrow : W*R ≤ L/2

variable {L sep z t : ℝ} {a : ℝ → ℝ} {b : ℝ → ℂ} {U : ArcParam}
namespace Scale
variable (s : Scale L)

def core := s.m * (s.u / Real.sqrt s.β)

theorem beta : 0 < s.β := s.lower.trans_le s.order
theorem positive : 0 < s.core :=
  mul_pos s.slow (div_pos s.sub (Real.sqrt_pos.mpr s.beta))

theorem short : 2*s.core ≤ L := by
  have h := s.win.trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt s.order) s.pos.le)
  have h' := (div_lt_iff₀ (Real.sqrt_pos.mpr s.beta)).mpr h
  have hh := mul_le_mul (s.straight_min.trans s.straight_max) h'.le
    (div_nonneg s.sub.le (Real.sqrt_nonneg _)) (zero_le_one.trans s.straight_max)
  unfold core
  linarith [s.narrow]

def Speed (U : ArcParam) :=
  Controlled 3 s.W U.w ∧ ∀ x ∈ zone s.R, s.m ≤ U.w x

theorem plain : s.Speed ArcParam.straight :=
  ⟨straight_w s.straight_max,fun _ _ => s.straight_min⟩

variable {s}
theorem secants (hU : s.Speed U) {x y : ℝ} (hx : x ∈ zone s.R) (hy : y ∈ zone s.R)
    (hxy : x < y) :
    s.m*(y-x) ≤ U.t y-U.t x ∧ U.t y-U.t x ≤ s.W*(y-x) := by
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope U.t hxy U.continuous.continuousOn
    (fun t _ => (U.regular t).differentiableAt.differentiableWithinAt)
  have he' : U.w z = (U.t y-U.t x)/(y-x) := by
    simpa only [(U.regular z).deriv,slope_def_field] using he
  have hh : s.m ≤ U.w z ∧ U.w z ≤ s.W :=
    ⟨hU.2 _ ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩,(le_abs_self _).trans (hU.1.value _)⟩
  rwa [he',le_div_iff₀ (sub_pos.mpr hxy),div_le_iff₀ (sub_pos.mpr hxy)] at hh

theorem bounds (hU : s.Speed U) (p : Morse s.R s.α s.β) :
    -L/2 ≤ U.t (p.inv (-s.u)) ∧ U.t (p.inv (-s.u)) ≤ -s.core ∧
    s.core ≤ U.t (p.inv s.u) ∧ U.t (p.inv s.u) ≤ L/2 := by
  have h₀ : (0:ℝ) ∈ zone s.R := ⟨neg_lt_zero.mpr s.pos,s.pos⟩
  have hα := s.lower
  have hb := Real.sqrt_pos.mpr s.beta
  have hu := s.sub
  have hW := zero_le_one.trans s.straight_max
  have hR := s.win
  obtain ⟨hl,hl'⟩ := p.at_inv hα (show -s.u ∈ Helmholtz.Simple.FiniteMorse.RealArc.win s.R s.α from
    abs_lt.mp (by rwa [abs_neg,abs_of_pos hu]))
  obtain ⟨hr,hr'⟩ := p.at_inv hα (show s.u ∈ Helmholtz.Simple.FiniteMorse.RealArc.win s.R s.α from
    abs_lt.mp (by rwa [abs_of_pos hu]))
  have ha : Real.sqrt (Q p.h (p.inv (-s.u))) ≤ Real.sqrt s.β :=
    Real.sqrt_le_sqrt (avg_range norm_triangular p.continuous p.pinched hl).2
  have hc : Real.sqrt (Q p.h (p.inv s.u)) ≤ Real.sqrt s.β :=
    Real.sqrt_le_sqrt (avg_range norm_triangular p.continuous p.pinched hr).2
  rw [chart] at hl' hr'
  have hx : p.inv (-s.u) < 0 := by
    by_contra! h
    linarith [mul_nonneg h (Real.sqrt_nonneg (Q p.h (p.inv (-s.u))))]
  have hy : 0 < p.inv s.u := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg (Q p.h (p.inv s.u)))]
  have hx' : s.u / Real.sqrt s.β ≤ -p.inv (-s.u) := by
    rw [div_le_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_left ha (neg_nonneg.mpr hx.le)]
  have hy' : s.u / Real.sqrt s.β ≤ p.inv s.u := by
    rw [div_le_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_left hc hy.le]
  obtain ⟨h₁,h₂⟩ := secants hU hl h₀ hx
  obtain ⟨h₃,h₄⟩ := secants hU h₀ hr hy
  rw [U.centered] at h₁ h₂ h₃ h₄
  unfold core
  refine ⟨?_,?_,?_,?_⟩
  · linarith [s.narrow,mul_le_mul_of_nonneg_left hl.1.le hW]
  · linarith [mul_le_mul_of_nonneg_left hx' s.slow.le]
  · linarith [mul_le_mul_of_nonneg_left hy' s.slow.le]
  linarith [s.narrow,mul_le_mul_of_nonneg_left hr.2.le hW]

theorem support (w : Windows L s.core sep) (hU : s.Speed U)
    (p : Morse s.R s.α s.β) (ht : chord L z t < 2*w.η)
    (ha : tsupport a ⊆ patch L w.δ z) (hb : tsupport b ⊆ patch L w.δ z) :
    withinPeriod a b t (U.t (p.inv (-s.u))) (U.t (p.inv s.u)) L ∧
    Vanish (sample (U.ampl a t)) (p.inv (-s.u)) ∧
    Vanish (sample (U.ampl a t)) (p.inv s.u) := by
  obtain ⟨hl,hx,hy,hr⟩ := bounds hU p
  obtain ⟨h₁,h₂,h₃⟩ := w.centered ht hl hx hy hr
  exact ⟨support_cut ha hb (by linarith [s.positive]) (by linarith) h₃,
    ampl_vanish U (fun h => h₁ (ha h)),ampl_vanish U (fun h => h₂ (ha h))⟩

end Scale
#print axioms Scale.bounds
#print axioms Scale.support
end Helmholtz.Simple.Upper.Adaptive
end
