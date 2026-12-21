import CnRadiusBound
import PlanarInverseAPI

/-!
Appendix A, lines 2795–2820. Control the actual differential of negative arrival time at each point of the punctured disk. The separate smooth Lipschitz bound never enters the output.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


variable {m n f : Fn} {E ρ C D δ d A r : ℝ} {N : ℕ}
variable {P : ℝ → ℝ} {X q : Family} {S : Domains} {p : Plane}

theorem gradient_from_force (h : ShrinkingCircle m ρ S p E P X q)
    (hc : Coefficient m D) (hm : Bounds m C) (hd : 0 < δ)
    (hb : ∀ t ∈ Ioo 0 E, ∀ F V W : ℝ → Plane, Motion m ρ P X q t F V W →
      ∀ s, δ^2 ≤ bend m (X t s) (F s)) (x : Plane) (hx : x ∈ interior (S 0))
    (hxp : x ≠ p) : ‖fderiv ℝ (arrival S E) x‖ ≤ Real.sqrt C/δ := by
  obtain ⟨ht,hh⟩ := h.nested.boundary hx hxp
  let t := last S E x
  obtain ⟨F,V,W,hw⟩ := h.motion t ht
  have h₀ := hb t ht _ _ _ hw
  have h₁ (s : ℝ) := arrival_derivatives (swept_smooth planar_inverse hc h.nested
    h.trace ht hw (h.smooth t ht) (fun r ↦ (pow_pos hd 2).trans_le (h₀ r)) s)
  have ha : Arrival (arrival S E) P X t :=
    ⟨swept_value h.nested h.trace ht,swept_time h.nested h.trace ht P,
      fun s ↦ (h₁ s).1⟩
  rw [h.trace _ ht] at hh
  obtain ⟨s,hs⟩ := hh
  have hp : 0 < ‖q t s‖ :=
    lt_of_lt_of_le (div_pos zero_lt_one hc.cp) (momentum_bounds hc hw.loop s).1
  rw [← hs]
  exact (arrival_bound hp (loop_normal hc hw.loop s) (hm.pos _) hd
    (ha.tangent hw hc s) (ha.normal hw hc s) (h₀ s)).trans
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hm.upper _)) hd.le)

def slopeBudget (C ρ d A r : ℝ) (N : ℕ) :=
  Real.sqrt C / margin C ρ d A r N

theorem slope_pos (hC : 0 < C) (hρ : 0 < ρ) (hd : 0 < d) (A r : ℝ) (N : ℕ) :
    0 < slopeBudget C ρ d A r N :=
  div_pos (Real.sqrt_pos_of_pos hC) (margin_pos hC hρ hd _ _ _)

theorem controlled_arrival (hT : SurfaceTheorem) (hD : SignedCollar)
    (hμ : Mollified n A (r^3) f) (hlog : logWeight m = f)
    (hs : ContDiff ℝ ∞ m) (hc : Coefficient m D) (hm : Bounds m C)
    (hf : flatOutside m ρ) (hρ : 0 < ρ) (hl : leaves m ρ)
    (hg : Loss m ρ d) (hd : 0 < d) (hr : 1 ≤ r)
    (hN : variationCap C ρ ≤ 2^N/2) :
    ∃ (S : Domains) (p : Plane) (E : ℝ), S 0 = Metric.closedBall (0:Plane) ρ ∧
      Nested S p E ∧ ShrinkingCharts m (arrival S E) (interior (S 0)) p E ∧
      ∀ x ∈ interior (S 0), x ≠ p →
        ‖fderiv ℝ (arrival S E) x‖ ≤ slopeBudget C ρ d A r N := by
  obtain ⟨S,p,E,Q,Y,h,g,hY,hP,hS⟩ := smooth_shrink hT hD hs hc hf hl hρ
  have hδ := margin_pos hm.cp hρ hd A r N
  have hb (s : ℝ) (hₛ : s ∈ Ioo 0 E) (F V W : ℝ → Plane)
      (ha : Motion m ρ Q (coordinates Q Y) (coordinates Q (momentum m Q Y)) s F V W) :=
    actual_margin hμ hlog hs hc hm hf hρ h g hY hP hS hg hd hr hN hₛ ha
  refine ⟨S,p,E,hS.start,hS.nested,?_,gradient_from_force hS hc hm hδ hb⟩
  refine swept_charts (R := ρ) (q := coordinates Q (momentum m Q Y)) planar_inverse hc hS.nested hS.trace hS.smooth ?_
  intro s hₛ
  obtain ⟨F,V,W,ha⟩ := hS.motion s hₛ
  exact ⟨F,V,W,ha,fun u ↦ (pow_pos hδ 2).trans_le (hb s hₛ F V W ha u)⟩

#print axioms gradient_from_force
#print axioms slope_pos
#print axioms controlled_arrival

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
