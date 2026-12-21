import FinishB1PhaseBand
import FinishB1Operators

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set
open Helmholtz.Data (Forward Medium mismatch energyError)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.PhaseLift.Single (twoNorm SplitAt)
open Helmholtz.Paper.WKB (TwoOrders)
open scoped Real
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {F : Forward} {m β ε : ℝ} {l : ℕ} {Y : Radial.Profile}

def NativeClipping (S : Set Medium) (F : Forward) (m : ℝ) :=
  ∃ r C : ℝ, 1 < r ∧ 0 < C ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ k : ℝ, 1 ≤ k →
      let w := Rigidity.time r a.n - Rigidity.time r b.n
      let D := mismatch F a b k+k⁻¹
      let Z := twoNorm (period r) w
      Z ≤ C * (D/k + D^(m+1)) ∧ energyError a b ≤ C*Z^((4:ℝ)/5) ∧
      SplitAt (period r) k D m C w

open MeasureTheory Metric Helmholtz.Simple.PhaseLift
open Helmholtz.Simple.PhaseLift.Single Helmholtz.Simple.ContinuousBand
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Optimality.AngularParity.Disk.Wide (PhysicalSynthesis)
open Helmholtz.P1S5Prior (covers media_spec)

def NativeClippingAt (s : Survey) (S : Set Medium) (F : Forward) (m : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ k : ℝ, 1 ≤ k →
    let w := timeGap s a b
    let D := mismatch F a b k+k⁻¹
    let Z := twoNorm (period s.b) w
    Z ≤ C * (D/k + D^(m+1)) ∧ energyError a b ≤ C*Z^((4:ℝ)/5) ∧
      SplitAt (period s.b) k D m C w

theorem clip_of_sound {s : Survey} {o : Observation} {k₀ : ℝ}
    (hs : o.Sound s S F m k₀) (hm : 5 ≤ m) : NativeClippingAt s S F m := by
  refine ⟨PhaseBand.price o s k₀,PhaseBand.price_pos _ _ _,?_⟩
  intro a ha b hb k hk
  have hk' := zero_lt_one.trans_le hk
  have hx := PhaseBand.preliminary hs ha hb
  rcases le_total k₀ k with hv|hv
  · obtain ⟨hy,hsp⟩ := PhaseBand.above hs hm ha hb hk' hv
    exact ⟨hy,hx,hsp⟩
  obtain ⟨hy,hsp⟩ := PhaseBand.below hs ha hb hk' hv
  exact ⟨hy,hx,hsp⟩

theorem clip_of_expansion {s : Survey} {o q : Observation} {γ k₀ : ℝ}
    {hs : SimpleFamily S} (d : Collar hs γ) (hsb : s.b = 1+γ)
    (san : SantaloIdentity) (physical : PhysicalSynthesis s q S F)
    (green : o.green = q.green) (width : o.ρ ≤ γ)
    (hm : 5 ≤ m) (he : m = order o.degree o.β)
    (regularity : ∀ a ∈ S, ∀ b ∈ S, PhaseLift.Regular (timeGap s a b) o.M ∧
      HolderTop (timeGap s a b) (o.degree+1) o.β o.H ∧ ∀ x y, |timeGap s a b x y| ≤ o.W)
    (traces : ∀ n ∈ S, ∀ k : ℝ, k₀ ≤ k →
      ∃ (A r : Phase) (R : Signal),
        expansionOn (Helmholtz.Simple.PhaseLift.Single.separated s.b o.ρ) k o.c o.B (times s n) A r
          (nearObservation o.green n s.b k) R ∧
        remBound (period s.b) k o.C (Helmholtz.Simple.PhaseLift.Single.separated s.b o.ρ) R) :
    NativeClippingAt s S F m := by
  obtain ⟨L,c,D,_,_,hD,_,transfer⟩ := physical
  obtain ⟨E,hE,h⟩ := transfer 1 one_pos
  obtain ⟨l,α,M,_,_,_,_,bounds⟩ := hs.1
  let p : Observation := {o with U:=D, V:=E, P:=M+1, hU:=hD.le, hV:=hE.le}
  apply clip_of_sound (s:=s) (o:=p) (k₀:=max 1 k₀) _ hm
  refine ⟨he,?_,?_,?_,regularity,?_,?_⟩
  · intro n hn
    obtain ⟨a,rfl⟩ := covers hs hn
    have hb : 1 < s.b := s.hd.trans s.hb
    have hr : s.b < 1+4*γ := by rw [hsb]; linarith [d.pos]
    obtain ⟨ray,area⟩ := actual_lens san (media_spec hs a).2.2.1 (d.simple a) hb hr
    exact ⟨_,_,ray,area⟩
  · intro n hn x _
    have hx := (bounds n hn).2.1 0 (Nat.zero_le l) x
    rw [norm_iteratedFDeriv_zero] at hx
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans hx)
  · intro n _
    exact common_strip (s.hd.trans s.hb) n (by rw [hsb]; linarith)
  · intro n hn k hk
    exact traces n hn k ((le_max_right _ _).trans hk)
  intro a ha b hb k hk
  obtain ⟨hi,_,hbnd,_⟩ := h k ((le_max_left _ _).trans hk) a ha b hb
  rw [Real.rpow_neg_one,← div_eq_mul_inv] at hbnd
  change Integrable (sigSq (nearObservation o.green a s.b k-nearObservation o.green b s.b k))
      (endpoints (period s.b)) ∧
    measureCost (period s.b) (nearObservation o.green a s.b k) (nearObservation o.green b s.b k)
      ≤ (D*mismatch F a b k+E/k*energyError a b)^2
  rw [green]
  have hsqrt (z : ℝ) : z ≤ (Real.sqrt z)^2 := by rw [Real.sq_sqrt']; exact le_max_left _ _
  exact ⟨hi,(hsqrt _).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hbnd 2)⟩


#print axioms clip_of_expansion
end Helmholtz.Simple.Upper.Incoming.Boundary
end

