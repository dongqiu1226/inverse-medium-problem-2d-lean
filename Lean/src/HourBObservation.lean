import HourBStationary
import GeOriginalPhase
import GeRigidPhysical

/-! main.tex 1557–1618. Use the measured mismatch and the actual disk
infimum in the rigidity and phase clipping arguments. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.ContinuousBand Helmholtz.Simple.OpticalEstimate
open Helmholtz.Simple.OpticalComparison
open Set MeasureTheory Metric
open scoped Real
set_option maxHeartbeats 1400000

def times (s : Survey) (n : Medium) : Phase := Rigidity.time s.b n.n
def timeGap (s : Survey) (a b : Medium) : Phase := times s a - times s b

theorem period_point (s : Survey) (t : ℝ) :
    boundaryPoint s.b (t+period s.b) = boundaryPoint s.b t := by
  have hb : 0 < s.b := zero_lt_one.trans (s.hd.trans s.hb)
  have he : (t+period s.b)/s.b = t/s.b + 2*π := by
    unfold period
    rw [add_div,mul_div_cancel_right₀ _ hb.ne']
  rw [boundaryPoint,boundaryPoint,he,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem time_period (s : Survey) (a b : Medium) :
    periodic2 (timeGap s a b) (period s.b) := by
  constructor <;> intro x t <;>
    simp only [timeGap,times,Pi.sub_apply,Rigidity.time,period_point]

structure Observation where
  degree : ℕ
  β : ℝ
  H : ℝ
  W : ℝ
  M : ℝ
  c : ℝ
  B : ℝ
  C : ℝ
  U : ℝ
  V : ℝ
  P : ℝ
  ρ : ℝ
  hβ : 0 < β
  hH : 0 ≤ H
  hW : 0 ≤ W
  hM : 0 ≤ M
  hc : 0 < c
  hU : 0 ≤ U
  hV : 0 ≤ V
  hρ : 0 < ρ
  green : GreenKernel

def Observation.price (o : Observation) (s : Survey) :=
  max 1 (wholeCost o.degree o.β s.b o.H o.W o.M o.c o.B o.C o.U o.V o.P)

theorem Observation.positive (o : Observation) (s : Survey) : 0 < o.price s :=
  zero_lt_one.trans_le (le_max_left _ _)

structure Observation.Sound (o : Observation) (s : Survey) (S : Set Medium)
    (F : Forward) (m k₀ : ℝ) : Prop where
  exponent : m = order o.degree o.β
  family : ∀ n ∈ S, ∃ (U : Rigidity.Traces) (X : Rigidity.Family),
    Rigidity.RayData s.b n.n U X ∧ Rigidity.SantaloFormula s.b n.n X
  ceiling : ∀ n ∈ S, ∀ x ∈ closedBall (0:Plane) s.b, n.n x ≤ o.P
  short : ∀ n ∈ S, freeShort (boundaryPoint s.b) o.ρ (times s n)
  regularity : ∀ a ∈ S, ∀ b ∈ S, PhaseLift.Regular (timeGap s a b) o.M ∧
    HolderTop (timeGap s a b) (o.degree+1) o.β o.H ∧ ∀ x y, |timeGap s a b x y| ≤ o.W
  traces : ∀ n ∈ S, ∀ k : ℝ, k₀ ≤ k →
    ∃ (A r : Phase) (R : Signal),
      expansionOn (separated s.b o.ρ) k o.c o.B (times s n) A r
        (nearObservation o.green n s.b k) R ∧
      remBound (period s.b) k o.C (separated s.b o.ρ) R
  measurement : ∀ a ∈ S, ∀ b ∈ S, ∀ k : ℝ, k₀ ≤ k →
    let U := nearObservation o.green a s.b k
    let V := nearObservation o.green b s.b k
    Integrable (sigSq (U-V)) (endpoints (period s.b)) ∧
      measureCost (period s.b) U V ≤ (o.U*mismatch F a b k + o.V/k*energyError a b)^2

def firstCost (E : ℝ) := E*E^((4:ℝ)/5)

theorem Observation.split {o : Observation} {s : Survey} {S : Set Medium}
    {F : Forward} {m k₀ k : ℝ} (h : o.Sound s S F m k₀) (hm : 5 ≤ m)
    {a b : Medium} (ha : a ∈ S) (hb : b ∈ S) (hk : 0 < k) (hk' : k₀ ≤ k) :
    let t := mismatch F a b k
    let E := o.price s
    energyError a b ≤ firstCost E*((t+k⁻¹)*k⁻¹+(t+k⁻¹)^(m+1))^((4:ℝ)/5) ∧
    SplitAt (period s.b) k (t+k⁻¹) m E (timeGap s a b) := by
  have hs := s.hd.trans s.hb
  have ht := mismatch_nonneg F a b k
  have hp := add_pos_of_nonneg_of_pos ht (inv_pos.mpr hk)
  obtain ⟨u,x,hx,h₁⟩ := h.family a ha
  obtain ⟨v,y,hy,h₂⟩ := h.family b hb
  obtain ⟨A,r,R,hA,hR⟩ := h.traces a ha k hk'
  obtain ⟨B,q,Q,hB,hQ⟩ := h.traces b hb k hk'
  obtain ⟨hi,hf⟩ := h.measurement a ha b hb k hk'
  obtain ⟨hw,hd,hl⟩ := h.regularity a ha b hb
  have hshort := short_same o.hρ (h.short a ha) (h.short b hb)
  have he (t : ℝ) : times s a t t = times s b t t :=
    hshort (t,t) (by simpa only [away,mem_setOf_eq,dist_self,not_le] using o.hρ)
  have hu : UpperPair s.b o.P a b := fun z hz ↦ ⟨h.ceiling a ha z hz,h.ceiling b hb z hz⟩
  have hv : IsDifference (contrast a b) a b := ⟨contrast_ae a b,contrast_supported a b⟩
  have hrig := Rigidity.rigidity_L2 hs hx hy h₁ h₂
  have horder := hm.trans_eq h.exponent
  obtain ⟨h₀,hY,hX,hsp⟩ := PhaseLift.Single.phaseband hs o.hβ o.hH o.hW o.hM horder
    o.hc o.hU o.hV hu hv hk ht hw hd (time_period s a b) hl he
    (away_measurable (boundary_continuous s.b) o.ρ) hshort hA hB hi hR hQ hf hrig
  dsimp only
  rw [h.exponent]
  refine ⟨?_,hsp.grow hk hp (le_max_right _ _)⟩
  rw [div_eq_mul_inv] at hY
  have hY' := hY.trans (mul_le_mul_of_nonneg_right
    (show wholeCost o.degree o.β s.b o.H o.W o.M o.c o.B o.C o.U o.V o.P ≤
      o.price s from le_max_right _ _) (by positivity))
  have hz := o.positive s
  unfold firstCost
  rw [mul_assoc,← Real.mul_rpow hz.le (by positivity)]
  exact hX.trans (mul_le_mul (le_max_right _ _)
    (Real.rpow_le_rpow (two_nonneg _ _) hY' (by norm_num)) (Real.rpow_nonneg (two_nonneg _ _) _) hz.le)

#print axioms Observation.split
end Helmholtz.Simple.Upper
end
