import HourContinuation

noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Data Helmholtz.P1S5Flow Helmholtz.Nontrapping Helmholtz.Continuation
open Helmholtz2D.Radius

def Geometric (S : Set Medium) (F : Forward) (m : ℝ) (p : Parameters m) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ K : ℝ, p.K₀ < K → ∀ k ∈ Data.band K,
    mismatch F a b k < p.t₀ →
    ∃ H : ℝ, 0 ≤ H ∧
      (k⁻¹ ≤ mismatch F a b k →
        CoarseInput m k⁻¹ (mismatch F a b k) H (energyError a b) (uniformError a b) p.C) ∧
      (mismatch F a b k < k⁻¹ →
        FineInput m k⁻¹ (mismatch F a b k) H (energyError a b) (uniformError a b) p.C p.b p.c p.B)

def tailFactor (l : ℕ) (ε d m : ℝ) := 2*ε * d^(-m) * cost l

theorem high_radius {l : ℕ} {β ε m d s A Q : ℝ} {u v : Medium}
    (hm : m = (l:ℝ)+β) (hb : 0 < β) (hb' : β ≤ 1) (he : 0 ≤ ε)
    (hu : u ∈ regular l β ε) (hv : v ∈ regular l β ε)
    (hq : 0 < Q) (hd : 0 < d) (hs : 0 < s) (hA : 0 < A)
    (h : halfBall (mediumProfile u v) (2*d*Q) ≤ A * Real.exp (-(s*Q))) :
    uniformError u v ≤ lowFactor l d s A * Real.exp (-(s/2*Q)) +
      tailFactor l ε d m * Q^(-m) := by
  subst m
  refine (taylorcut hb hb' he (mul_pos hd hq) hu hv).trans
    (add_le_add (low_decay hq hd hs hA h l) (le_of_eq ?_))
  unfold tailFactor
  rw [Real.mul_rpow hd.le hq.le]
  ring

theorem two_norms {X Y z t C Q : ℝ} (hq : 1 ≤ Q) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (h : X ≤ C * Y) (hy : Y ≤ z+t) :
    C*z + z/Q ≤ (C+1)*z ∧ X ≤ C*z + (C+1)*t ∧ Y ≤ z + (C+1)*t := by
  constructor
  · rw [add_mul,one_mul]
    exact add_le_add le_rfl (div_le_self hz hq)
  constructor
  · refine (h.trans (mul_le_mul_of_nonneg_left hy hC)).trans ?_
    rw [mul_add,add_mul,one_mul]
    exact add_le_add le_rfl (le_add_of_nonneg_right ht)
  · rw [add_mul,one_mul]
    exact hy.trans (add_le_add le_rfl (le_add_of_nonneg_left (mul_nonneg hC ht)))

theorem analytic {S : Set Medium} {l : ℕ} {β ε m : ℝ} {F : Forward} {p : Parameters m}
    (hm : m = (l:ℝ)+β) (hb : 0 < β) (hb' : β ≤ 1) (he : 0 ≤ ε)
    (hS : S ⊆ regular l β ε) (hc : ∀ u ∈ S, ContinuousOn (F u) (Set.Ici 1))
    (hg : Geometric S F m p)
    (hw : MeanWindows S F) :
    ∃ q : Parameters m, p.A ≤ q.A ∧ p.K₀ = q.K₀ ∧ p.t₀ = q.t₀ ∧
      AnalyticBounds S F m q := by
  obtain ⟨B,d,s,A,hB,hd,hs,hA,ball⟩ := small_ball he hS hw
  let L := lowFactor l d s A
  let T := tailFactor l ε d m
  let U := max p.A (max ((supportCost+1)*L) ((supportCost+1)*T))
  have hU : p.A ≤ U := le_max_left _ _
  have hL : (supportCost+1)*L ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hT : (supportCost+1)*T ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  let q : Parameters m :=
    { p with
      A := U
      hA := p.hA.trans_le hU
      dominates := p.dominates.trans hU
      a := s/2
      ha := by positivity
      D := B
      hD := hB.le }
  refine ⟨q,hU,rfl,rfl,hc,hg,?_⟩
  intro u hu v hv K δ hK hδ hmean
  dsimp only
  intro hQ
  let Q := effectiveRadius K δ
  have hq : 1 ≤ Q := (by linarith : 1 ≤ K).trans (radius_ge (by linarith : 0 < K) hδ)
  have hp := zero_lt_one.trans_le hq
  have hsc := supportCost_pos
  have hl : 0 ≤ L := by unfold L lowFactor turn; positivity
  have ht : 0 ≤ T := by
    have := cost_nonneg l
    unfold T tailFactor
    positivity
  let z := L * Real.exp (-(s/2*Q))
  let t := T * Q^(-m)
  have hz : 0 ≤ z := by unfold z; positivity
  have ht' : 0 ≤ t := by unfold t; positivity
  have hy : uniformError u v ≤ z + t :=
    high_radius hm hb hb' he (hS hu) (hS hv) hp hd hs hA (ball u hu v hv K δ hK hδ hmean hQ)
  obtain ⟨he₁,he₂,he₃⟩ := two_norms hq hz ht' hsc.le (energy_le_uniform u v) hy
  have et : (supportCost+1)*t ≤ U * Q^(-m) := by
    unfold t
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hT (by positivity)
  refine ⟨supportCost*z,z,mul_nonneg hsc.le hz,hz,he₁.trans ?_,
    he₂.trans (add_le_add le_rfl et),he₃.trans (add_le_add le_rfl et)⟩
  unfold z
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le

end Helmholtz.Simple.Diff
end
