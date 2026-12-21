import DetectorB9
import FixedB9

/-! The detector, its maximum and both high windows for independent
physical representatives and arbitrary angular bases. -/
noncomputable section
namespace Helmholtz.Main
open Set Filter MeasureTheory
open scoped Topology ContDiff Real
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Instability Helmholtz.Instability.P1HS
open Helmholtz.Instability.P1HS.Cone.Manuscript (hsSize)
open Helmholtz.Critical Helmholtz.Critical.WFC0 Helmholtz.Critical.WFC0.B8Moving
open Angular
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 3600000
variable {ε : ℝ} {F : Forward} {L : KernelFamily}

def twinReading (x : ℝ → Pair ε) (G H : ℝ → Forward) (K : ℝ) :=
  observedError (G K) (H K) (x K).val.1 (x K).val.2

theorem Unified.same_readings (u : Unified F L) (h : SameDiagonal ε F) :
    ∃ (x : ℝ → Pair ε) (N k : ℝ → ℝ) (a b d : ℝ),
      actual.free ∈ family x ∧ (∀ n ∈ family x, small actual ε n ∧ rays actual 5 n) ∧
      (∀ K, actual.conjugate (x K).val.1 ∧ actual.conjugate (x K).val.2) ∧
      IsCompact (actual.contrast '' family x) ∧
      Tendsto (fun K => actual.contrast (x K).val.1) atTop (𝓝 0) ∧
      Tendsto (fun K => actual.contrast (x K).val.2) atTop (𝓝 0) ∧
      CriticalRates gap (err F) x N ∧ AdaptiveRates (err F) x N ∧
      0 < a ∧ a < b ∧ 0 < d ∧ Tendsto k atTop atTop ∧
      (∀ β : ℝ, 0 < β → ∀ᶠ K in atTop, k K < K^β) ∧
      ∀ G H : ℝ → Forward,
        (∀ K, ForwardProblem {(x K).val.1} (G K)) →
        (∀ K, ForwardProblem {(x K).val.2} (H K)) →
        ∀ {ι : Type} (e : ℝ → HilbertBasis ι ℂ (Waves arc)),
        (∀ D β : ℝ, 0 < D → 0 < β → β < 1 →
          Tendsto (fun K : ℝ => K^D * maximum (twinReading x G H K) (Icc (K^β) K)) atTop (𝓝 0)) ∧
        (∀ D : ℝ, 0 < D →
          Tendsto (fun K : ℝ => K^D * fixedHS L (e K) (x K) (Icc (adaptive N K) K)) atTop (𝓝 0)) ∧
        (∀ p : ℝ, 0 < p → Tendsto (fun K => K^p * twinReading x G H K (k K)) atTop atTop) ∧
        ∀ᶠ K in atTop, b*N K < adaptive N K ∧ k K ∈ Icc (a*N K) (b*N K) ∧
          maximum (twinReading x G H K) (Icc (a*N K) (b*N K)) = twinReading x G H K (k K) ∧
          fixedHS L (e K) (x K) (Icc (a*N K) (b*N K)) = twinReading x G H K (k K) ∧
          d * Real.sqrt (N K) * gap (x K) ≤ twinReading x G H K (k K) := by
  obtain ⟨x,N,hf,hs,hm,hc,h₁,h₂,hr,hw,_,k,a,b,d,ha,hab,hd,hk,_,hβ,hp,he⟩ := h
  refine ⟨x,N,k,a,b,d,hf,hs,fun K => (hm K).2.2,hc,h₁,h₂,hr,hw,ha,hab,hd,hk,hβ,?_⟩
  intro G H g h ι e
  have eq (K t : ℝ) (ht : 0 < t) : err F (x K) t = twinReading x G H K t :=
    u.sectionOne.results.compare_readings (fixedMaterial _ (x K).property.1).property
      (fixedMaterial _ (x K).property.2).property (g K) (mem_singleton _)
      (h K) (mem_singleton _) ht
  have win (K l r : ℝ) (hl : 0 < l) :
      maximum (err F (x K)) (Icc l r) = maximum (twinReading x G H K) (Icc l r) := by
    unfold maximum
    apply congrArg sSup
    exact Set.image_congr fun t ht => eq K t (hl.trans_le ht.1)
  have hswin (K l r : ℝ) (hl : 0 < l) :
      maximum (twinReading x G H K) (Icc l r) = fixedHS L (e K) (x K) (Icc l r) :=
    u.window (g K) (h K) (fixedMaterial _ (x K).property.1)
      (fixedMaterial _ (x K).property.2) (mem_singleton _) (mem_singleton _)
      (fun _ ht => hl.trans_le ht.1) (e K)
  refine ⟨?_,?_,?_,?_⟩
  · intro D β hD hb hu
    refine (hr.2.1 D β hD hb hu).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with K hK
    exact congrArg (fun v : ℝ => K^D * v) (win K _ K (Real.rpow_pos_of_pos hK β))
  · intro D hD
    refine (hw.2.2 D hD).congr' ?_
    filter_upwards [hr.2.2.1.eventually (eventually_gt_atTop 0)] with K hn
    have ht : 0 < adaptive N K := lt_of_lt_of_le (pow_pos hn 2) (le_max_left _ _)
    exact congrArg (fun v : ℝ => K^D * v) ((win K _ K ht).trans (hswin K _ K ht))
  · intro p hpos
    refine (hp p hpos).congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with K ht
    exact congrArg (fun v : ℝ => K^p * v) (eq K _ ht)
  filter_upwards [he,hr.2.2.1.eventually (eventually_gt_atTop 0)] with K hh hn
  have hl := mul_pos ha hn
  have ht := eq K (k K) (hl.trans_le hh.2.1.1)
  have hlower := (win K _ (b*N K) hl).symm.trans (hh.2.2.1.trans ht)
  exact ⟨hh.1,hh.2.1,hlower,(hswin K _ _ hl).symm.trans hlower,hh.2.2.2.trans_eq ht⟩

#print axioms Unified.same_readings
end Helmholtz.Main
end
