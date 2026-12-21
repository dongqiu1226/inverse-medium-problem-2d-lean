import WFC0Assemble
import HourDBand

/-! main.tex, (detect) and the comparison following Theorem 1.3.
Choose an actual frequency of detection. The selection is made before
the exponent of the high window, so a single selector works for every β. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Critical.WFC0
open Helmholtz.Data Helmholtz.Instability Helmholtz.HourD

variable {H : Radial.Profile} {ε a b : ℝ} {F : Forward}
  {x : ℝ → Pair ε} {N : ℝ → ℝ}

theorem err_at_positive (c : ClassicalFacts H)
    (f : Acoustic.ForwardProblem {n | small actual ε n} F) (p : Pair ε) :
    ContinuousOn (err F p) (Ioi 0) := by
  have h₁ := forward_continuous c f (n:=p.val.1) p.property.1.1
    (p.property.1.1.1.of_le (by norm_num))
  have h₂ := forward_continuous c f (n:=p.val.2) p.property.2.1
    (p.property.2.1.1.of_le (by norm_num))
  exact (h₁.sub h₂).norm

theorem attains (c : ClassicalFacts H) (f : Acoustic.ForwardProblem {n | small actual ε n} F)
    (p : Pair ε) (ha : 0 < a) (hab : a ≤ b) :
    ∃ t ∈ Icc a b, maximum (err F p) (Icc a b) = err F p t := by
  have hne := nonempty_Icc.mpr hab
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn hne
    ((err_at_positive c f p).mono (fun _ h => ha.trans_le h.1))
  have hu : err F p t ∈ upperBounds (err F p '' Icc a b) := by
    rintro _ ⟨s,hs,rfl⟩
    exact hm hs
  exact ⟨t,ht,le_antisymm (csSup_le (hne.image _) hu)
    (le_csSup ⟨_,hu⟩ (mem_image_of_mem _ ht))⟩

/-- The same scale and the same pairs as in the diagonal argument.
There is no assumption of continuity in the pair or in K. -/
theorem select_detector (c : ClassicalFacts H)
    (f : Acoustic.ForwardProblem {n | small actual ε n} F)
    (rates : CriticalRates gap (err F) x N)
    (ha : 0 < a) (hab : a < b) {d : ℝ}
    (h : ∀ᶠ K : ℝ in atTop, d * Real.sqrt (N K) * gap (x K) ≤
      maximum (err F (x K)) (Icc (a*N K) (b*N K))) :
    ∃ k : ℝ → ℝ, Tendsto k atTop atTop ∧
      (∀ β : ℝ, 0 < β → ∀ᶠ K in atTop, k K < K^β) ∧
      ∀ᶠ K in atTop, k K ∈ Icc (a*N K) (b*N K) ∧
        maximum (err F (x K)) (Icc (a*N K) (b*N K)) = err F (x K) (k K) ∧
        d * Real.sqrt (N K) * gap (x K) ≤ err F (x K) (k K) := by
  have exists_max (K : ℝ) : ∃ t, 0 < N K → t ∈ Icc (a*N K) (b*N K) ∧
      maximum (err F (x K)) (Icc (a*N K) (b*N K)) = err F (x K) t := by
    by_cases hp : 0 < N K
    · obtain ⟨t,ht,hm⟩ := attains c f (x K) (mul_pos ha hp)
        (mul_le_mul_of_nonneg_right hab.le hp.le)
      exact ⟨t,fun _ => ⟨ht,hm⟩⟩
    exact ⟨0,fun hn => (hp hn).elim⟩
  choose k hk using exists_max
  have hn := rates.2.2.1
  have hp := hn.eventually (eventually_gt_atTop 0)
  refine ⟨k,tendsto_atTop_mono' atTop ?_ (hn.const_mul_atTop ha),?_,?_⟩
  · exact hp.mono fun K hK => (hk K hK).1.1
  · intro β hβ
    filter_upwards [hp,detection_below_window (b:=b) rates hβ] with K hK hl
    exact (hk K hK).1.2.trans_lt hl
  filter_upwards [hp,h] with K hK hd
  obtain ⟨hi,he⟩ := hk K hK
  exact ⟨hi,he,hd.trans_eq he⟩

def Detection (ε : ℝ) (F : Forward) :=
  ∃ (x : ℝ → Pair ε) (N k : ℝ → ℝ),
    IsCompact (actual.contrast '' family x) ∧ CriticalRates gap (err F) x N ∧
    Tendsto k atTop atTop ∧ (∀ β : ℝ, 0 < β → ∀ᶠ K in atTop, k K < K^β) ∧
    ∃ a b d : ℝ, 0 < a ∧ a < b ∧ 0 < d ∧ ∀ᶠ K in atTop,
      k K ∈ Icc (a*N K) (b*N K) ∧
      maximum (err F (x K)) (Icc (a*N K) (b*N K)) = err F (x K) (k K) ∧
      d * Real.sqrt (N K) * gap (x K) ≤ err F (x K) (k K)

theorem Conclusion.detection (h : Conclusion ε F) (c : ClassicalFacts H)
    (f : Acoustic.ForwardProblem {n | small actual ε n} F) : Detection ε F := by
  obtain ⟨x,N,_,_,_,hc,_,_,hr,_,a,b,d,ha,hab,hd,hl⟩ := h
  obtain ⟨k,hk,hβ,he⟩ := select_detector c f hr ha hab hl
  exact ⟨x,N,k,hc,hr,hk,hβ,a,b,d,ha,hab,hd,he⟩

#print axioms select_detector
#print axioms Conclusion.detection
end Helmholtz.Critical.WFC0
end
