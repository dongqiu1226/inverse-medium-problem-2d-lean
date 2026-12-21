import CriticalB8

/-! Section 6. One diagonal for both kinds of upper windows, their
separation from the detection band and the measured lower bound. -/
noncomputable section
open Filter Set Helmholtz.Data Helmholtz.Instability Helmholtz.Instability.Strip
open scoped Topology ContDiff
namespace Helmholtz.Critical.WFC0.B8Moving
set_option maxHeartbeats 3200000

def SameDiagonal (ε : ℝ) (F : Forward) : Prop :=
  ∃ (x : ℝ → Pair ε) (N : ℝ → ℝ),
    actual.free ∈ family x ∧ (∀ n ∈ family x, small actual ε n ∧ rays actual 5 n) ∧
    (∀ K, (x K).val.1 ∈ family x ∧ (x K).val.2 ∈ family x ∧
      actual.conjugate (x K).val.1 ∧ actual.conjugate (x K).val.2) ∧
    IsCompact (actual.contrast '' family x) ∧
    Tendsto (fun K => actual.contrast (x K).val.1) atTop (𝓝 0) ∧
    Tendsto (fun K => actual.contrast (x K).val.2) atTop (𝓝 0) ∧
    CriticalRates gap (err F) x N ∧ AdaptiveRates (err F) x N ∧
    (∀ p θ β C : ℝ, 0 < p → 0 < θ → 0 < β → β < 1 → 0 ≤ C →
      (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
        energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (Icc (K^β) K) ^ θ + K^(-p)))) ∧
      (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
        energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (band K) ^ θ + K^(-p))))) ∧
    ∃ (k : ℝ → ℝ) (a b d : ℝ), 0 < a ∧ a < b ∧ 0 < d ∧
      Tendsto k atTop atTop ∧
      (∀ β : ℝ, 0 < β → Tendsto (fun K => adaptive N K / K^β) atTop (𝓝 0)) ∧
      (∀ β : ℝ, 0 < β → ∀ᶠ K in atTop, k K < K^β) ∧
      (∀ p : ℝ, 0 < p → Tendsto (fun K => K^p * err F (x K) (k K)) atTop atTop) ∧
      ∀ᶠ K in atTop, b*N K < adaptive N K ∧
        k K ∈ Icc (a*N K) (b*N K) ∧
        maximum (err F (x K)) (Icc (a*N K) (b*N K)) = err F (x K) (k K) ∧
        d * Real.sqrt (N K) * gap (x K) ≤ err F (x K) (k K)

variable {ε : ℝ} {F : Forward}

theorem simultaneous_detector {H : Radial.Profile}
    (c : HourD.ClassicalFacts H)
    (hF : Acoustic.ForwardProblem {n | small actual ε n} F)
    (h : AdaptiveConclusion ε F) : SameDiagonal ε F := by
  obtain ⟨x,N,hf,hs,hm,hc,h₁,h₂,hr,hw,hbad,a,b,d,ha,hab,hd,hl⟩ := h
  obtain ⟨k,hk,hβ,he⟩ := select_detector c hF hr ha hab hl
  obtain ⟨ho,hsep⟩ := relative_cutoff hw hr.2.2.1 b
  refine ⟨x,N,hf,hs,hm,hc,h₁,h₂,hr,hw,hbad,k,a,b,d,ha,hab,hd,hk,ho,hβ,?_,hsep.and he⟩
  intro p hp
  refine tendsto_atTop_mono' atTop ?_ ((hr.1 p hp).const_mul_atTop hd)
  filter_upwards [he,hr.2.2.1.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0 : ℝ)] with K hdet hn hK
  have hroot : 1 ≤ Real.sqrt (N K) := by
    simpa using Real.sqrt_le_sqrt hn
  have hg : 0 ≤ gap (x K) := norm_nonneg _
  calc
    d * (K^p * gap (x K)) = K^p * (d * 1 * gap (x K)) := by ring
    _ ≤ K^p * err F (x K) (k K) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hd.le) hg).trans hdet.2.2)
      (Real.rpow_nonneg hK.le _)

theorem SameDiagonal.project (h : SameDiagonal ε F) :
    AdaptiveConclusion ε F ∧ Detection ε F := by
  obtain ⟨x,N,hf,hs,hm,hc,h₁,h₂,hr,hw,hbad,k,a,b,d,ha,hab,hd,hk,_,hβ,_,he⟩ := h
  refine ⟨⟨x,N,hf,hs,hm,hc,h₁,h₂,hr,hw,hbad,a,b,d,ha,hab,hd,?_⟩,
    x,N,k,hc,hr,hk,hβ,a,b,d,ha,hab,hd,he.mono (fun _ hh => hh.2)⟩
  filter_upwards [he] with K hh
  exact hh.2.2.2.trans_eq hh.2.2.1.symm

#print axioms simultaneous_detector
#print axioms SameDiagonal.project
end Helmholtz.Critical.WFC0.B8Moving
end
