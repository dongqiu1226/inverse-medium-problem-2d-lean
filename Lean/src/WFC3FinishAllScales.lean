import WFC3FinishUniformJets

/-! Class C. Theorem 1.3 (main.tex 298–322), with (detect) at every
index. Only a bounded initial part of the indexing half-line changes.
In particular this is not a passage to a subsequence, even for real K.
Keep the whole original compact family to avoid inferring compactness
from a mere inclusion. -/
noncomputable section
namespace Helmholtz.Main
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple.Diff.Regularization (differentiableMedia)
open Helmholtz.Critical Helmholtz.Critical.WFC0
open Helmholtz.Instability (detection_below_window)
open OpticalAudit
set_option maxHeartbeats 3600000

def PhysicalInstability (ε : ℝ) (F : Forward) :=
  ∃ (S : Set Medium) (x : ℝ → Pair ε) (N k : ℝ → ℝ) (a b d : ℝ),
    actual.free ∈ S ∧ (∀ n ∈ S, OpticalAudit.Regular ε n) ∧
    (∀ K, (x K).val.1 ∈ S ∧ (x K).val.2 ∈ S ∧
      JacobiSegment (x K).val.1 ∧ JacobiSegment (x K).val.2) ∧
    IsCompact (actual.contrast '' S) ∧
    Tendsto (fun K => actual.contrast (x K).val.1) atTop (𝓝 0) ∧
    Tendsto (fun K => actual.contrast (x K).val.2) atTop (𝓝 0) ∧
    (∀ p : ℝ, 0 < p → Tendsto (fun K : ℝ => K^p * gap (x K)) atTop atTop) ∧
    Tendsto N atTop atTop ∧ Tendsto (fun K => Real.log (N K) / Real.log K) atTop (𝓝 0) ∧
    0 < a ∧ a < b ∧ 0 < d ∧ Tendsto k atTop atTop ∧
    (∀ β : ℝ, 0 < β → ∀ᶠ K in atTop, b*N K < K^β) ∧
    (∀ p θ β C : ℝ, 0 < p → 0 < θ → 0 < β → β < 1 → 0 ≤ C →
      ∀ᶠ K : ℝ in atTop, ∀ I : Set ℝ, I.Nonempty → I ⊆ Icc (K^β) K →
        ∀ G : Forward, ForwardProblem S G →
          C * (maximum (err G (x K)) I ^ θ + K^(-p)) < gap (x K)) ∧
    ForwardProblem S F ∧
    ∀ G : Forward, ForwardProblem S G →
      (∀ D β : ℝ, 0 < D → 0 < β → β < 1 →
        Tendsto (fun K : ℝ => K^D * maximum (err G (x K)) (Icc (K^β) K)) atTop (𝓝 0)) ∧
      (∀ K, 0 < N K ∧ 0 < gap (x K) ∧ k K ∈ Icc (a*N K) (b*N K) ∧
        maximum (err G (x K)) (Icc (a*N K) (b*N K)) = err G (x K) (k K) ∧
        d * Real.sqrt (N K) * gap (x K) ≤ err G (x K) (k K))

theorem Paper.all_scales {F : Forward} {H : Radial.Profile} {ε : ℝ} (P : Paper F)
    (c : ClassicalFacts H) (o : CoreOptics) (he : 0 < ε) :
    PhysicalInstability ε F := by
  obtain ⟨x,N,h₀,hr,hs,hc,h₁,h₂,ht,_,a,b,d,ha,hab,hd,hl⟩ := (P.critical ε he).1
  have hf : ForwardProblem {n | small actual ε n} F := by
    intro n hn
    have h : ContDiff ℝ ∞ n.n := hn.1
    exact P.physical n (show n ∈ differentiableMedia from contDiff_infty.mp h 1)
  obtain ⟨k,hk,_,hdet⟩ := select_detector c hf ht ha hab hl
  have hpos : ∀ᶠ K : ℝ in atTop, 0 < gap (x K) := by
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (ht.1 1 one_pos).eventually (eventually_gt_atTop 0)] with K hK h
    change 0 < K^(1:ℝ) * gap (x K) at h
    exact pos_of_mul_pos_right h (Real.rpow_nonneg hK.le _)
  obtain ⟨L,hL⟩ := eventually_atTop.1
    ((ht.2.2.1.eventually (eventually_gt_atTop 0)).and (hpos.and hdet))
  let ρ : ℝ → ℝ := fun K => max K L
  have eq : ∀ᶠ K in atTop, ρ K = K :=
    (eventually_ge_atTop L).mono fun _ h => max_eq_left h
  refine ⟨family x,x ∘ ρ,N ∘ ρ,k ∘ ρ,a,b,d,h₀,
    fun n hn => OpticalAudit.regular o (hr n hn).1 (hr n hn).2,?_,hc,
    h₁.congr' ?_,h₂.congr' ?_,?_,ht.2.2.1.congr' ?_,ht.2.2.2.1.congr' ?_,
    ha,hab,hd,hk.congr' ?_,?_,?_,fun n hn => hf n (hr n hn).1,?_⟩
  · intro K
    obtain ⟨hA,hB,hC,hD⟩ := hs (ρ K)
    exact ⟨hA,hB,jacobi (hr _ hA).1.1 hC,jacobi (hr _ hB).1.1 hD⟩
  · filter_upwards [eq] with K hK
    simp only [Function.comp_apply,hK]
  · filter_upwards [eq] with K hK
    simp only [Function.comp_apply,hK]
  · intro p hp
    refine (ht.1 p hp).congr' ?_
    filter_upwards [eq] with K hK
    simp only [Function.comp_apply,hK]
  · filter_upwards [eq] with K hK
    simp only [Function.comp_apply,hK]
  · filter_upwards [eq] with K hK
    simp only [Function.comp_apply,hK]
  · filter_upwards [eq] with K hK
    simp only [Function.comp_apply,hK]
  · intro β hb
    filter_upwards [eq,detection_below_window (b:=b) ht hb] with K hK h
    simpa only [Function.comp_apply,hK] using h
  · intro p θ β C hp ht' hb hu hC
    filter_upwards [eq,P.obstruction he ht p θ β C hp ht' hb hu hC] with K hK h
    simpa only [Function.comp_apply,hK] using h
  intro G g
  constructor
  · intro D β hD hb hu
    refine (ht.2.1 D β hD hb hu).congr' ?_
    filter_upwards [eq,eventually_gt_atTop (0:ℝ)] with K hK hK'
    simp only [Function.comp_apply,hK]
    exact congrArg (fun z : ℝ => K^D*z)
      (P.family_maximum he x g K (K^β) K (Real.rpow_pos_of_pos hK' β))
  intro K
  obtain ⟨hN,hgap,hm,hmx,hlo⟩ := hL (ρ K) (le_max_right _ _)
  have hfirst := mul_pos ha hN
  have heq := P.family_error he x g (ρ K) (k (ρ K)) (hfirst.trans_le hm.1)
  exact ⟨hN,hgap,hm,(P.family_maximum he x g (ρ K) (a*N (ρ K)) (b*N (ρ K)) hfirst).symm.trans
    (hmx.trans heq),hlo.trans_eq heq⟩

#print axioms Paper.all_scales
end Helmholtz.Main
end
