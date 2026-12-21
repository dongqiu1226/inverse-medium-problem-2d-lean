import FinishConsequences

/-! The two critical statements with genuine maxima on the intervals in
main.tex, lines 298 to 347. No continuity of the choice of medium in K
or of the maximizing frequency in K is needed. -/
noncomputable section
namespace Helmholtz.Main.WindowAudit
open Set Filter OpticalAudit
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Critical Helmholtz.Critical.WFC0
set_option maxHeartbeats 3400000

variable {H : Radial.Profile} {ε p θ : ℝ} {F : Forward}

/-- The supremum is a nonnegative value attained by the actual error. -/
def genuine (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  0 ≤ maximum f I ∧ IsGreatest (f '' I) (maximum f I)

theorem compact_peak (c : ClassicalFacts H)
    (h : ForwardProblem {n | small actual ε n} F) (q : Pair ε)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    genuine (err F q) (Icc a b) := by
  obtain ⟨t,ht,e⟩ := attains c h q ha hab
  have bounded : BddAbove (err F q '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn
      ((err_at_positive c h q).mono (fun _ hx => ha.trans_le hx.1))).bddAbove
  refine ⟨?_,⟨⟨t,ht,e.symm⟩,?_⟩⟩
  · rw [e]
    exact norm_nonneg _
  · intro z hz
    exact le_csSup bounded hz

theorem regular_map (s : SectionOne F) :
    ForwardProblem {n | small actual ε n} F := by
  intro n hn
  have hs : ContDiff ℝ ∞ n.n := hn.1
  exact s.results.physical n (contDiff_infty.mp hs 1)

theorem high_peak (c : ClassicalFacts H) (s : SectionOne F)
    (q : Pair ε) {K β : ℝ} (hk : 1 ≤ K) (hb : β < 1) :
    genuine (err F q) (Icc (K^β) K) := by
  have hp : 0 < K := zero_lt_one.trans_le hk
  have hr : K^β ≤ K := (Real.rpow_le_rpow_of_exponent_le hk hb.le).trans_eq (Real.rpow_one K)
  exact compact_peak c (regular_map s) q (Real.rpow_pos_of_pos hp β) hr

def critical (ε : ℝ) (F : Forward) : Prop :=
  ∃ (S : Set Medium) (x : ℝ → Pair ε) (N k : ℝ → ℝ) (a b d : ℝ),
    actual.free ∈ S ∧ (∀ n ∈ S, Regular ε n) ∧
    (∀ K, (x K).val.1 ∈ S ∧ (x K).val.2 ∈ S ∧
      JacobiSegment (x K).val.1 ∧ JacobiSegment (x K).val.2) ∧
    IsCompact (actual.contrast '' S) ∧
    Tendsto (fun K => actual.contrast (x K).val.1) atTop (𝓝 0) ∧
    Tendsto (fun K => actual.contrast (x K).val.2) atTop (𝓝 0) ∧
    (∀ p : ℝ, 0 < p → Tendsto (fun K : ℝ => K^p * gap (x K)) atTop atTop) ∧
    (∀ D β : ℝ, 0 < D → 0 < β → β < 1 →
      Tendsto (fun K : ℝ => K^D * maximum (err F (x K)) (Icc (K^β) K)) atTop (𝓝 0)) ∧
    (∀ K β : ℝ, 1 ≤ K → 0 < β → β < 1 → genuine (err F (x K)) (Icc (K^β) K)) ∧
    Tendsto N atTop atTop ∧ Tendsto (fun K => Real.log (N K) / Real.log K) atTop (𝓝 0) ∧
    0 < a ∧ a < b ∧ 0 < d ∧
    (∀ β : ℝ, 0 < β → ∀ᶠ K in atTop, b*N K < K^β) ∧
    ∀ K, 0 < N K ∧ 0 < gap (x K) ∧ k K ∈ Icc (a*N K) (b*N K) ∧
      IsGreatest (err F (x K) '' Icc (a*N K) (b*N K)) (err F (x K) (k K)) ∧
      d * Real.sqrt (N K) * gap (x K) ≤ maximum (err F (x K)) (Icc (a*N K) (b*N K))

theorem critical_valid (c : ClassicalFacts H) (s : SectionOne F) (he : 0 < ε) :
    critical ε F := by
  obtain ⟨S,x,N,k,a,b,d,one,reg,pairs,compact,plus,minus,grow,hN,hlog,
    ha,hab,hd,_,sep,_,phys,data⟩ := s.instability ε he
  obtain ⟨high,low⟩ := data F phys
  refine ⟨S,x,N,k,a,b,d,one,reg,pairs,compact,plus,minus,grow,high,
    fun K _ hk _ hb => high_peak c s (x K) hk hb,hN,hlog,ha,hab,hd,sep,?_⟩
  intro K
  obtain ⟨hn,hgap,hk,eq,hdet⟩ := low K
  have h := compact_peak c (regular_map s) (x K) (mul_pos ha hn)
    (mul_le_mul_of_nonneg_right hab.le hn.le)
  refine ⟨hn,hgap,hk,?_,hdet.trans_eq eq.symm⟩
  exact eq ▸ h.2

def background (ε p θ : ℝ) (F : Forward) : Prop :=
  ∃ (n₀ : Medium) (x : ℝ → Pair ε), Focal ε n₀ ∧
    (∀ K, Focal ε (x K).val.1 ∧ Focal ε (x K).val.2) ∧ UniformJets x n₀ ∧
    (∀ j, Tendsto (fun K => max (cj j (x K).val.1 n₀) (cj j (x K).val.2 n₀))
      atTop (𝓝 0)) ∧
    ∀ β : ℝ, 0 < β → β < 1 →
      (∀ K : ℝ, 1 ≤ K →
        genuine (err F (x K)) (Icc (K^β) K) ∧
        0 < maximum (err F (x K)) (Icc (K^β) K) ^ θ + K^(-p)) ∧
      Tendsto (fun K : ℝ => gap (x K) /
        (maximum (err F (x K)) (Icc (K^β) K) ^ θ + K^(-p))) atTop atTop

theorem background_valid (c : ClassicalFacts H) (s : SectionOne F)
    (he : 0 < ε) (hp : 0 < p) (ht : 0 < θ) :
    background ε p θ F := by
  obtain ⟨n,x,fnn,pairs,uniform,jets,hf,diverge⟩ := s.fixed ε p θ he hp ht
  refine ⟨n,x,fnn,pairs,uniform,jets,?_⟩
  intro β hb hu
  refine ⟨?_,diverge F hf β hb hu⟩
  intro K hk
  have h := high_peak c s (x K) hk hu
  exact ⟨h,add_pos_of_nonneg_of_pos (Real.rpow_nonneg h.1 _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hk) _)⟩

#print axioms critical_valid
#print axioms background_valid
end Helmholtz.Main.WindowAudit
end
