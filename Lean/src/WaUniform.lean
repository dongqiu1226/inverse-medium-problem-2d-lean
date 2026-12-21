import WaFailure

/-! Lemma 2.2, first estimate. The constants are chosen simultaneously over
the family and all frequencies above the lower cutoff. The compact set of
limits may be larger than the family where the estimate is required. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)

theorem uniform_resolvent {A Z : Set Coef} {R : Coef → ℝ → Resolvent}
    {P : Coef → Resolvent} {G : ℝ → Resolvent} {S a k₀ : ℝ}
    (hG : ClassicalGreen) (hd : DiskUnique) (hg : FreeCut S G)
    (ha : 0 < a) (hk₀ : 0 < k₀) (hA : ∀ n ∈ A, Eligible a n)
    (hZ : ∀ m ∈ Z, Eligible a m ∧ LocalThree m) (hc : LimitCompact A Z)
    (hP : HasContrast (A ∪ Z) P) (hpoint : PointwiseSolvable S Z)
    (hR : ∀ n ∈ A, ∀ k : ℝ, k₀ ≤ k → Canonical (R n k) n k S) :
    ∃ C : ℝ, 0 ≤ C ∧ ResolventBound A R k₀ C := by
  by_contra h
  obtain ⟨n,k,hn,hk,hbad⟩ := failures hk₀ h
  obtain ⟨φ,hφ,m,hm,ht⟩ := hc n hn
  obtain ⟨he,hp⟩ := hZ m hm
  let T := fun i ↦ R (n i) (k i)
  have he₁ : ∀ i, Eligible a (n i) := fun i ↦ hA _ (hn i)
  have hr : ∀ i, Canonical (T i) (n i) (k i) S := fun i ↦ hR _ (hn i) _ (hk i)
  obtain ⟨K,hK⟩ := failure_window (T:=T ∘ φ) (k:=k ∘ φ) hG ha he hp hφ
    (fun i ↦ he₁ (φ i)) (fun i ↦ hk (φ i)) (fun i ↦ hr (φ i)) ht
    (fun i ↦ hbad (φ i))
  obtain ⟨l,hl,σ,hσ,hs⟩ := isCompact_Icc.tendsto_subseq' (x:=k ∘ φ) hK.frequently
  let τ := φ ∘ σ
  have hτ : StrictMono τ := hφ.comp hσ
  have hl' := hk₀.trans_le hl.1
  obtain ⟨R₀,hR₀⟩ := hpoint m hm l hl'
  have hP₀ := hP m (mem_union_right _ hm)
  have hP' : ∀ i, Contrast (n (τ i)) 1 (P (n (τ i))) :=
    fun i ↦ hP _ (mem_union_left _ (hn (τ i)))
  obtain ⟨C,hC,hb⟩ := low_along (k:=k ∘ τ) (R:=T ∘ τ) (n:=n ∘ τ)
    (P:=P ∘ n ∘ τ) hd hg ha he hP₀ hl' hR₀
    (fun i ↦ he₁ (τ i)) hP' (fun i ↦ hk₀.trans_le (hk (τ i)))
    (fun i ↦ hr (τ i)) (ht.subseq hσ) hs
  obtain ⟨i,h₁,h₂,h₃⟩ := (hb.and ((hσ.tendsto_atTop.eventually hK).and
    (subsequence_large hτ (K*C)))).exists
  have h₄ : k (τ i)*‖T (τ i)‖ ≤ K*C :=
    mul_le_mul h₂.2 h₁ (norm_nonneg _) (hk₀.le.trans (hl.1.trans hl.2))
  exact (not_lt_of_ge h₄) (h₃.trans (hbad (τ i)))

#print axioms uniform_resolvent
end Helmholtz.WaveWindow.Control
end
