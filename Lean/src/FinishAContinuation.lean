import FinishADirect

/-! §3. Use one actual cutoff operator for all frequencies. The
holomorphic jet lift and the approximation of an arbitrary allowed
real slice survive independently of the final low-frequency estimate. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Direct.Comparison Helmholtz.Direct.Interpolation
open Helmholtz.Paper.SmoothRows (cutResolvent)
open Helmholtz.HourD Helmholtz.WFA2
namespace Helmholtz.Main.SectionThree

variable {H : Profile} {S : Set Data.Medium} {K₀ α : ℝ}

def Approximation (A : Set Medium) (α K₀ D T : ℝ) :=
  ∃ L c : ℝ, 0 < L ∧ 0 < c ∧ ∀ K : ℝ, K₀ ≤ K → ∀ N : ℕ, 1 ≤ N →
    16*K ≤ (N:ℝ) → ∀ k ∈ Icc (α*K) K, ∀ n ∈ A, ∀ F : Forward, ∀ U : TotalField,
    Physical F n k U → ∀ (z : Direct.Comparison.Field) (V : ℂ → Direct.Comparison.Field), EntireFamily n z D T V →
    ∃ g : CircleL2, ‖g‖ ≤ L*Real.exp (L*penalty K N)*diskNorm 7 z ∧
      WeakTwo (17/16) (V k-synthesisValue U g) (L*Real.exp (-c*(N:ℝ))*diskNorm 7 z)

def Band (A : Set Medium) (α K₀ : ℝ) :=
    (∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧ ∀ F : Forward, PhysicalMap A F →
    ∀ K : ℝ, K₀ ≤ K → ∀ N : ℕ, C₀*K ≤ (N:ℝ) → ∀ n ∈ A, ∀ m ∈ A,
      X n m (1/2) (c*N) ≤ C*(Real.exp (C*penalty K N)*deltaE F n m α K +
        Real.exp (-c*(N:ℝ))*negative n m)) ∧
    ∃ J C c c' : ℝ, 1 < J ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧
    ∀ F : Forward, PhysicalMap A F → ∀ K : ℝ, K₀ ≤ K →
    ∀ n ∈ A, ∀ m ∈ A, ∀ δ : ℝ, 0 < δ → deltaE F n m α K ≤ δ →
      J*K ≤ Q K (logError δ) →
      X n m (1/2) (2*c*Q K (logError δ)) ≤ C*Real.exp (-c'*Q K (logError δ))

theorem estimates (c : ClassicalFacts H) (hj : BesselNormalization H) (g : Geometry S)
    (hα : 0 < α) (hu : α < 1) (hK₀ : 0 < K₀) :
    (∃ D T, 0 < D ∧ 0 < T ∧ FullLift (media S) D T ∧
      Approximation (media S) α K₀ D T) ∧ Band (media S) α K₀ := by
  obtain ⟨R,_,hbound⟩ := SectionTwo.cuts c hj g (by norm_num : (3:ℝ)/2 < 8)
  obtain ⟨a,B,Z,ha,hB,hS,_,_⟩ := g
  have hA : ∀ n ∈ media S, OriginalMedium n := by
    rintro _ ⟨n,hn,rfl⟩
    exact original (hS n hn).1
  have hlo : ∀ n ∈ media S, ∀ x, a ≤ n x := by
    rintro _ ⟨n,hn,rfl⟩
    exact (hS n hn).2.1
  have hb : ∀ n ∈ media S, ∀ x, |n x-1| ≤ B := by
    rintro _ ⟨n,hn,rfl⟩
    exact (hS n hn).2.2
  have hhi (n) (hn : n ∈ media S) (x) : n x ≤ B+1 := by
    linarith [(le_abs_self _).trans (hb n hn x)]
  have hR (n) (hn : n ∈ media S) (k : ℝ) (hk : 0 < k) :
      cutResolvent (R.R n k) n k 7 7 := by
    obtain ⟨_,ht⟩ := hbound k hk
    exact ht.restriction n hn k le_rfl 7 7 (by norm_num) (by norm_num)
  have hcut (r : ℝ) (hr : 0 < r) : ∃ M : ℝ, 0 ≤ M ∧ ResolventBound (media S) R.R r M := by
    obtain ⟨M,ht⟩ := hbound r hr
    exact ⟨M,ht.nonneg,ht.resolvent⟩
  obtain ⟨D,T,hD,hT,he,hfull⟩ := entire_from_tests c.poisson distribution_unique
    c.extension ha (show 0 < B+1 by linarith) hA hlo hhi hR hcut
  refine ⟨⟨D,T,hD,hT,hfull,?_⟩,?_,?_⟩
  · obtain ⟨M,hM,hq⟩ := hcut _ (mul_pos hα hK₀)
    obtain ⟨L,w,hL,hw,ht⟩ := lemma_3_2_intrinsic c.nicholson c.relations c.recurrence
      c.graf c.green herglotz c.poisson.continuous_data c.lippmann c.localSource
      c.extension l1_plancherel plane_inversion hα hu hK₀ hB hM hD.le hA hb hR hq
    refine ⟨L,w,hL,hw,?_⟩
    intro K hK N hN hN' k hk n hn F U hU z V hV
    have hs := hV.slice ((mul_pos hα (hK₀.trans_le hK)).trans_le hk.1)
    exact ht K hK N hN hN' k hk n hn F U hU _ (disk_nonneg 7 z) (V k) hs.1.weak hs.2
  · exact proposition_3_3 c.nicholson c.relations c.recurrence c.graf c.green herglotz
      c.poisson c.lippmann c.localSource c.hankel c.exterior circle_parseval root_division
      disk_maximum c.continuity c.extension l1_plancherel plane_inversion plane_plancherel
      c.algebra hα hu hK₀ hB hA hb hR hcut hD hT he
  · exact corollary_3_1 c.nicholson c.relations c.recurrence c.graf c.green herglotz
      c.poisson c.lippmann c.localSource c.hankel c.exterior circle_parseval root_division
      disk_maximum c.continuity c.extension l1_plancherel plane_inversion plane_plancherel
      c.algebra hα hu hK₀ hB hA hb hR hcut hD hT he

#print axioms estimates
end Helmholtz.Main.SectionThree
end
