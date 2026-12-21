import CnRepresentative
import CnPhysicalRows
import CnEntireInput

/-!
Paper Lemma 3.2, lines 625–660. Use the exact angular normalization and
physical fields measured in Sections 2 and 3. Allow an arbitrary H²
representative at each positive frequency. All changes of representative
are made on open disks. No boundary condition is imposed. Constants are
uniform in the incident datum, coefficient, frequencies and cutoff.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent


open Helmholtz.Radial.SignedGraf (Recurrence)

theorem lemma_3_2_intrinsic {H : Profile} (h : Nicholson H) (d : Relations H)
    (hr : Recurrence H) (hg : GrafFormula H) (hG : FreeGreen H) (hP : Herglotz)
    (hp : PoissonInterior) (hl : Lippmann H) (hc : DirectLocal)
    (hex : DiskExtension) (hpl : L1Plancherel) (hi : PlaneInversion)
    {K₀ α B C D : ℝ} (hα : 0 < α) (hα' : α < 1) (hK₀ : 0 < K₀)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {A : Set Medium} {R : Medium → ℝ → Resolvent}
    (hA : ∀ n ∈ A, OriginalMedium n) (hb : ∀ n ∈ A, ∀ x, |n x-1| ≤ B)
    (hR : ∀ n ∈ A, ∀ k : ℝ, 0 < k → cutResolvent (R n k) n k 7 7)
    (hcut : ResolventBound A R (α*K₀) C) :
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧ ∀ K : ℝ, K₀ ≤ K → ∀ N : ℕ, 1 ≤ N →
      16*K ≤ (N:ℝ) → ∀ k ∈ Icc (α*K) K, ∀ n ∈ A, ∀ F : Forward, ∀ U : TotalField,
      Physical F n k U → ∀ Y : ℝ, 0 ≤ Y → ∀ u : Field,
      WeakTwo 6 u (D*(1+k)^3*Y) → LocalEquation 6 n (k:ℂ) u →
      ∃ g : CircleL2, ‖g‖ ≤ L*Real.exp (L*penalty K N)*Y ∧
        WeakTwo (17/16) (u-synthesisValue U g) (L*Real.exp (-c*(N:ℝ))*Y) := by
  have ha := mul_pos hα hK₀
  obtain ⟨L,c,hL,hc',he⟩ := lemma_3_2 h d hr hg hG hP hp hα hα' hK₀ hB hC hD hA hb
    (fun n hn k hk ↦ small_resolvent (hR n hn k (ha.trans_le hk))) hcut
  refine ⟨L,c,hL,hc',?_⟩
  intro K hK N hN hN' k hk n hn F U hu Y hY u hw hq
  have hk' : 0 < k := (mul_pos hα (hK₀.trans_le hK)).trans_le hk.1
  have ht := physical_rows h d hl hG hP hc hk' (hA _ hn) hu
  obtain ⟨v,hv,heq⟩ := weak_slice_rep hex hpl hi hw hq
  obtain ⟨g,hg₁,hg₂⟩ := he K hK N hN hN' k hk n hn U ht Y hY v hv
  exact ⟨g,hg₁,hg₂.weak.change (heq.symm.error (by norm_num) _)⟩

theorem EntireFamily.arbitrary_slice {n : Medium} {z : Field} {D T : ℝ} {U : ℂ → Field}
    (h : EntireFamily n z D T U) {k : ℝ} (hk : 0 < k)
    {u : Field} (he : SameDisk 6 (U k) u) :
    WeakTwo 6 u (D*(1+k)^3*diskNorm 7 z) ∧ LocalEquation 6 n (k:ℂ) u := by
  have hs := h.slice hk
  exact ⟨hs.1.weak.change he,hs.2.change he⟩

#print axioms lemma_3_2_intrinsic
#print axioms EntireFamily.arbitrary_slice

end Helmholtz.Direct.Comparison
end
