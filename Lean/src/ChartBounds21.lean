import ChartModel21
import WaveMetric21
import SpectralRule21

/-! Uniform positive energy windows and two-sided degree weights for
the concrete chart calculus. The window is independent of both
multiplier parameters and of the selected representative sequence. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp} {p : Transfer ν M a D f}
    {S : SphereChart (Waves ν)} {Q : Family (Waves ν)}
set_option maxHeartbeats 2000000

theorem live_compact (hq : (calculus A p S k).admissible Q) :
    IsCompact ((calculus A p S k).support Q) := by
  obtain ⟨_,s,φ,K,hs,hr⟩ := hq
  exact hs.2.2.2.1.of_isClosed_subset (germ_open A p S k Q 0).isClosed_compl
    (carrier A p S k hs hr)

theorem energy_window (hq : (calculus A p S k).admissible Q) :
    ∃ b B : ℝ, 0 < b ∧ b < B ∧
      ∀ x ∈ (calculus A p S k).support Q, chartEnergy f x ∈ Ioo b B := by
  obtain ⟨C,hC⟩ := (live_compact hq).exists_bound_of_continuousOn
    (radial_cont p.bg).continuousOn
  have ha := p.round.positive
  refine ⟨(1/2)/a,(|C|+1)/a,by positivity, (div_lt_div_of_pos_right ?_ ha),?_⟩
  · linarith [abs_nonneg C]
  intro x hx
  have ht := confined A p S k Q hq hx
  rw [chart_energy p.bg p.round ht.1]
  refine ⟨(div_lt_div_of_pos_right ht.2 ha),div_lt_div_of_pos_right ?_ ha⟩
  have hb := hC x hx
  rw [Real.norm_eq_abs] at hb
  linarith [le_abs_self (radialNorm M x),le_abs_self C]

theorem box_jets {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      ∀ z : ℝ, 0 < z → ContDiffAt ℝ ∞ g (u,v,z))
    {b B : ℝ} (hb : 0 < b) (j : ℕ) :
    ∃ C : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc b B,
      ‖iteratedFDeriv ℝ j g (u,v,z)‖ ≤ C := by
  let K := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc b B)
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc : ContinuousOn (iteratedFDeriv ℝ j g) K := by
    rintro ⟨u,v,z⟩ h
    exact ((hg u h.1 v h.2.1 z (hb.trans_le h.2.2.1)).continuousAt_iteratedFDeriv (k:=j)
      (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)).continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨C,fun u hu v hv z hz => hC (u,v,z) ⟨hu,hv,hz⟩⟩

theorem multiplier_window (hq : (calculus A p S k).admissible Q)
    {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      ∀ z : ℝ, 0 < z → ContDiffAt ℝ ∞ g (u,v,z)) :
    ∃ b B : ℝ, 0 < b ∧ b < B ∧
      (∀ x ∈ (calculus A p S k).support Q, chartEnergy f x ∈ Ioo b B) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
        ∀ z ∈ Icc b B, ‖iteratedFDeriv ℝ j g (u,v,z)‖ ≤ C := by
  obtain ⟨b,B,hb,hB,hw⟩ := energy_window hq
  exact ⟨b,B,hb,hB,hw,fun j => box_jets hg hb j⟩

theorem smoothing_from_graphs (R : Family (Waves ν)) (hn : Negligible (scale k) R)
    (hg : ∀ l d : ℕ, ∃ C : ℝ, ∀ n, ∀ i j : ℕ, ∀ x ∈ S.D i, ∀ y ∈ S.D j,
      ((1+(i:ℝ))*(1+(j:ℝ)))^l * ‖inner ℂ (R n x) y‖ ≤
        C * scale k n ^ d * ‖x‖ * ‖y‖) : SmoothingError S k R := by
  refine ⟨hn,?_⟩
  intro l d
  obtain ⟨C,hC⟩ := hg l d
  refine ⟨C,?_⟩
  intro n i j x hx y hy
  apply le_trans _ (hC n i j x hx y hy)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) j)]

#print axioms multiplier_window
#print axioms smoothing_from_graphs
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end

