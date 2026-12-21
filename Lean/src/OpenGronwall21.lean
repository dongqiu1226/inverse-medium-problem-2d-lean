import FlowTube21

/-! An initial value estimate for arcs differentiable only at interior
times. The inequality is assumed only before the first exit. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp} {p : Transfer ν M a D f}
    {S : SphereChart (Waves ν)} {Q B : Family (Waves ν)}
set_option maxHeartbeats 2000000


theorem before_exit {T L r : ℝ} (hT : 0 < T) (hL : 0 ≤ L) (hr : 0 < r)
    {y v : ℝ → PhasePt} (hc : ContinuousOn y (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt y (v s) s)
    (hb : ∀ s ∈ Ioo 0 T, ‖y s‖ < r → ‖v s‖ ≤ L * ‖y s‖)
    (h0 : ‖y 0‖ < r / Real.exp (L*T)) : ∀ s ∈ Icc 0 T, ‖y s‖ < r := by
  have init : ‖y 0‖ < r := h0.trans_le (div_le_self hr.le
    (Real.one_le_exp (mul_nonneg hL hT.le)))
  intro s hs
  by_contra! he
  let bad := Icc 0 T ∩ (fun t => ‖y t‖) ⁻¹' Ici r
  have compact : IsCompact bad :=
    hc.norm.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc r
  obtain ⟨b,⟨hbt,hbr⟩,hle⟩ := compact.exists_isLeast (show bad.Nonempty from ⟨s,hs,he⟩)
  change r ≤ ‖y b‖ at hbr
  have hbp : 0 < b := lt_of_le_of_ne hbt.1 (fun h => init.not_ge (h.symm ▸ hbr))
  have hne : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖y t‖ < r / Real.exp (L*T) := by
    have ht : ContinuousWithinAt (fun t => ‖y t‖) (Ioi 0) 0 :=
      (hc.norm 0 ⟨le_rfl,hT.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT hT)
    exact ht.eventually (gt_mem_nhds h0)
  obtain ⟨a,ha,hap,hab⟩ := (hne.and (Ioo_mem_nhdsGT hbp)).exists
  have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc hap.le hbt.2
  have ins (t) (ht : t ∈ Ico a b) : t ∈ Ioo 0 T :=
    ⟨hap.trans_le ht.1,ht.2.trans_le hbt.2⟩
  have small (t) (ht : t ∈ Ico a b) : ‖y t‖ < r := by
    by_contra! hh
    exact ht.2.not_ge (hle ⟨Ioo_subset_Icc_self (ins t ht),hh⟩)
  have bound := norm_le_gronwallBound_of_norm_deriv_right_le (f:=y) (f':=v)
    (δ:=‖y a‖) (K:=L) (ε:=0) (hc.mono sub)
    (fun t ht => (hd t (ins t ht)).hasDerivWithinAt) le_rfl
    (fun t ht => by simpa using hb t (ins t ht) (small t ht)) b ⟨hab.le,le_rfl⟩
  rw [gronwallBound_ε0] at bound
  have hexp : Real.exp (L*(b-a)) ≤ Real.exp (L*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hbt.2]) hL)
  exact ((lt_div_iff₀ (Real.exp_pos _)).mp ha).not_ge
    (hbr.trans (bound.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))))

#print axioms before_exit
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
