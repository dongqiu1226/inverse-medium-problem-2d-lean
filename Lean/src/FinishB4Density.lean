import FinishB4Fifth

/-! The same contrasts carry their two Lp representatives. The
approximating sequence is independent of the selected frequencies. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Data Helmholtz.P1S5Flow
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1800000
variable {S U : Set Medium} {u v : Medium} {r : ℝ}

theorem linf_close (h : Close 4 r u.n v.n) : uniformError u v ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h.point 0).le
  have hp : ∀ᵐ x ∂(volume : Measure Plane), ‖(u.linf-v.linf) x‖ ≤ r := by
    filter_upwards [Lp.coeFn_sub u.linf v.linf,u.linf_ae,v.linf_ae] with x hx hu hv
    rw [hx,Pi.sub_apply,hu,hv,sub_sub_sub_cancel_right]
    exact (h.point x).le
  unfold uniformError
  rw [Lp.norm_def,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hp)).trans_eq
    (ENNReal.toReal_ofReal hr)

theorem l2_close (h : Close 4 r u.n v.n) : energyError u v ≤ supportCost * r :=
  (energy_le_uniform u v).trans (mul_le_mul_of_nonneg_left (linf_close h) supportCost_pos.le)

theorem dense (h : ∀ a ∈ S, ∀ t : ℝ, 0 < t → ∃ m ∈ U, Close 4 t m.n a.n) :
    Approx S U := by
  intro a ha
  let r (i : ℕ) := 1 / ((i:ℝ)+1)
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  choose u hu hc using fun i : ℕ => h a ha (r i) (by unfold r; positivity)
  refine ⟨u,hu,?_,?_,?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hp : Tendsto (fun i => supportCost * r i) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul supportCost
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => l2_close (hc i)) hp
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => linf_close (hc i)) ht
  intro η hη
  filter_upwards [ht.eventually (gt_mem_nhds hη)] with i hi
  exact (hc i).mono le_rfl hi.le

theorem Approx.subset {T V : Set Medium} (h : Approx S U) (hs : T ⊆ S) (hu : U ⊆ V) :
    Approx T V := by
  intro a ha
  obtain ⟨v,hv,h₂,hi,hc⟩ := h a (hs ha)
  exact ⟨v,fun i => hu (hv i),h₂,hi,hc⟩

#print axioms dense
end Helmholtz.Simple.Diff.Smoothing
end
