import CnChartSpeed

/-!
Appendix A. Verify all time and periodicity hypotheses for the inverse-curvature energy argument on actual moving strips. Neither an L² potential estimate nor its uniformity is input here.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


variable {m : Fn} {I : Set ℝ} {Y : Family} {P : ℝ → ℝ}
variable {ρ D t u L : ℝ} {a k K : Scalar}

theorem extra_from_motion (hs : ContDiff ℝ ∞ m) (hc : Coefficient m D)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (hi : Icc 0 L ⊆ I)
    (ha : AngleStrip m ρ P (coordinates P Y) L a k K) : Extra P a k L := by
  have hv (s : ℝ) (hs' : s ∈ Icc 0 L) : ContDiffAt ℝ ∞ (width P) s :=
    contDiffAt_const.mul (g.smooth _ (hi hs'))
  have he (s : ℝ) (hs' : s ∈ Ioo 0 L) :
      a s = slip m P Y s ∧ k s = curvature m P Y s ∧ K s = ambient m Y s := by
    have hm := hi (Ioo_subset_Icc_self hs')
    exact recover_fields hc h g hm (mem_of_superset (Icc_mem_nhds hs'.1 hs'.2) hi)
      ha ⟨hs'.1,hs'.2.le⟩
  refine ⟨fun s hs' ↦ (hv s hs').continuousAt.continuousWithinAt,?_,?_,?_⟩
  · intro s hs'
    have hh : ContDiffAt ℝ 0 (fderiv ℝ (width P)) s :=
      (hv _ (Ioo_subset_Icc_self hs')).fderiv_right (by norm_num)
    have ho : ContinuousAt (fun _ : ℝ ↦ (1:ℝ)) s := continuousAt_const
    exact (hh.continuousAt.clm_apply ho).continuousWithinAt
  · intro z hz
    have hu : ∀ᶠ w : Axes in 𝓝 z, w.1 ∈ Ioo 0 L :=
      (continuous_fst.continuousAt (x := z)).preimage_mem_nhds
        (Ioo_mem_nhds hz.1.1 hz.1.2)
    have hf : smoothNear (curvature m P Y) z :=
      hu.mono (fun w hw ↦ (speeds_smooth hs hc h g (hi (Ioo_subset_Icc_self hw)) w.2).2)
    have hg : unpair k =ᶠ[𝓝 z] unpair (curvature m P Y) :=
      hu.mono (fun w hw ↦ congrFun (he _ hw).2.1 w.2)
    exact (near_partial (t := z.1) (u := z.2) (hf.transfer hg)).1.here.continuousAt.continuousWithinAt
  · intro s hs'
    rw [(he s hs').1]
    exact slip_period h g (hi (Ioo_subset_Icc_self hs'))
      (mem_of_superset (Icc_mem_nhds hs'.1 hs'.2) hi)

theorem measured_ambient {n f : Fn} {C A r : ℝ} {N : ℕ}
    (hμ : Mollified n A (r^3) f) (hlog : logWeight m = f)
    (hs : ContDiff ℝ ∞ m) (hc : Coefficient m D) (hm : Bounds m C)
    (hf : flatOutside m ρ) (hρ : 0 < ρ) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (hi : Icc 0 L ⊆ I)
    (hY : Y 0 = circle ρ) (hP : P 0 = π*ρ)
    (ha : AngleStrip m ρ P (coordinates P Y) L a k K)
    (hN : variationCap C ρ ≤ 2^N/2)
    (ht : t ∈ Ioo 0 L) (hp : P t ≤ π*ρ) :
    mass (width P t) (K t) ≤ (2^N*(2*C^3)*A)*r^6 := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨_,h₁,h₂⟩ := recover_fields hc h g (hi ht')
    (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hi) ha ⟨ht.1,ht.2.le⟩
  have hk := strip_positive ha hc hf hρ ht'
  rw [h₁] at hk
  rw [h₂]
  exact trace_gaussian hμ hlog hs hc hm hf hρ h g ht.1.le
    ((Icc_subset_Icc_right ht.2.le).trans hi) hY hP hp hk hN

#print axioms extra_from_motion
#print axioms measured_ambient

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
