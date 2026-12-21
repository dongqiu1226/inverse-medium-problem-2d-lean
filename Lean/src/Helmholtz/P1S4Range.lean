import Helmholtz.P1S4Joint

/-! Lemma 4.4, C. Uniform estimates for the joint symbol and its
momentum derivatives on a compact set of coefficient values.
The bounds extend to all position and momentum pairs by locality. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.ShortSymbol
open Helmholtz.P1S4Regular Helmholtz.P1S4Momentum
open scoped ContDiff
namespace Helmholtz.P1S4Joint

variable {F : Space → ℝ} {p : Space} {K : Set (Plane × Plane)}

theorem outside (j : ℕ) (hK : IsCompact K)
    (hF : ∀ q : Space, (q.1.2,q.2) ∉ K → F q = 0) (hp : (p.1.2,p.2) ∉ K) :
    moment j F p = 0 ∧ fderiv ℝ (moment j F) p = 0 := by
  have h : ∀ᶠ q in 𝓝 p, (q.1.2,q.2) ∉ K :=
    ((continuous_fst.snd.prodMk continuous_snd).continuousAt).preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds hp)
  have he : moment j F =ᶠ[𝓝 p] 0 := by
    filter_upwards [h] with q hq
    have hl : (fun ξ => F (q.1,ξ)) =ᶠ[𝓝 q.2] (fun _ => 0) := by
      have hv : ∀ᶠ ξ in 𝓝 q.2, (q.1.2,ξ) ∉ K :=
        ((continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds
          (hK.isClosed.isOpen_compl.mem_nhds hq)
      exact hv.mono fun ξ hξ => hF (q.1,ξ) hξ
    simpa only [moment,iteratedFDeriv_fun_zero,Pi.zero_apply]
      using (hl.iteratedFDeriv ℝ j).eq_of_nhds
  exact ⟨he.eq_of_nhds,by rw [he.fderiv_eq]; simp⟩

def group (q : (ℝ × ℝ) × (Plane × Plane)) : Space :=
  ((q.1,q.2.1),q.2.2)

theorem uniform {B : Set (ℝ × ℝ)} (hB : IsCompact B)
    (hpos : ∀ u ∈ B, 0 < u.1 ∧ 0 < u.2)
    (hK : IsCompact K) (hF : ∀ q : Space, (q.1.2,q.2) ∉ K → F q = 0)
    (h : ∀ q ∈ positive, ContDiffAt ℝ ∞ F q) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Space, p.1.1 ∈ B →
      ‖moment j F p‖ ≤ C ∧ ‖fderiv ℝ (moment j F) p‖ ≤ C := by
  have hg : Continuous group := by unfold group; fun_prop
  let S := group '' (B ×ˢ K)
  have hs : IsCompact S := (hB.prod hK).image hg
  have hdiff : ∀ p ∈ S, ContDiffAt ℝ ∞ (moment j F) p := by
    rintro _ ⟨q,hq,rfl⟩
    exact smooth_moment (h (group q) (hpos q.1 hq.1)) j
  have hc : ContinuousOn (moment j F) S :=
    fun p hp => (hdiff p hp).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ (moment j F)) S :=
    fun p hp => ((hdiff p hp).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn (f := fderiv ℝ (moment j F)) hd
  let M := max (max C D) 1
  have hm : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨M,hm,?_⟩
  intro p hp
  by_cases hk : (p.1.2,p.2) ∈ K
  · have hq : p ∈ S := ⟨(p.1.1,(p.1.2,p.2)),⟨hp,hk⟩,rfl⟩
    exact ⟨(hC _ hq).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hD _ hq).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · obtain ⟨h₁,h₂⟩ := outside j hK hF (p := p) hk
    rw [h₁,h₂,norm_zero,ContinuousLinearMap.opNorm_zero]
    exact ⟨hm.le,hm.le⟩

#print axioms outside
#print axioms uniform
end Helmholtz.P1S4Joint
end
