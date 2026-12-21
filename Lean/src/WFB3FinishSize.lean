import WFB3FinishTravel

/-! The second jet enters the auxiliary optical estimate with its
actual norm, which can be much smaller than the common prior. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.Concentration.P1S5Geometry (contrast_positive_order)
open Smoothing (Close)
variable {a b : Medium} {l j : ℕ} {β e r : ℝ} {u : ℕ → Medium}

def jetNorm (a : Medium) (j : ℕ) (x : Plane) :=
  ‖iteratedFDeriv ℝ j (fun y => a.n y - 1) x‖

theorem jet_le_sup (ha : a ∈ smallClass l β e) (hj : j ≤ l) (x : Plane) :
    jetNorm a j x ≤ uniformJet a.n j := by
  obtain ⟨_,_,M,_,_,_,hb,_⟩ := ha
  exact le_csSup ⟨M j,by rintro _ ⟨z,rfl⟩; exact hb j hj z⟩ (mem_range_self x)

theorem jet_change (ha : a ∈ smallClass l β e) (hb : b ∈ smallClass l β e)
    (hj : j ≤ l) (hj' : j ≤ 4) (h : Close 4 r a.n b.n) (x : Plane) :
    jetNorm a j x - jetNorm b j x ≤ r := by
  unfold jetNorm
  apply (norm_sub_norm_le _ _).trans
  by_cases hz : j = 0
  · subst j
    rw [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp,Function.comp_apply,
      Function.comp_apply,← dist_eq_norm,LinearIsometryEquiv.dist_map,dist_eq_norm,
      sub_sub_sub_cancel_right]
    exact (h.point x).le
  rw [contrast_positive_order ha.2.1 hj hz,contrast_positive_order hb.2.1 hj hz]
  exact (h j hj' x).le

theorem sup_change (ha : a ∈ smallClass l β e) (hb : b ∈ smallClass l β e)
    (hj : j ≤ l) (hj' : j ≤ 4) (h : Close 4 r a.n b.n) :
    uniformJet a.n j - uniformJet b.n j ≤ r := by
  apply sub_le_iff_le_add.mpr
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x,rfl⟩
  exact (sub_le_iff_le_add.mp (jet_change ha hb hj hj' h x)).trans
    (add_le_add le_rfl (jet_le_sup hb hj x))

theorem two_limit (hl : 2 ≤ l) (ha : a ∈ smallClass l β e)
    (hu : ∀ i, u i ∈ smallClass l β e)
    (h : ∀ r, 0 < r → ∀ᶠ i in atTop, Close 4 r (u i).n a.n) :
    Tendsto (fun i => twoSize (u i)) atTop (𝓝 (twoSize a)) := by
  have step (j : ℕ) (hj : j ≤ 2) :
      Tendsto (fun i => uniformJet (u i).n j) atTop (𝓝 (uniformJet a.n j)) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [h (r/2) (half_pos hr)] with i hi
    rw [Real.dist_eq,abs_sub_lt_iff]
    have hz := hj.trans hl
    have ht : j ≤ 4 := by omega
    exact ⟨(sup_change (hu i) ha hz ht hi).trans_lt (half_lt_self hr),
      (sup_change ha (hu i) hz ht hi.symm).trans_lt (half_lt_self hr)⟩
  simp only [twoSize,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  exact ((step 0 (by decide)).add (step 1 (by decide))).add (step 2 le_rfl)

#print axioms two_limit
end Helmholtz.Simple.Diff.Regularization
end
