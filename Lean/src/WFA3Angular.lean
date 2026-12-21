import WFA3Available
import WFA3ShortWindow

/-! Choose a large common angular patch at each nonzero momentum,
then cover the prescribed compact region by a finite subfamily. -/
noncomputable section
open Set Metric Filter Topology
open Helmholtz.Data Helmholtz.P1Path Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Coarea Helmholtz.P1S4Regular
open Helmholtz.P1S4Profile
namespace Helmholtz.WFA3

theorem direction_cont {p : Plane} (hp : p ≠ 0) : ContinuousAt dir p := by
  unfold dir
  exact (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hp)).smul continuousAt_id

theorem direction_double {p : Plane} (hp : p ≠ 0) : ‖dir p + dir p‖ = 2 := by
  have hv : ‖dir p‖ = 1 := by
    rw [dir,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  rw [← two_smul ℝ,norm_smul,hv,mul_one,Real.norm_of_nonneg (by norm_num)]

theorem angular_radius {p : Plane} (hp : p ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ ξ η : Plane, dist ξ p ≤ r → dist η p ≤ r →
      1 ≤ ‖dir ξ + dir η‖ := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (direction_cont hp) (1/2) (by norm_num)
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro ξ η hξ hη
  have ha := hd (hξ.trans_lt (half_lt_self hδ))
  have hb := hd (hη.trans_lt (half_lt_self hδ))
  have hbnd := norm_sub_norm_le (dir p + dir p) (dir ξ + dir η)
  rw [direction_double hp,← dist_eq_norm,dist_comm] at hbnd
  have htr := dist_add_add_le (dir ξ) (dir η) (dir p) (dir p)
  linarith

#print axioms direction_cont
#print axioms direction_double

theorem angular_patch {z : Phase} (hz : z.2 ≠ 0) {χ : ℝ → ℝ} (H : Profile χ) :
    ∃ (b : Symbol) (l R : ℝ), Cutoffs b b χ l R 1 ∧ b z.1 z.2 = 1 := by
  obtain ⟨r,hr,hg⟩ := angular_radius hz
  obtain ⟨B,R,l,_,hl,hb⟩ := available hz
  obtain ⟨L,hn,hz',_⟩ := hb r hr
  let b := L.incoming
  have h (x ξ) (hx : b x ξ ≠ 0) : l ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R ∧ dist ξ z.2 ≤ r := by
    have ht : (x,ξ) ∈ tsupport (Function.uncurry b) := subset_tsupport _ hx
    have h₁ := L.li _ ht
    have h₂ := hn _ ht
    rw [Prod.dist_eq] at h₂
    exact ⟨h₁.2.1,(norm_snd_le (x,ξ)).trans h₁.2.2,(le_max_right _ _).trans h₂⟩
  have hR : 0 < R := by
    have hz₀ := h z.1 z.2 (show b z.1 z.2 ≠ 0 from ne_of_eq_of_ne hz' one_ne_zero)
    exact (hl.trans_le hz₀.1).trans_le hz₀.2.1
  refine ⟨b,l,R,⟨hl,hR,zero_lt_one,L.hi.smooth,L.hi.smooth,H.smooth,
    L.hi.compact,L.hi.compact,H.compact,?_⟩,hz'⟩
  intro x ξ η hξ hη
  exact ⟨(h x ξ hξ).1,(h x ξ hξ).2.1,(h x η hη).1,
    hg ξ η (h x ξ hξ).2.2 (h x η hη).2.2⟩

#print axioms angular_radius
#print axioms angular_patch
end Helmholtz.WFA3
end
