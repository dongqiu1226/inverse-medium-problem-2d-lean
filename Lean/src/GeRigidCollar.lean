import GeRigidLength

/-!
Lemma 5.3, line 1580. Classification C.
Actual equality to the Euclidean chord is obtained from the infimum,
with no a priori short-ray identity and no minimizer hypothesis.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

open Helmholtz.Concentration (chord)
variable {b c : ℝ} {x y : Plane} {n : Index}

theorem disk_chord (hx : x ∈ disk b) (hy : y ∈ disk b) :
    Admissible b x y (chord x y) := by
  refine ⟨?_,by simp [chord],by simp [chord],?_⟩
  · apply ContDiff.contDiffOn
    unfold chord
    fun_prop
  intro t ht
  have he : chord x y t = (1-t) • x + t • y := by
    rw [chord,smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  exact convex_closedBall _ _ hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem flat_chord (h : CollarMedium b n) (hx : ‖x‖ = b) (hxy : ‖y-x‖ ≤ b-1) :
    length n (chord x y) = ‖y-x‖ := by
  have hc (t : ℝ) (ht : t ∈ seg) : n (chord x y t) = 1 := by
    have ht' : ‖t • (y-x)‖ ≤ ‖y-x‖ := by
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    apply h.2.2
    unfold chord
    have h' := norm_sub_le (x+t • (y-x)) (t • (y-x))
    rw [add_sub_cancel_right] at h'
    linarith
  calc
    _ = ∫ _t in (0:ℝ)..1, ‖y-x‖ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro t ht
      have he : derivWithin (chord x y) seg t = y-x :=
        Helmholtz.Concentration.BTwo.chord_velocity x y ht
      simp [hc t ht,spd,he]
    _ = _ := by simp

theorem collar_lower (h : CollarMedium b n) (hx : ‖x‖ = b)
    (hc : 0 < c) (hl : ∀ z ∈ disk b, c ≤ Real.sqrt (n z))
    (hw : ‖y-x‖ ≤ c*(b-1)) {γ : Arc} (hγ : Admissible b x y γ) :
    ‖y-x‖ ≤ length n γ := by
  by_cases hh : ∀ u ∈ seg, 1 ≤ ‖γ u‖
  · have hu (u : ℝ) (hu : u ∈ seg) : 1 ≤ Real.sqrt (n (γ u)) := by
      simp [h.2.2 _ (hh u hu)]
    have he := length_controls hγ h.1 zero_le_one hu (show (1:ℝ) ∈ seg from ⟨zero_le_one,le_rfl⟩)
    simpa [hγ.2.2.1] using he
  push_neg at hh
  obtain ⟨t,ht,hu⟩ := hh
  have ht' : b-1 ≤ ‖γ t-x‖ := by
    have hw' := norm_sub_le (γ t) (γ t-x)
    rw [sub_sub_cancel] at hw'
    linarith
  exact hw.trans ((mul_le_mul_of_nonneg_left ht' hc.le).trans
    (length_controls hγ h.1 hc.le (fun u h' ↦ hl _ (hγ.2.2.2 h')) ht))

theorem collar_distance (h : CollarMedium b n) (hb : 1 < b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : Plane, ‖x‖ = b → ‖y‖ = b → ‖y-x‖ ≤ ρ →
      distance b x y n = ‖y-x‖ := by
  obtain ⟨c,hc,hl⟩ := h.minimum (zero_lt_one.trans hb)
  refine ⟨min (b-1) (c*(b-1)),lt_min (sub_pos.mpr hb) (mul_pos hc (sub_pos.mpr hb)),?_⟩
  intro x y hx hy hd
  have hg := disk_chord (b := b) (x := x) (y := y)
    (by simpa [disk,mem_closedBall] using hx.le)
    (by simpa [disk,mem_closedBall] using hy.le)
  refine le_antisymm ((competitor hg n).trans_eq
    (flat_chord h hx (le_min_iff.mp hd).1)) ?_
  refine le_csInf ?_ ?_
  · exact ⟨length n (chord x y),chord x y,hg,rfl⟩
  rintro L ⟨γ,hγ,rfl⟩
  exact collar_lower h hx hc hl (le_min_iff.mp hd).2 hγ

#print axioms disk_chord
#print axioms flat_chord
#print axioms collar_lower
#print axioms collar_distance
end Helmholtz.Simple.Rigidity
end
