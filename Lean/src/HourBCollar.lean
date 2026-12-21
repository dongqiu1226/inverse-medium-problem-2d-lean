import HourBCylinder
import GeRigidBoundaryPair

/-! A short chord has the same optical length in every medium equal
to one outside the unit disk. Any competing path meeting that disk pays
at least b−1 on each side. This removes dependence of the diagonal
strip on any lower bound for the refractive index. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data (Medium Plane)
open Helmholtz.Simple.OpticalVariation
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius freeShort)
open Helmholtz.Simple.Rigidity (derivative_integral CollarMedium disk_chord)
open Helmholtz.Concentration (chord)
open MeasureTheory Set Metric Filter
open scoped Real Topology ContDiff
set_option maxHeartbeats 2000000

variable {n : Medium} {b ρ u v : ℝ} {γ : Arc} {x y : Plane}

theorem collar (n : Medium) (b : ℝ) : CollarMedium b n.n :=
  ⟨n.cont.continuousOn,fun z _ ↦ n.pos z,n.exterior⟩

theorem chord_free (hx : ‖x‖ = b) (hy : ‖y‖ = b)
    (hxy : ‖y-x‖ ≤ 2*(b-1)) (t : ℝ) (ht : t ∈ seg) :
    1 ≤ ‖chord x y t‖ := by
  have h₁ : ‖chord x y t - x‖ = t * ‖y-x‖ := by
    rw [chord,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
  have h₂ : ‖y - chord x y t‖ = (1-t)*‖y-x‖ := by
    rw [show y - chord x y t = (1-t) • (y-x) by
      rw [chord,sub_smul,one_smul]; abel,
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  have h₃ := norm_sub_le (chord x y t) (chord x y t-x)
  have h₄ := norm_add_le (y-chord x y t) (chord x y t)
  rw [sub_sub_cancel] at h₃
  rw [sub_add_cancel] at h₄
  linarith

theorem first_last (h : Admissible b x y γ) (hb : 1 < b)
    (hx : ‖x‖ = b) (hy : ‖y‖ = b) (ht : ∃ t ∈ seg, ‖γ t‖ < 1) :
    ∃ u ∈ seg, ∃ v ∈ seg, u ≤ v ∧ ‖γ u‖ = 1 ∧ ‖γ v‖ = 1 ∧
      (∀ t ∈ Icc 0 u, 1 ≤ ‖γ t‖) ∧ (∀ t ∈ Icc v 1, 1 ≤ ‖γ t‖) := by
  let K := {t : ℝ | t ∈ seg ∧ ‖γ t‖ = 1}
  have hk : IsCompact K := by
    letI : CompactSpace seg := isCompact_iff_compactSpace.mp isCompact_Icc
    have hc : Continuous (fun t : seg ↦ ‖γ t‖) := h.1.continuousOn.restrict.norm
    have he : K = Subtype.val '' {t : seg | ‖γ t‖ = 1} := by
      ext t
      exact ⟨fun a ↦ ⟨⟨t,a.1⟩,a.2,rfl⟩,by rintro ⟨t,ht,rfl⟩; exact ⟨t.2,ht⟩⟩
    rw [he]
    exact (isClosed_eq hc continuous_const).isCompact.image continuous_subtype_val
  have hin (t : ℝ) (ht : t ∈ seg) (ha : ‖γ t‖ < 1) : ∃ r ∈ K, r ≤ t := by
    have hc := h.1.continuousOn.norm.mono (Icc_subset_Icc (le_refl (0:ℝ)) ht.2)
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc' ht.1 hc
      (show (1:ℝ) ∈ Icc ‖γ t‖ ‖γ 0‖ from ⟨ha.le,by rw [h.2.1,hx]; exact hb.le⟩)
    exact ⟨r,⟨⟨hr.1,hr.2.trans ht.2⟩,he⟩,hr.2⟩
  obtain ⟨t,ht,hz⟩ := ht
  obtain ⟨r,hr,_⟩ := hin t ht hz
  obtain ⟨u,hu,hmin⟩ := hk.exists_isMinOn ⟨r,hr⟩ continuousOn_id
  obtain ⟨v,hv,hmax⟩ := hk.exists_isMaxOn ⟨r,hr⟩ continuousOn_id
  refine ⟨u,hu.1,v,hv.1,hmin hv,hu.2,hv.2,?_,?_⟩
  · intro w hw
    by_contra! haw
    obtain ⟨z,hz,hzw⟩ := hin w ⟨hw.1,hw.2.trans hu.1.2⟩ haw
    have he : u = w := le_antisymm ((show u ≤ z from hmin hz).trans hzw) hw.2
    exact haw.ne (he ▸ hu.2)
  intro w hw
  by_contra! haw
  have hw' := hv.1.1.trans hw.1
  have hc := h.1.continuousOn.norm.mono (Icc_subset_Icc hw' (le_refl (1:ℝ)))
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hw.2 hc
    (show (1:ℝ) ∈ Icc ‖γ w‖ ‖γ 1‖ from ⟨haw.le,by rw [h.2.2.1,hy]; exact hb.le⟩)
  have hz' : z ≤ v := hmax (show z ∈ K from ⟨⟨hw'.trans hz.1,hz.2⟩,he⟩)
  have he' := le_antisymm hw.1 (hz.1.trans hz')
  exact haw.ne (he' ▸ hv.2)

def cost (n : Medium) (γ : Arc) (t : ℝ) := Real.sqrt (n.n (γ t))*spd γ t

theorem subarc_integrable (h : Admissible b x y γ) (n : Medium)
    (hu : u ∈ seg) (hv : v ∈ seg) (huv : u ≤ v) :
    IntervalIntegrable (cost n γ) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huv]
  exact ((n.cont.comp_continuousOn h.1.continuousOn).sqrt.mul
    (h.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm).mono
      (Icc_subset_Icc hu.1 hv.2)

theorem subarc_bound (h : Admissible b x y γ) (n : Medium)
    (hu : u ∈ seg) (hv : v ∈ seg) (huv : u ≤ v) (he : ∀ t ∈ Icc u v, 1 ≤ ‖γ t‖) :
    ‖γ v - γ u‖ ≤ ∫ t in u..v, cost n γ t := by
  have hi (a d : ℝ) (ha : 0 ≤ a) (hd : d ≤ 1) (had : a ≤ d) :
      IntervalIntegrable (derivWithin γ seg) volume a d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le had]
    exact (h.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono
      (Icc_subset_Icc ha hd)
  have hf := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 u le_rfl hu.2 hu.1) (hi u v hu.1 hv.2 huv)
  rw [derivative_integral h hu,derivative_integral h hv] at hf
  have hx : γ v-γ u = ∫ t in u..v, derivWithin γ seg t := by
    calc
      γ v-γ u = γ v-x-(γ u-x) := by abel
      _ = _ := by rw [← hf]; abel
  rw [hx]
  refine (intervalIntegral.norm_integral_le_integral_norm huv).trans_eq ?_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le huv]
  intro t ht
  simp [cost,n.exterior _ (he t ht),spd]

theorem outside_length (h : Admissible b x y γ) (hb : 1 < b) (n : Medium)
    (hx : ‖x‖ = b) (hy : ‖y‖ = b) (hd : ‖y-x‖ ≤ 2*(b-1)) :
    ‖y-x‖ ≤ length n.n γ := by
  have h₀ : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ seg := ⟨zero_le_one,le_rfl⟩
  by_cases hg : ∀ t ∈ seg, 1 ≤ ‖γ t‖
  · simpa only [h.2.1,h.2.2.1] using! subarc_bound h n h₀ h₁ zero_le_one hg
  push_neg at hg
  obtain ⟨u,hu,v,hv,huv,hu',hv',ha,hc⟩ := first_last h hb hx hy hg
  have hp := subarc_bound h n h₀ hu hu.1 ha
  have hq := subarc_bound h n hv h₁ hv.2 hc
  rw [h.2.1] at hp
  rw [h.2.2.1] at hq
  have ht := norm_sub_le (γ u) (γ u-x)
  have ht' := norm_add_le (y-γ v) (γ v)
  rw [sub_sub_cancel] at ht
  rw [sub_add_cancel] at ht'
  have hm : 0 ≤ ∫ t in u..v, cost n γ t :=
    intervalIntegral.integral_nonneg_of_forall huv
      (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  change _ ≤ ∫ t in (0:ℝ)..1, cost n γ t
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (subarc_integrable h n h₀ hv hv.1) (subarc_integrable h n hv h₁ hv.2),
    ← intervalIntegral.integral_add_adjacent_intervals
    (subarc_integrable h n h₀ hu hu.1) (subarc_integrable h n hu hv huv)]
  linarith

theorem common_strip (hb : 1 < b) (n : Medium) (hr : ρ ≤ b-1) :
    freeShort (boundaryPoint b) ρ (Rigidity.time b n.n) := by
  intro s t h
  let x := boundaryPoint b s
  let y := boundaryPoint b t
  have hp := zero_lt_one.trans hb
  have hx : ‖x‖ = b := boundary_radius hp s
  have hy : ‖y‖ = b := boundary_radius hp t
  rw [dist_comm,dist_eq_norm] at h ⊢
  have hd : ‖y-x‖ ≤ 2*(b-1) := h.le.trans (by gcongr)
  have hc := disk_chord (Rigidity.boundary_mem hp s) (Rigidity.boundary_mem hp t)
  refine le_antisymm ((competitor hc n.n).trans_eq ?_) ?_
  · calc
      length n.n (chord x y) = ∫ _ in (0:ℝ)..1, ‖y-x‖ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le zero_le_one]
        intro u hu
        have he := n.exterior _ (chord_free hx hy hd u hu)
        dsimp only
        rw [he,Real.sqrt_one,one_mul]
        exact congrArg norm (Helmholtz.Concentration.BTwo.chord_velocity x y hu)
      _ = _ := by simp [x,y]
  refine le_csInf ⟨length n.n (chord x y),chord x y,hc,rfl⟩ ?_
  rintro L ⟨γ,hγ,rfl⟩
  exact outside_length hγ hb n hx hy hd

#print axioms common_strip
end Helmholtz.Simple.Upper.Incoming
end
