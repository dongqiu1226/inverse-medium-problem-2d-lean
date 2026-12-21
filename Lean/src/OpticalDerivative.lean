import OpticalRate

/-!
The two optical lengths are compared by swapping competitors. The lower
bound contains the unknown distance itself. Isolate it before division by
t, then take a two-sided limit using max/min of the two slopes.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalVariation
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

theorem two_sided {L R S : ℝ → ℝ} {k : ℝ}
    (hr : Tendsto R (𝓝 0) (𝓝 k)) (hs : Tendsto S (𝓝 0) (𝓝 k))
    (h : ∀ᶠ t : ℝ in 𝓝 0,
      t * L t * R t ≤ L t - L 0 ∧ L t - L 0 ≤ t * L 0 * S t) :
    HasDerivAt L (L 0 * k) 0 := by
  have hden : Tendsto (fun t : ℝ => 1 - t * R t) (𝓝 0) (𝓝 1) := by
    simpa only [zero_mul,sub_zero] using!
      (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_id.mul hr)
  have hpos := hden.eventually (Ioi_mem_nhds zero_lt_one)
  let a := fun t => L 0 * R t / (1 - t * R t)
  let d := fun t => L 0 * S t
  have ha : Tendsto a (𝓝 0) (𝓝 (L 0 * k)) := by
    simpa only [div_one] using! (hr.const_mul (L 0)).div hden one_ne_zero
  have hd : Tendsto d (𝓝 0) (𝓝 (L 0 * k)) := hs.const_mul (L 0)
  have hh : ∀ᶠ t : ℝ in 𝓝 0, t * a t ≤ L t - L 0 ∧ L t - L 0 ≤ t * d t := by
    filter_upwards [h,hpos] with t ht hpt
    constructor
    · unfold a
      rw [← mul_div_assoc,div_le_iff₀ (show 0 < 1 - t * R t from hpt)]
      nlinarith only [ht.1]
    · simpa [d,mul_assoc] using ht.2
  have h₁ : Tendsto (fun t => min (a t) (d t)) (𝓝[≠] 0) (𝓝 (L 0 * k)) :=
    (show Tendsto (fun t => min (a t) (d t)) (𝓝 0) (𝓝 (L 0 * k)) by
      simpa using ha.min hd).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun t => max (a t) (d t)) (𝓝[≠] 0) (𝓝 (L 0 * k)) :=
    (show Tendsto (fun t => max (a t) (d t)) (𝓝 0) (𝓝 (L 0 * k)) by
      simpa using ha.max hd).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), min (a t) (d t) ≤ slope L 0 t ∧
      slope L 0 t ≤ max (a t) (d t) := by
    have hn : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,hn] with t ht ht'
    rw [slope_def_field,sub_zero]
    rcases lt_or_gt_of_ne ht' with hlt|hgt
    · constructor
      · exact (min_le_right _ _).trans ((le_div_iff_of_neg hlt).mpr (by
          simpa only [mul_comm] using ht.2))
      · exact ((div_le_iff_of_neg hlt).mpr (by
          simpa only [mul_comm] using ht.1)).trans (le_max_left _ _)
    · constructor
      · exact (min_le_left _ _).trans ((le_div_iff₀ hgt).mpr (by
          simpa only [mul_comm] using ht.1))
      · exact ((div_le_iff₀ hgt).mpr (by
          simpa only [mul_comm] using ht.2)).trans (le_max_right _ _)
  exact hasDerivAt_iff_tendsto_slope.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ (he.mono fun _ t => t.1) (he.mono fun _ t => t.2))

theorem distance_variation {b : ℝ} (hb : 0 ≤ b)
    {n f : Plane → ℝ} (hc : ContinuousOn n (disk b)) (hf : ContinuousOn f (disk b))
    (hn : ∀ x ∈ disk b, 0 < n x) {z z' : Plane} {γ : ℝ → Arc}
    (hmin : ∀ᶠ t in 𝓝 0, Admissible b z z' (γ t) ∧
      length (pert n f t) (γ t) = distance b z z' (pert n f t) ∧
      constantSpeed (pert n f t) (γ t))
    (hlim : ∀ s ∈ seg, Tendsto (fun t => γ t s) (𝓝 0) (𝓝 (γ 0 s))) :
    HasDerivAt (fun t => distance b z z' (pert n f t))
      (distance b z z' n * (∫ s in (0:ℝ)..1, f (γ 0 s) / (2*n (γ 0 s)))) 0 := by
  obtain ⟨r,hr,hp⟩ := pert_pos hb hc hf hn
  have h₀ := hmin.self_of_nhds
  have he : pert n f 0 = n := by funext x; simp [pert]
  rw [he] at h₀
  have hr₁ := rate_limit hr hc hf hn hp (hmin.mono fun t h => h.1) hlim true
  have hr₂ := rate_limit hr hc hf hn hp (γ := fun _ => γ 0)
    (Filter.Eventually.of_forall fun _ => h₀.1) (fun _ _ => tendsto_const_nhds) false
  suffices h : HasDerivAt (fun t => distance b z z' (pert n f t))
      (distance b z z' (pert n f 0) *
        (∫ s in (0:ℝ)..1, f (γ 0 s) / (2*n (γ 0 s)))) 0 by
    rwa [he] at h
  apply two_sided hr₁ hr₂
  filter_upwards [hmin,Icc_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht htr
  have h₁ := length_change ht.1 hc hf hn (hp t htr) true ht.2.2
  have h₂ := length_change h₀.1 hc hf hn (hp t htr) false h₀.2.2
  change length (pert n f t) (γ t) - length n (γ t) =
    t * length (pert n f t) (γ t) * rate n f true (γ t) t at h₁
  change length (pert n f t) (γ 0) - length n (γ 0) =
    t * length n (γ 0) * rate n f false (γ 0) t at h₂
  rw [ht.2.1] at h₁
  rw [h₀.2.1] at h₂
  rw [he,← h₁,← h₂]
  exact ⟨sub_le_sub_left (competitor ht.1 n) _,sub_le_sub_right
    (competitor h₀.1 (pert n f t)) _⟩

/-- The derivative is half of the numerator-to-squared-speed ray
integral, with the arclength Jacobian exactly equal to total length.
This gives the value variation, not a derivative in an endpoint. -/
theorem medium_variation {b : ℝ} (hb : 0 ≤ b) (a : Medium)
    {f : Plane → ℝ} (hf : Continuous f) {z z' : Plane} {γ : ℝ → Arc}
    (hmin : ∀ᶠ t in 𝓝 0, Admissible b z z' (γ t) ∧
      length (pert a.n f t) (γ t) = distance b z z' (pert a.n f t) ∧
      constantSpeed (pert a.n f t) (γ t))
    (hlim : ∀ s ∈ seg, Tendsto (fun t => γ t s) (𝓝 0) (𝓝 (γ 0 s))) :
    HasDerivAt (fun t => distance b z z' (pert a.n f t))
      ((2:ℝ)⁻¹ * (distance b z z' a.n *
        (∫ s in (0:ℝ)..1, f (γ 0 s) / a.n (γ 0 s)))) 0 := by
  have h := distance_variation hb a.cont.continuousOn hf.continuousOn
    (fun x _ => a.pos x) hmin hlim
  have he : (fun s => f (γ 0 s) / (2*a.n (γ 0 s))) =
      fun s => (2:ℝ)⁻¹ * (f (γ 0 s) / a.n (γ 0 s)) := by
    funext s
    ring
  rw [he,intervalIntegral.integral_const_mul,mul_left_comm] at h
  exact h

open Helmholtz.Concentration.BTwo in
theorem disk_distance_eq (n : Plane → ℝ) (z z' : Plane) :
    distance (1/3) z z' n = sInf (values n z z') := by
  unfold distance values
  congr 1
  ext L
  constructor
  · rintro ⟨γ,⟨h,h₀,h₁,hK⟩,he⟩
    exact ⟨γ,h,h₀,h₁,hK,he⟩
  · rintro ⟨γ,h,h₀,h₁,hK,he⟩
    exact ⟨γ,⟨h,h₀,h₁,hK⟩,he⟩

open Helmholtz.Concentration.BTwo in
theorem disk_first {n f : Plane → ℝ} (hc : ContinuousOn n K) (hf : ContinuousOn f K)
    (hn : ∀ x ∈ K, 0 < n x) {z z' : Plane} {γ : ℝ → Arc} {T : ℝ → ℝ}
    (hmin : ∀ᶠ t in 𝓝 0, path z z' (γ t) ∧
      IsLeast (values (pert n f t) z z') (2 * T t) ∧
      ∀ s ∈ Icc (0:ℝ) 1, cost (pert n f t) (γ t) s = 2 * T t)
    (hlim : ∀ s ∈ Icc (0:ℝ) 1, Tendsto (fun t => γ t s) (𝓝 0) (𝓝 (γ 0 s))) :
    HasDerivAt (fun t => T t) (T 0 * (∫ s in (0:ℝ)..1,
      f (γ 0 s) / (2*n (γ 0 s)))) 0 := by
  have hd : ∀ᶠ t in 𝓝 0,
      distance (1/3) z z' (pert n f t) = 2 * T t := by
    filter_upwards [hmin] with t ht
    rw [disk_distance_eq]
    exact ht.2.1.csInf_eq
  have hmin' : ∀ᶠ t in 𝓝 0, Admissible (1/3) z z' (γ t) ∧
      length (pert n f t) (γ t) = distance (1/3) z z' (pert n f t) ∧
      constantSpeed (pert n f t) (γ t) := by
    filter_upwards [hmin,hd] with t ht hd'
    have hlen : length (pert n f t) (γ t) = 2 * T t := by
      calc
        _ = ∫ _s in (0:ℝ)..1, 2 * T t := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le zero_le_one]
          exact ht.2.2
        _ = _ := by simp
    exact ⟨ht.1,hlen.trans hd'.symm,fun s hs => (ht.2.2 s hs).trans hlen.symm⟩
  have ha := (distance_variation (b := 1/3) (by norm_num) hc hf hn hmin' hlim).const_mul
    ((2:ℝ)⁻¹)
  have he : distance (1/3) z z' n = 2 * T 0 := by
    have he₀ : pert n f 0 = n := by funext x; simp [pert]
    simpa only [he₀] using hd.self_of_nhds
  rw [he,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul] at ha
  refine ha.congr_of_eventuallyEq ?_
  filter_upwards [hd] with t ht
  change T t = (2:ℝ)⁻¹ * distance (1/3) z z' (pert n f t)
  rw [ht]; ring

#print axioms two_sided
#print axioms distance_variation
#print axioms medium_variation
#print axioms disk_distance_eq
#print axioms disk_first
end Helmholtz.Simple.OpticalVariation
end
