import OpticalPaths

/-!
Optical length variation for Lemmas 5.3 and 5.5. A positive lower bound
is chosen on the closed disk before taking a two-sided interval in t.
Only convergence of the positions is used. Neither differentiability of
the optimizing family in t nor convergence of its velocities is required.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalVariation
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

abbrev slab (r b : ℝ) := Icc (-r) r ×ˢ disk b

theorem pert_pos {b : ℝ} (hb : 0 ≤ b) {n f : Plane → ℝ}
    (hc : ContinuousOn n (disk b)) (hf : ContinuousOn f (disk b))
    (hn : ∀ x ∈ disk b, 0 < n x) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc (-r) r, ∀ x ∈ disk b, 0 < pert n f t x := by
  have hK : IsCompact (disk b) := isCompact_closedBall _ _
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨0,mem_closedBall_self hb⟩ hc
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf
  have hz' := hn z hz
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
  let r := n z / (M+1)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,?_⟩
  intro t ht x hx
  have h₁ : |t * f x| ≤ r*M := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ht) (by simpa [Real.norm_eq_abs] using hM x hx)
      (abs_nonneg _) hr.le
  have h₂ : r*(M+1) = n z := div_mul_cancel₀ _ (by positivity)
  have h₃ : n z ≤ n x := hmin hx
  unfold pert
  nlinarith [neg_le_abs (t * f x)]

theorem gap_cont {b r : ℝ} {n f : Plane → ℝ}
    (hc : ContinuousOn n (disk b)) (hf : ContinuousOn f (disk b))
    (hn : ∀ x ∈ disk b, 0 < n x)
    (hp : ∀ t ∈ Icc (-r) r, ∀ x ∈ disk b, 0 < pert n f t x) (σ : Bool) :
    ContinuousOn (fun p => gapRate n f σ p.1 p.2) (slab r b) := by
  have hn' : ContinuousOn (fun p => n p.2) (slab r b) :=
    hc.comp continuous_snd.continuousOn (fun _ h => h.2)
  have hf' : ContinuousOn (fun p => f p.2) (slab r b) :=
    hf.comp continuous_snd.continuousOn (fun _ h => h.2)
  have hp' : ContinuousOn (fun p => pert n f p.1 p.2) (slab r b) :=
    hn'.add (continuous_fst.continuousOn.mul hf')
  have hsel : ContinuousOn (fun p => if σ then pert n f p.1 p.2 else n p.2) (slab r b) :=
    by cases σ <;> assumption
  refine hf'.div ((hp'.sqrt.add hn'.sqrt).mul hsel.sqrt) ?_
  intro p h
  have h₀ := hn p.2 h.2
  have h₁ := hp p.1 h.1 p.2 h.2
  have h₂ : 0 < (if σ then pert n f p.1 p.2 else n p.2) := by split <;> assumption
  exact (mul_pos (add_pos (Real.sqrt_pos.mpr h₁) (Real.sqrt_pos.mpr h₀))
    (Real.sqrt_pos.mpr h₂)).ne'

theorem rate_limit {b r : ℝ} {n f : Plane → ℝ} (hr : 0 < r)
    (hc : ContinuousOn n (disk b)) (hf : ContinuousOn f (disk b))
    (hn : ∀ x ∈ disk b, 0 < n x)
    (hp : ∀ t ∈ Icc (-r) r, ∀ x ∈ disk b, 0 < pert n f t x)
    {z z' : Plane} {γ : ℝ → Arc} (hg : ∀ᶠ t in 𝓝 0, Admissible b z z' (γ t))
    (hlim : ∀ s ∈ seg, Tendsto (fun t => γ t s) (𝓝 0) (𝓝 (γ 0 s))) (σ : Bool) :
    Tendsto (fun t => rate n f σ (γ t) t) (𝓝 0)
      (𝓝 (∫ s in (0:ℝ)..1, f (γ 0 s) / (2*n (γ 0 s)))) := by
  have hcont := gap_cont hc hf hn hp σ
  have hK : IsCompact (slab r b) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hcont
  have hr₀ : Icc (-r) r ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hr) hr
  have hI : IntegrableOn (fun _ : ℝ => M) (Ioc (0:ℝ) 1) volume :=
    (continuousOn_const.integrableOn_compact (show IsCompact seg from isCompact_Icc)).mono_set
      Ioc_subset_Icc_self
  unfold rate
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ hI ?_
  · filter_upwards [hg,hr₀] with t ht htr
    have hcts : ContinuousOn (fun s => gapRate n f σ t (γ t s)) seg :=
      hcont.comp (continuousOn_const.prodMk ht.1.continuousOn)
        (fun s hs => ⟨htr,ht.2.2.2 hs⟩)
    exact ((hcts.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self).aestronglyMeasurable
  · filter_upwards [hg,hr₀] with t ht htr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hM (t,γ t s) ⟨htr,ht.2.2.2 (Ioc_subset_Icc_self hs)⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ seg := Ioc_subset_Icc_self hs
    have h₀ := hg.self_of_nhds.2.2.2 hs'
    have hy : (0,γ 0 s) ∈ slab r b := ⟨mem_of_mem_nhds hr₀,h₀⟩
    have ht : Tendsto (fun t => (t,γ t s)) (𝓝 0) (𝓝[slab r b] (0,γ 0 s)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.prodMk_nhds (hlim s hs'),?_⟩
      filter_upwards [hr₀,hg] with t htr hgt
      exact ⟨htr,hgt.2.2.2 hs'⟩
    have he : gapRate n f σ 0 (γ 0 s) = f (γ 0 s) / (2*n (γ 0 s)) := by
      have hrw : pert n f 0 (γ 0 s) = n (γ 0 s) := by simp [pert]
      simp only [gapRate,hrw,ite_self,← two_mul,mul_assoc,
        ← pow_two,Real.sq_sqrt (hn _ h₀).le]
    rw [← he]
    exact (hcont _ hy).tendsto.comp ht

#print axioms pert_pos
#print axioms gap_cont
#print axioms rate_limit
end Helmholtz.Simple.OpticalVariation
end
