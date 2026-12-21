import ConnectingRays

/- Convexity of coordinate disks on an energy-one Hamilton orbit. The
medium may vary in a neighborhood of the boundary of the smaller disk.
The earlier exterior straight-line argument would not apply there. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

theorem ordered_radial {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, ∃ v : ℝ, HasDerivAt f v s ∧ 0 ≤ v) :
    f a ≤ f b := by
  have hd (s : ℝ) (hs : s ∈ Icc a b) : DifferentiableAt ℝ f s := by
    obtain ⟨v,hv,_⟩ := h s hs
    exact hv.differentiableAt
  have hc : ContinuousOn f (Icc a b) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hi : DifferentiableOn ℝ f (interior (Icc a b)) := by
    intro s hs
    exact (hd s (interior_subset hs)).differentiableWithinAt
  have hu (s : ℝ) (hs : s ∈ interior (Icc a b)) : 0 ≤ deriv f s := by
    obtain ⟨v,hv,h₀⟩ := h s (interior_subset hs)
    rwa [hv.deriv]
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hc hi hu
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem radial_change {m : Plane → ℝ} {X P : ℝ → Plane} (h : solves m X P) (t : ℝ) :
    HasDerivAt (fun s => ‖X s‖^2) ((4/m (X t))*inner ℝ (X t) (P t)) t := by
  have hd := (h t).1.inner ℝ (h t).1
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm (X t) (P t)] at hd
  simp only [real_inner_self_eq_norm_sq] at hd
  convert hd using 1 <;> first | rfl | ring

theorem radial_segment {m : Plane → ℝ} {C R : ℝ} {X P : ℝ → Plane}
    (hm : Coefficient m C) (hv : ∀ z, ‖fderiv ℝ m z‖*‖z‖ ≤ m z)
    (h : solves m X P) (he : energy m X P 0 = 1)
    {a b : ℝ} (ha : ‖X a‖ ≤ R) (hb : ‖X b‖ ≤ R) :
    ∀ u ∈ Icc a b, ‖X u‖ ≤ R := by
  intro u hu
  have hi := virial_monotone hm.diff hm.pos hv h he
  have hp := (norm_nonneg _).trans ha
  apply le_of_sq_le_sq _ hp
  rcases le_total (inner ℝ (X u) (P u)) 0 with hl|hl
  · have hn : -(‖X a‖^2) ≤ -(‖X u‖^2) := by
      apply ordered_radial (f := fun t => -(‖X t‖^2)) hu.1
      intro s hs
      have ho : inner ℝ (X s) (P s) ≤ 0 := by
        have ht : inner ℝ (X s) (P s)-s ≤ inner ℝ (X u) (P u)-u := hi hs.2
        linarith [hs.2]
      exact ⟨_,(radial_change h s).neg,neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) (hm.pos _).le) ho)⟩
    exact (neg_le_neg_iff.mp hn).trans (pow_le_pow_left₀ (norm_nonneg _) ha 2)
  · have hn : ‖X u‖^2 ≤ ‖X b‖^2 := by
      apply ordered_radial (f := fun t => ‖X t‖^2) hu.2
      intro s hs
      have ho : 0 ≤ inner ℝ (X s) (P s) := by
        have ht : inner ℝ (X u) (P u)-u ≤ inner ℝ (X s) (P s)-s := hi hs.1
        linarith [hs.1]
      exact ⟨_,radial_change h s,mul_nonneg (div_nonneg (by norm_num) (hm.pos _).le) ho⟩
    exact hn.trans (pow_le_pow_left₀ (norm_nonneg _) hb 2)

theorem connects_radial {m : Plane → ℝ} {C R : ℝ} (hR : R ≤ 1/2) (hm : Coefficient m C)
    (hv : ∀ z, ‖fderiv ℝ m z‖*‖z‖ ≤ m z) (hu : hitUnique m)
    (h₀ : ∀ z, |m z-1| ≤ 1/2000) (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hd : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000) : connects m R := by
  intro x y hx hy hxy
  have hdist : ‖y-x‖ ≤ 1 := by linarith [norm_sub_le y x]
  obtain ⟨X,P,t,ht,hx',hy',h,he⟩ := hit_ball hm h₀ h₁ hf hd hxy hdist
  have h₁' : ‖X 0‖ ≤ R := by rw [hx']; exact hx
  have h₂' : ‖X t‖ ≤ R := by rw [hy']; exact hy
  refine ⟨X,P,t,ht,hx',hy',h,he,radial_segment hm hv h he h₁' h₂',?_⟩
  intro Y Q s hs hx'' hy'' k hk
  exact hu X P Y Q h k he hk (hx'.trans hx''.symm) t s ht.1 hs
    (hy'.trans hy''.symm) (h₁'.trans hR) (h₂'.trans hR)

#print axioms ordered_radial
#print axioms radial_change
#print axioms radial_segment
#print axioms connects_radial
end Helmholtz.Concentration.Virial
end
