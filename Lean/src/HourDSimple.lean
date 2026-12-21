import HourDGeometry

/-!
Lines 226–233. The C² closure condition on a simple class gives a
positive lower bound and a simple representative for each C¹ limit.
Only finite forward exit from the unit disk is needed for the multiplier.
The exponential map is the one in the simplicity assumption.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleFamily SimpleDisc)
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Mollify (acceleration)
open Helmholtz.WaveWindow.Control
namespace Helmholtz.HourD

variable {A : Set Medium} {n : Medium} {m : Plane → ℝ} {a b M : ℝ}

theorem accel_eq (n : Medium) (x v : Plane) :
    acceleration n.n x v = -Convexity.accelerationTerm n x v := by
  have he (w : Plane) :
      inner ℝ w (acceleration n.n x v - -Convexity.accelerationTerm n x v) = 0 := by
    rw [inner_sub_right,inner_neg_right,acceleration,Convexity.accelerationTerm,
      inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right,force_inner,force_inner,
      real_inner_comm (gradient n.n x) w,inner_gradient_left]
    have hp := (n.pos x).ne'
    field_simp
    <;> ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (he _))

theorem simple_exit (h : SimpleDisc n 1) {C : ℝ} (hm : Bounds n.n C) :
    leaves n.n 1 := by
  intro X P hs he hX
  let q := fun t => (X t,P t)
  let z := project n.n ∘ q
  have hd : ContDiff ℝ 1 n.n := h.2.1.of_le (by norm_num)
  have hq : actual n.n q := hs
  have hz : geodesic n.n z := hq.to_geodesic hm hd
  have hu : n.n (z 0).1 * ‖(z 0).2‖^2 = 4 := by
    have hn : level n.n (q 0) = 1 := he
    exact (project_speed hm.pos (q 0)).trans (by rw [hn,mul_one])
  have hv : (z 0).2 ≠ 0 := by intro e; simp [e] at hu
  have hc : Convexity.solution n (X 0) (z 0).2 z := by
    refine ⟨rfl,?_⟩
    intro t
    obtain ⟨hx,hv⟩ := hz t
    rw [accel_eq] at hv
    exact hx.prodMk hv
  obtain ⟨flow,expMap,hflow,hexit,_⟩ := h.2.2 (X 0) (by simpa only [Metric.mem_closedBall,dist_zero_right] using hX)
  have hsame := (hflow (z 0).2).2.1 z hc
  obtain ⟨t,ht,ht'⟩ := hexit _ hv
  rw [← hsame] at ht'
  exact ⟨t,ht.le,ht'⟩

set_option maxHeartbeats 800000 in
theorem simple_limit (hs : SimpleFamily A) {u : ℕ → Medium} (hu : ∀ i, u i ∈ A)
    (ht : convergesC1 (fun i => (u i).n) m) :
    ∃ n : Medium, n.n = m ∧ SimpleDisc n 1 := by
  letI : CompactSpace (P1S5Prior.Param A) :=
    isCompact_iff_compactSpace.mp (P1S5Prior.compact_family hs)
  choose p hp using fun i => P1S5Prior.covers hs (hu i)
  obtain ⟨q,φ,hφ,hq⟩ := CompactSpace.tendsto_subseq p
  refine ⟨P1S5Prior.media hs q,?_,(P1S5Prior.media_spec hs q).2.1⟩
  funext x
  have hh : Tendsto (fun i => (P1S5Prior.media hs (p (φ i))).n x) atTop
      (𝓝 ((P1S5Prior.media hs q).n x)) :=
    ((P1S5Prior.evaluation hs).tendsto (q,x)).comp (hq.prodMk_nhds tendsto_const_nhds)
  simp_rw [hp] at hh
  exact tendsto_nhds_unique hh ((limit_value ht x).comp hφ.tendsto_atTop)

theorem simple_lip (hs : SimpleFamily A) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u ∈ A, JetLip M u.n ∧ (∀ x, u.n x ≤ M) := by
  obtain ⟨B,hB,h⟩ := P1S5Prior.uniform_fourth hs
  refine ⟨B,hB,?_⟩
  intro u hu
  obtain ⟨hd,hb,hh⟩ := h _ hu
  refine ⟨⟨hd.of_le (by norm_num),?_⟩,?_⟩
  · intro x y
    have h₁ : ContDiff ℝ 1 (fderiv ℝ u.n) := hd.fderiv_right (by norm_num)
    have h₂ (p : Plane) : ‖fderiv ℝ (fderiv ℝ u.n) p‖ ≤ B := by
      have he := hb 2 (by norm_num) p
      rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at he
      exact he
    exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => h₁.differentiable one_ne_zero p) (fun p _ => h₂ p) (mem_univ y) (mem_univ x)
  · intro x
    have he := hb 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (u.pos x).le] at he

theorem simple_three (o : OpticalFacts) (h : SimpleDisc n 1)
    (ha : 0 < a) (hb : ∀ x, a ≤ n.n x ∧ n.n x ≤ b) (hl : JetLip M n.n) :
    LocalThree n.n := by
  obtain ⟨C,hd⟩ := first_bounds ha (fun x => (hb x).1) (fun x => (hb x).2)
    (exterior n) hl.1
  let D := max C M
  have hc : Coefficient n.n D :=
    ⟨hd.one.trans (le_max_left _ _),hl.1.differentiable one_ne_zero,hd.pos,
      fun x => (hd.upper x).trans (le_max_left _ _),
      fun x => (hd.inv x).trans (le_max_left _ _),
      fun x => (hd.grad x).trans (le_max_left _ _),
      fun x y => (hl.2 x y).trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (norm_nonneg _))⟩
  exact convex_C11 o.shortening o.tube hc (exterior n) (simple_exit h hd)
    (by norm_num : (1:ℝ) < 3)

theorem geometry_simple (o : OpticalFacts) (hs : SimpleFamily A) : Geometry A := by
  obtain ⟨B,hB,h⟩ := simple_lip hs
  have hb : 0 ≤ B := by linarith
  have he : ∃ a : ℝ, 0 < a ∧ ∀ u ∈ A, ∀ x, a ≤ u.n x ∧ u.n x ≤ B := by
    rcases A.eq_empty_or_nonempty with ha|ha
    · exact ⟨1,zero_lt_one,by simp [ha]⟩
    obtain ⟨a,ha',_,hl⟩ := P1S5Prior.uniform_positive hs ha
    refine ⟨a,ha',?_⟩
    intro u hu x
    obtain ⟨p,rfl⟩ := P1S5Prior.covers hs hu
    exact ⟨hl p x,(h _ hu).2 x⟩
  obtain ⟨a,ha,hb'⟩ := he
  refine from_limits ha hb' (show 0 ≤ 6*B by positivity)
    (fun u hu => (h u hu).1.1) (fun u hu => (h u hu).1.holder hb (exterior _)) ?_
  rintro m ⟨hd,hm,u,hu,ht⟩
  obtain ⟨n,rfl,hs'⟩ := simple_limit hs hu ht
  exact simple_three o hs' ha hm (JetLip.limit hd (fun i => (h _ (hu i)).1) ht)

#print axioms simple_exit
#print axioms geometry_simple
end Helmholtz.HourD
end
