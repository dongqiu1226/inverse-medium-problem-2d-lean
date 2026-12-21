import CoCompactReturn

/- Lines 1037–1059. Select patches after the short time threshold
has been fixed. The angle and separation arguments hold on a larger
ball than the one used for partitioning. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

theorem covector_near {p q : Plane} {r : ℝ}
    (hp : 0 < ‖p‖) (hq : 0 < ‖q‖)
    (hr : ‖p-q‖ ≤ r) (hsize : 4*r ≤ ‖p‖) :
    ‖‖p‖⁻¹ • p - ‖q‖⁻¹ • q‖ ≤ 1/2 := by
  have he : ‖p‖ • (‖p‖⁻¹ • p - ‖q‖⁻¹ • q) =
      (p-q) - (‖p‖-‖q‖) • (‖q‖⁻¹ • q) := by
    rw [smul_sub,smul_inv_smul₀ hp.ne',sub_smul,smul_inv_smul₀ hq.ne']
    abel
  have hh := norm_sub_le (p-q) ((‖p‖-‖q‖) • (‖q‖⁻¹ • q))
  have ha := abs_norm_sub_norm_le p q
  have hu : ‖‖q‖⁻¹ • q‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq),inv_mul_cancel₀ hq.ne']
  rw [← he,norm_smul,norm_smul,hu,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hp] at hh
  exact le_of_mul_le_mul_left (by linarith) hp

theorem common_cone {p q : Plane} {r : ℝ} (hp : 0 < ‖p‖) (hq : 0 < ‖q‖)
    (hr : ‖p-q‖ ≤ r) (hsize : 4*r ≤ ‖p‖) :
    1 ≤ ‖‖p‖⁻¹ • p + ‖q‖⁻¹ • q‖ := by
  let a := ‖p‖⁻¹ • p
  let b := ‖q‖⁻¹ • q
  have ha : ‖a‖ = 1 := by
    rw [show a = ‖p‖⁻¹ • p from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hu : ‖a-b‖ ≤ 1/2 := covector_near hp hq hr hsize
  have ht := norm_add_le (a+b) (a-b)
  have hv : (a+b)+(a-b) = (2:ℝ) • a := by rw [two_smul]; abel
  rw [hv,norm_smul,Real.norm_eq_abs,ha,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  change 1 ≤ ‖a+b‖
  linarith

def goodPatch {ι : Type*} (F : ι → ℝ → Phase → Phase) (K : Set Phase)
    (τ T d r : ℝ) (z : Phase) : Prop :=
  ∀ x ∈ K, dist x z ≤ r → ∀ y ∈ K, dist y z ≤ r →
    1 ≤ ‖‖x.2‖⁻¹ • x.2 + ‖y.2‖⁻¹ • y.2‖ ∧
    ∀ i, ∀ t ∈ awayTimes τ T, d ≤ dist (F i t x) y

theorem common_patches {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {F : ι → ℝ → Phase → Phase} {K : Set Phase} {τ T a : ℝ}
    (hc : IsCompact K) (ha : 0 < a) (hmin : ∀ z ∈ K, a ≤ ‖z.2‖) (hτ : 0 < τ)
    (hF : ContinuousOn (fun v : ι × ℝ × Phase => F v.1 v.2.1 v.2.2)
      (univ ×ˢ (awayTimes τ T ×ˢ K)))
    (hzero : ∀ i, ∀ z ∈ K, F i 0 z = z)
    (hadd : ∀ i, ∀ z ∈ K, ∀ s t, F i (s+t) z = F i s (F i t z))
    (he : ∀ i, ∀ z ∈ K, escapesFuture (F i) z) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ ∃ S : Finset Phase,
      K ⊆ ⋃ z ∈ S, ball z (r/2) ∧ ∀ z, goodPatch F K τ T d r z := by
  obtain ⟨D,hD,hd⟩ := return_gap hc hτ hF hzero hadd he
  let r := min (D/8) (a/8)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hcover : K ⊆ ⋃ z : Phase, ball z (r/2) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (by positivity)⟩
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover (fun z => ball z (r/2))
    (fun _ => isOpen_ball) hcover
  refine ⟨D/2,r,by positivity,hr,S,hS,?_⟩
  intro z x hx h₁ y hy h₂
  have hp := hmin x hx
  have hq := hmin y hy
  refine ⟨common_cone (ha.trans_le hp) (ha.trans_le hq) (r := 2*r) ?_ ?_,?_⟩
  · have hv : dist x.2 y.2 ≤ dist x y := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    rw [← dist_eq_norm]
    have h := dist_triangle x z y
    rw [dist_comm z y] at h
    linarith
  · linarith [show r ≤ a/8 from min_le_right _ _]
  intro i t ht
  exact cutoff_separated hD (hd i t ht x hx) hr.le (min_le_left _ _) h₁ h₂

#print axioms covector_near
#print axioms common_cone
#print axioms common_patches
end Helmholtz.Paper.SmoothRows
end
