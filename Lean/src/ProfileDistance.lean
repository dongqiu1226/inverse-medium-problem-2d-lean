import TransitInterval

/- Lemma 5.9, Euclidean background. The aperture c, regularity r,D and
the compact profile are fixed before the continuous scale N and the
signed amplitude a. The explicit estimate below has quadratic order.
Higher orders for the optimized family are separate obligations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart
open BTwo Metric

theorem box_in_disk {c : ℝ} (hc : 0 < c) (hc' : c < 1/32)
    {z : Plane} (h₀ : |z 0| ≤ c) (h₁ : |z 1| ≤ c) : z ∈ K := by
  have h := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  have k := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h k
  change z ∈ closedBall (0 : Plane) (1/3)
  rw [mem_closedBall,dist_zero_right]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [plane_norm_square]
  nlinarith [pow_le_pow_left₀ hc.le hc'.le 2]

theorem profile_in_disk {c : ℝ} {r D : ℕ} {q : Plane → ℝ} {G : Plane → ℂ}
    (hc : 0 < c) (hc' : c < 1/32) (hw : AreaWitness c r D q G) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ N : ℝ, T ≤ N → tsupport (profile q N 1) ⊆ K := by
  obtain ⟨H,_,h⟩ := profile_vertical_support hw.2.2.1
  refine ⟨max 1 (H/c),le_max_left _ _,?_⟩
  intro N hN z hz
  have hp : 0 < N := zero_lt_one.trans_le ((le_max_left _ _).trans hN)
  have hv : H/N ≤ c := by
    rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans hN)
  exact box_in_disk hc hc' (profile_strip hw.2.2.2.1 N 1 hz)
    ((show |z 1| ≤ H/N from h N hp 1 hz).trans hv)

theorem profile_c1 {r : ℕ} {q : Plane → ℝ} (hr : 1 ≤ r)
    (hq : ContDiff ℝ r q) (hk : HasCompactSupport q) :
    ∃ J : ℝ, 0 < J ∧ ∀ N : ℝ, 1 ≤ N →
      ContDiff ℝ 1 (profile q N 1) ∧
      (∀ z, |profile q N 1 z| ≤ J) ∧
      ∀ z, ‖fderiv ℝ (profile q N 1) z‖ ≤ J*N := by
  obtain ⟨J,hJ,h⟩ := profile_jet_bounds hq hk
  refine ⟨J,hJ,?_⟩
  intro N hN
  refine ⟨(profile_reg hq N 1).of_le (by exact_mod_cast hr),?_,?_⟩
  · intro z
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_one,one_mul,pow_zero,mul_one]
      using h N hN 1 0 (Nat.zero_le _) z
  · intro z
    simpa only [norm_iteratedFDeriv_one,abs_one,one_mul,pow_one] using h N hN 1 1 hr z

theorem endpoints_in_disk (u : ℝ) : circlePoint (1/3) u ∈ K := by
  change circlePoint (1/3) u ∈ closedBall (0 : Plane) (1/3)
  rw [mem_closedBall,dist_zero_right,circlePoint_norm (by norm_num)]

theorem endpoint_length (u v : ℝ) :
    ‖circlePoint (1/3) v - circlePoint (1/3) u‖ ≤ 1 := by
  apply (norm_sub_le _ _).trans
  rw [circlePoint_norm (by norm_num),circlePoint_norm (by norm_num)]
  norm_num

/-- Both disk distances are infima over all admissible curves. The
exceptional arc set is independent of a, including the case a = 0. -/
theorem quadratic_profile_distance {c : ℝ} {r D : ℕ} (hc : 0 < c) (hc' : c < 1/32)
    (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ) (C J N₀ : ℝ),
      AreaWitness c r D q G ∧ 0 < C ∧ 0 < J ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N →
        let f := profile q N 1
        let E := boundaryException (1/3) (profileException q N)
        MeasurableSet E ∧ volume E ≤ ENNReal.ofReal (C/N^2) ∧
        ContDiff ℝ r f ∧ tsupport f ⊆ K ∧ f ≠ 0 ∧
        ∀ a : ℝ, |a| *J ≤ 1/2 →
          (∀ x : Plane, 1/2 ≤ 1+a*f x ∧ 1/2 ≤ 1-a*f x) ∧
          ∀ uv : ℝ × ℝ, canonical (1/3) uv → uv ∉ E →
            let z := circlePoint (1/3) uv.1
            let w := circlePoint (1/3) uv.2
            firstVariation f z w = 0 ∧
            |transit f a z w - transit f (-a) z w| ≤ 2*J^2*a^2*N^2 := by
  obtain ⟨q,G,C,T,hw,hC,hT,h⟩ :=
    euclidean_boundary_pairs (R := 1/3) hc (by linarith) hr hD
  obtain ⟨U,hU,hs⟩ := profile_in_disk hc hc' hw
  obtain ⟨J,hJ,hj⟩ := profile_c1 (r := r) (by omega) hw.2.1 hw.2.2.1
  refine ⟨q,G,C,J,max T U,hw,hC,hJ,hT.trans (le_max_left _ _),?_⟩
  intro N hN
  obtain ⟨ht,hu⟩ := max_le_iff.mp hN
  have hn := hT.trans ht
  obtain ⟨hm,hv,hout⟩ := h N ht
  obtain ⟨hf,hf₀,hf₁⟩ := hj N hn
  let f := profile q N 1
  refine ⟨hm,hv,profile_reg hw.2.1 N 1,hs N hu,
    profile_nonzero hw.1 (zero_lt_one.trans_le hn) one_ne_zero,?_⟩
  intro a ha
  have half (x : Plane) : |a * f x| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hf₀ x) (abs_nonneg _)).trans ha
  refine ⟨fun x => ?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := abs_le.mp (half x)
    constructor <;> linarith
  intro uv hcan hev
  obtain ⟨hne,hm₁,hm₂,hzero⟩ := hout uv hcan hev
  let z := circlePoint (1/3) uv.1
  let w := circlePoint (1/3) uv.2
  have hzw : z ≠ w := fun eq => hne (congrArg (fun x : Plane => x 0) eq)
  have hfirst : firstVariation f z w = 0 := by
    unfold firstVariation
    rw [zero_segment hm₁ hm₂ hne (hzero 1),mul_zero]
  refine ⟨hfirst,?_⟩
  apply (opposite_transit hf hf₁ (hs N hu) (endpoints_in_disk _) (endpoints_in_disk _)
    hzw (fun x _ => half x) hfirst).trans
  calc
    _ ≤ 2*(J*N)^2*a^2 * 1 :=
      mul_le_mul_of_nonneg_left (endpoint_length _ _) (by positivity)
    _ = _ := by ring

#print axioms box_in_disk
#print axioms profile_in_disk
#print axioms profile_c1
#print axioms endpoints_in_disk
#print axioms endpoint_length
#print axioms quadratic_profile_distance
end Helmholtz.Concentration.Lines.Endpoint
end
