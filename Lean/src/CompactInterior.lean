import WFC1FinishPropagation
import WFC1FinishLocality

/-! Localize the classical inputs of the disk propagation argument.
The new contrast agrees with the original to all orders on the ray.
No boundary regularity is imposed on the solution. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.PhysicalPropagation
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace
set_option maxHeartbeats 3400000

variable {r q : ℂ → ℝ} {hr : ContDiff ℝ ∞ r}
  {t : ℕ → ℝ} {u g : ℕ → Waves area}

theorem cut_near {K U : Set ℂ} (hc : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝 x, χ z = 1 := by
  obtain ⟨φ,hφ,hcφ,hU,he⟩ := WFC1.RigidStrip.Surface.base_plateau hc ho hs
  let b : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let χ := fun z => b (φ z - 1)
  have sub : tsupport χ ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    apply subset_tsupport φ
    intro h
    apply hz
    change b (φ z - 1) = 0
    rw [h]
    exact b.zero_of_le_dist (by simp [b])
  refine ⟨χ,b.contDiff.comp (hφ.sub contDiff_const),
    hcφ.isCompact.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans hU,
    fun _ => ⟨b.nonneg,b.le_one⟩,?_⟩
  intro x hx
  filter_upwards [he x hx] with z hz
  change b (φ z - 1) = 1
  rw [hz,sub_self]
  exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)

/-- Keep the weak solution, and move the change in the medium to the source. -/
theorem Equation.change_source (e : Equation r hr t u g) (hq : ContDiff ℝ ∞ q) :
    ∃ f, Equation q hq t u f ∧
      ∀ x : ℂ × ℂ, q =ᶠ[𝓝 x.1] r → silent t g x → silent t f x := by
  let A := pointwise area (positionValue r hr)
  let B := pointwise area (positionValue q hq)
  let W := B - A
  have selfA : A† = A := pointwise_symm area _ (fun _ => Complex.conj_ofReal _)
  have selfB : B† = B := pointwise_symm area _ (fun _ => Complex.conj_ofReal _)
  have selfW : W† = W := by rw [show W = B - A from rfl,map_sub,selfA,selfB]
  have modW : Moderate t (fun i => W (u i)) :=
    Moderate.act (R:=fun _ => W) (d:=0) e.positive e.solution (norm_nonneg W)
      (fun i => by simp)
  have modf : Moderate t (fun i => g i - W (u i)) := by
    obtain ⟨m,C,hC,h₁⟩ := e.source
    obtain ⟨n,D,hD,h₂⟩ := modW
    refine ⟨m+n,C+D,add_nonneg hC hD,?_⟩
    filter_upwards [h₁,h₂,e.zero.eventually (gt_mem_nhds zero_lt_one)] with i hi hj hs
    have hp := e.positive i
    have hb (j : ℕ) (hj : j ≤ m+n) : (t i ^ j)⁻¹ ≤ (t i^(m+n))⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_of_le_one hp.le hs.le hj)
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (hi.trans (mul_le_mul_of_nonneg_left (hb m (by omega)) hC))
      (hj.trans (mul_le_mul_of_nonneg_left (hb n (by omega)) hD)))
  refine ⟨fun i => g i - W (u i),⟨e.positive,e.anti,e.zero,e.solution,modf,?_⟩,?_⟩
  · intro i j
    have old := e.weak i j
    change inner ℂ (freeDifferential (t i) j - A (insertTest j)) (u i) =
      inner ℂ (insertTest j) (g i) at old
    change inner ℂ (freeDifferential (t i) j - B (insertTest j)) (u i) =
      inner ℂ (insertTest j) (g i - W (u i))
    have adj : inner ℂ (insertTest j) (W (u i)) =
        inner ℂ (W (insertTest j)) (u i) := by
      rw [← adjoint_inner_left,selfW]
    rw [inner_sub_right,← old,adj,← inner_sub_left,show W = B-A from rfl,ContinuousLinearMap.sub_apply]
    congr 1
    abel
  intro x h hx
  apply silent_sub hx
  obtain ⟨V,hV,ho,hm⟩ := mem_nhds_iff.mp (show {z | q z = r z} ∈ 𝓝 x.1 from h)
  apply silent_on ho hm
  intro i
  filter_upwards [Lp.coeFn_sub (B (u i)) (A (u i)),
    pointwise_ae area (positionValue q hq) (u i),
    pointwise_ae area (positionValue r hr) (u i)] with z h₁ h₂ h₃
  intro hz
  change (B (u i) - A (u i)) z = 0
  rw [h₁,Pi.sub_apply]
  change B (u i) z = _ at h₂
  change A (u i) z = _ at h₃
  rw [h₂,h₃]
  change (q (coordinates z) : ℂ) * u i z - (r (coordinates z) : ℂ) * u i z = 0
  rw [show q (coordinates z) = r (coordinates z) from hV hz,sub_self]

/-- Only the transport rule needs a positive index. Ellipticity is local. -/
structure CompactTheory : Prop where
  elliptic : ∀ {q : ℂ → ℝ} {hq : ContDiff ℝ ∞ q} {t u g},
    HasCompactSupport q → tsupport q ⊆ Metric.ball (0:ℂ) 4 →
    Equation q hq t u g → ∀ x : ℂ × ℂ, ‖x.1‖ < 4 → principal q x ≠ 0 →
      silent t g x → silent t u x
  transport : ∀ {q : ℂ → ℝ} {hq : ContDiff ℝ ∞ q} {t u g},
    HasCompactSupport q → tsupport q ⊆ Metric.ball (0:ℂ) 4 → (∀ z, 0 < 1 + q z) →
    Equation q hq t u g → ∀ (γ : ℝ → ℂ × ℂ) (a b : ℝ), a ≤ b →
    (∀ s ∈ Icc a b, HasDerivAt γ (field q (γ s)) s) →
    (∀ s ∈ Icc a b, RegularPoint q t g (γ s)) →
      (silent t u (γ a) ↔ silent t u (γ b))

theorem CompactTheory.interior (h : CompactTheory) : InteriorTheory := by
  constructor
  · intro r hr t u g eqn x hx hp hg
    have mem : x.1 ∈ Metric.ball (0:ℂ) 4 := by simpa using hx
    obtain ⟨χ,hχ,hc,hs,_,hh⟩ := cut_near isCompact_singleton Metric.isOpen_ball
      (singleton_subset_iff.mpr mem)
    have agree : χ * r =ᶠ[𝓝 x.1] r := by
      filter_upwards [hh x.1 (mem_singleton _)] with z hz
      rw [Pi.mul_apply,hz,one_mul]
    obtain ⟨f,e,reg⟩ := eqn.change_source (hχ.mul hr)
    refine h.elliptic hc.mul_right (tsupport_mul_subset_left.trans hs) e x hx ?_
      (reg x agree hg)
    simpa only [principal,agree.eq_of_nhds] using hp
  intro r hr t u g eqn γ a b hab hd hreg
  let K := (fun s => (γ s).1) '' Icc a b
  have hc : IsCompact K := isCompact_Icc.image_of_continuousOn
    (fun s hs => (hd s hs).continuousAt.fst.continuousWithinAt)
  let U := Metric.ball (0:ℂ) 4 ∩ {z | 0 < 1 + r z}
  have ho : IsOpen U := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_const.add hr.continuous))
  have hk : K ⊆ U := by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨h₁,h₂,h₃,_⟩ := hreg s hs
    refine ⟨by simpa using h₁,?_⟩
    change 0 < 1 + r (γ s).1
    rw [← sub_eq_zero.mp h₂]
    exact sq_pos_of_pos (norm_pos_iff.mpr h₃)
  obtain ⟨χ,hχ,hsup,hs,hb,hone⟩ := cut_near hc ho hk
  have agree (s) (h : s ∈ Icc a b) : χ * r =ᶠ[𝓝 (γ s).1] r := by
    filter_upwards [hone _ (mem_image_of_mem _ h)] with z hz
    rw [Pi.mul_apply,hz,one_mul]
  have pos (z) : 0 < 1 + (χ * r) z := by
    rw [Pi.mul_apply]
    by_cases hz : χ z = 0
    · simp [hz]
    have hrz : 0 < 1 + r z := (hs (subset_tsupport χ hz)).2
    have hp := mul_pos ((hb z).1.lt_of_ne (Ne.symm hz)) hrz
    linarith [(hb z).2]
  obtain ⟨f,e,reg⟩ := eqn.change_source (hχ.mul hr)
  refine h.transport hsup.mul_right ((tsupport_mul_subset_left.trans hs).trans inter_subset_left)
    pos e γ a b hab ?_ ?_
  · intro s h
    unfold field
    rw [(agree s h).fderiv_eq]
    exact hd s h
  intro s h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hreg s h
  refine ⟨h₁,?_,h₃,reg _ (agree s h) h₄⟩
  simpa only [principal,(agree s h).eq_of_nhds] using h₂

#print axioms cut_near
#print axioms Equation.change_source
#print axioms CompactTheory.interior
end Helmholtz.Instability.P1HS.Cone.PhysicalPropagation
end
