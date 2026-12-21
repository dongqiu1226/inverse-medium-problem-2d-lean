import NextA3Radial

/-! A uniform translation bound at scale t. Integrate on both support
disks, so neither a lower bound for t nor a relation between t and the
displacement is needed. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic.Poisson
open Set Filter MeasureTheory Metric
open scoped Real Topology ContDiff

def action (u : Plane → ℂ) (b : ℝ → ℝ) (x : Plane) (t : ℝ) :=
  ∫ z, u z * W b x t z

variable {b : ℝ → ℝ} {t r A : ℝ} {x y z : Plane} {u : Plane → ℂ}

theorem Profile.lip (hb : Profile b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y z : Plane, ∀ t : ℝ, 0 < t →
      ‖W b y t z - W b x t z‖ ≤ L/t*‖y-x‖ := by
  let g := W b 0 1
  have hg : Test g := hb.test one_pos 0
  have hc : Continuous (fderiv ℝ g) := hg.1.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ g) := hg.2.fderiv ℝ
  obtain ⟨L,hL⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  have h (v w : Plane) : ‖g v-g w‖ ≤ max L 0*‖v-w‖ := by
    apply (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg.1.differentiable (by simp) z) _ (mem_univ w) (mem_univ v)
    intro z _
    by_cases hz : z ∈ tsupport (fderiv ℝ g)
    · exact (hL z hz).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
    exact le_max_right _ _
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro x y z t ht
  have E (p : Plane) : W b p t z = g (t⁻¹ • (z-p)) := by
    simp [g,W,q,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_eq_mul_inv,mul_comm]
  rw [E y,E x]
  refine (h _ _).trans_eq ?_
  rw [← smul_sub,show z-y-(z-x) = x-y by abel,norm_smul,norm_sub_rev x y,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  ring

theorem inner_disk (hr : 0 < r) (hy : ‖y-x‖ ≤ r/2) (hs : t ≤ r/4) :
    closedBall y t ⊆ ball x r := by
  intro w hw
  rw [mem_ball]
  have h := dist_triangle w y x
  rw [mem_closedBall] at hw
  rw [← dist_eq_norm] at hy
  linarith

def cap (x : Plane) (t D : ℝ) := (closedBall x t).indicator (fun _ => D)

theorem cap_int (x : Plane) (t D : ℝ) : Integrable (cap x t D) volume :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _))

def area₁ := volume.real (closedBall (0 : Plane) 1)

theorem cap_mass (x : Plane) (ht : 0 < t) (D : ℝ) :
    (∫ z, cap x t D z) = t^2 * area₁ * D := by
  rw [cap,integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
    Measure.real,Measure.addHaar_closedBall _ _ ht.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht.le _),area₁,Measure.real,
    Measure.addHaar_closedBall _ _ zero_le_one]
  simp [area₁,Measure.real,Plane]

theorem Profile.int (hb : Profile b) (hu : Continuous u) (ht : 0 < t) (x : Plane) :
    Integrable (fun z => u z * W b x t z) volume :=
  (hu.mul (hb.reg _ _).continuous).integrable_of_hasCompactSupport
    (hb.test ht x).2.mul_left

def Cost (b : ℝ → ℝ) (D : ℝ) :=
  ∀ {u : Plane → ℂ} {x y : Plane} {r t A : ℝ}, Continuous u → 0 < r →
    ‖y-x‖ ≤ r/2 → 0 < t → t ≤ r/4 → 0 ≤ A →
    (∀ z ∈ ball x r, ‖u z‖ ≤ A) →
    ‖action u b y t-action u b x t‖ ≤ A*D*t*‖y-x‖

theorem Profile.cost (hb : Profile b) : ∃ D : ℝ, 0 ≤ D ∧ Cost b D := by
  obtain ⟨L,hL,hl⟩ := hb.lip
  have ha : 0 ≤ area₁ := ENNReal.toReal_nonneg
  refine ⟨2*area₁*L,by positivity,?_⟩
  intro u x y r t A hu hr hy ht hs hA ha'
  let P := A*(L/t*‖y-x‖)
  have hp : 0 ≤ P := by unfold P; positivity
  have h₀ : ‖x-x‖ ≤ r/2 := by simpa using (half_pos hr).le
  have bound (z : Plane) (hz : z ∈ ball x r) :
      ‖u z*W b y t z-u z*W b x t z‖ ≤ P := by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (ha' z hz) (hl x y z t ht) (norm_nonneg _) hA
  rw [action,action,← integral_sub (hb.int hu ht y) (hb.int hu ht x)]
  refine (norm_integral_le_of_norm_le ((cap_int x t P).add (cap_int y t P)) ?_).trans_eq ?_
  · refine Eventually.of_forall fun z => ?_
    simp only [Pi.add_apply,cap]
    by_cases hx : z ∈ closedBall x t
    · have h := bound z (inner_disk hr h₀ hs hx)
      rw [indicator_of_mem hx]
      refine h.trans (le_add_of_nonneg_right ?_)
      by_cases hz : z ∈ closedBall y t
      · rw [indicator_of_mem hz]; exact hp
      · rw [indicator_of_notMem hz]
    rw [indicator_of_notMem hx,zero_add]
    by_cases hz : z ∈ closedBall y t
    · rw [indicator_of_mem hz]
      exact bound z (inner_disk hr hy hs hz)
    rw [indicator_of_notMem hz,hb.vanish ht hx,hb.vanish ht hz]
    simp
  · change (∫ z, cap x t P z + cap y t P z) = _
    rw [integral_add (cap_int x t P) (cap_int y t P),cap_mass x ht,cap_mass y ht]
    unfold P
    field_simp <;> ring

end Helmholtz.Nontrapping.ShellGain.Elliptic.Poisson
end
