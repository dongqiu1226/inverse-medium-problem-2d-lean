import WFC1FinishDecay

/-! Fibre infinity for local solutions with an L² residual. Only
an L² tail is used. We never ask for a Schwartz estimate on a weak
residual. The radius may depend on the point and is chosen before
applying the wavefront test. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
variable {t : ℕ → ℝ} {u v : ℕ → Waves area} {z : ℂ} {A : Op ℂ LocalOp}

def outside (φ : C(ℂ,ℝ)) (R h : ℝ) (w : Waves area) :=
  ∫ ξ in (Metric.closedBall (0:ℂ) R)ᶜ, power φ h w ξ

def TightAt (t : ℕ → ℝ) (u : ℕ → Waves area) (z : ℂ) :=
  ∃ r : ℝ, 0 < r ∧ ∃ R : ℝ, ∀ T ≥ R,
    ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.closedBall z r →
        Negligible t (fun n => outside φ T (t n) (u n))

theorem outside_sub (φ : C(ℂ,ℝ)) (R : ℝ) {h : ℝ} (hh : 0 < h)
    (u v : Waves area) :
    ‖outside φ R h (u-v)‖ ≤ 2 * (outside φ R h u + outside φ R h v) := by
  have hu := (local_power φ hh u).1
  have hv := (local_power φ hh v).1
  have hsub := (local_power φ hh (u-v)).1
  have hp : 0 ≤ outside φ R h (u-v) := integral_nonneg fun _ => sq_nonneg _
  rw [Real.norm_of_nonneg hp]
  unfold outside
  rw [← integral_add hu.integrableOn hv.integrableOn,← integral_const_mul]
  apply integral_mono hsub.integrableOn ((hu.add hv).const_mul (2:ℝ)).integrableOn
  intro ξ
  simp only [Pi.add_apply,power,sample,inner_sub_right]
  have hm := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
    (inner ℂ (embed area (probe φ h ξ)) u) (inner ℂ (embed area (probe φ h ξ)) v)) 2
  nlinarith only [hm,sq_nonneg (‖inner ℂ (embed area (probe φ h ξ)) u‖ -
    ‖inner ℂ (embed area (probe φ h ξ)) v‖)]

theorem TightAt.sub (ht : ∀ n, 0 < t n) (hu : TightAt t u z) (hv : TightAt t v z) :
    TightAt t (fun n => u n-v n) z := by
  obtain ⟨r,hr,R,hR⟩ := hu
  obtain ⟨s,hs,S,hS⟩ := hv
  refine ⟨min r s,lt_min hr hs,max R S,?_⟩
  intro T hT φ hφ hc h
  have h₁ := hR T ((le_max_left _ _).trans hT) φ hφ hc
    (h.trans (Metric.closedBall_subset_closedBall (min_le_left _ _)))
  have h₂ := hS T ((le_max_right _ _).trans hT) φ hφ hc
    (h.trans (Metric.closedBall_subset_closedBall (min_le_right _ _)))
  exact rapid_le (rapid_left ht (mod_const t (2:ℝ)) (h₁.add h₂))
    (fun n => outside_sub φ T (ht n) _ _)

theorem inside_mass {φ : C(ℂ,ℝ)} {R h C : ℝ} (hh : 0 < h)
    {v : Waves area} (hs : ∀ ξ ∈ Metric.closedBall (0:ℂ) R, ‖sample φ h ξ v‖ ≤ C) :
    (2*π*h)^2 * ‖spatial φ v‖^2 ≤
      volume.real (Metric.closedBall (0:ℂ) R) * C^2 + outside φ R h v := by
  have hi := local_power φ hh v
  have hm : MeasurableSet (Metric.closedBall (0:ℂ) R) := Metric.isClosed_closedBall.measurableSet
  rw [← hi.2,← integral_add_compl hm hi.1]
  refine add_le_add ?_ le_rfl
  have hconst : IntegrableOn (fun _ : ℂ => C^2) (Metric.closedBall (0:ℂ) R) volume :=
    integrableOn_const (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne
  have hb := setIntegral_mono_on hi.1.integrableOn hconst hm
    (fun ξ hξ => pow_le_pow_left₀ (norm_nonneg _) (hs ξ hξ) 2)
  rwa [setIntegral_const,smul_eq_mul] at hb

theorem TightAt.quiet (ht : ∀ n, 0 < t n) (ha : StrictAnti t)
    (hz : Tendsto t atTop (𝓝 0)) (loc : Localization A) (hu : Moderate t u)
    (hd : ‖z‖ < 4) (h : TightAt t u z) (hw : ∀ ξ, (z,ξ) ∉ WF A t u) :
    Quiet t u z := by
  obtain ⟨r,hr,R,hR⟩ := h
  obtain ⟨s,hs,hwin⟩ := uniform_window ht ha hz loc hu hd (isCompact_closedBall (0:ℂ) R)
    (fun ξ _ => hw ξ)
  refine ⟨min r (s/2),lt_min hr (half_pos hs),?_⟩
  intro φ hφ hc hs' d
  obtain ⟨C,hC⟩ := hwin φ hφ hc (((subset_tsupport φ).trans hs').trans
    (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hs)))) (d+1)
  obtain ⟨D,hD⟩ := hR R le_rfl φ hφ hc
    (hs'.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))) ((d+1)*2)
  let B := volume.real (Metric.closedBall (0:ℂ) R)*C^2 + |D|
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨Real.sqrt B/(2*π),?_⟩
  filter_upwards [hC,hD] with n hn hn'
  have hp := ht n
  have he : (2*π*t n)^2 * ‖spatial φ (u n)‖^2 ≤ B * (t n^(d+1))^2 := by
    refine (inside_mass hp hn).trans ?_
    refine (add_le_add le_rfl (((le_abs_self _).trans hn').trans
      (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)))).trans_eq ?_
    rw [pow_mul]
    unfold B
    ring
  have hsqrt : (2*π*t n) * ‖spatial φ (u n)‖ ≤ Real.sqrt B * t n^(d+1) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow,mul_pow (Real.sqrt B),Real.sq_sqrt hb]
  apply le_of_mul_le_mul_left _ (show 0 < 2*π*t n by positivity)
  refine hsqrt.trans_eq ?_
  rw [pow_succ]
  field_simp <;> ring

#print axioms TightAt.quiet
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
