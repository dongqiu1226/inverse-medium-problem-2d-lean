import WFC1FinishWide

/-! Uniform choice of the exterior radius. The Schwartz bound at
infinity may give a radius depending on the spatial multiplier. Cover
the intervening compact annulus by finite-frequency wavefront tests
before integrating. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
variable {t : ℕ → ℝ} {z : ℂ} {u : ℕ → Waves area} {A : Op ℂ LocalOp}

theorem outside_weighted {h C R : ℝ} (hh : 0 < h) (φ : C(ℂ,ℝ)) (v : Waves area)
    (he : ∀ ξ : ℂ, R < ‖ξ‖ → ‖sample φ h ξ v‖ * (1+‖ξ‖)^2 ≤ C) :
    ‖outside φ R h v‖ ≤ C^2 * ∫ ξ, massWeight ξ := by
  let D := (Metric.closedBall (0:ℂ) R)ᶜ
  have hi := (local_power φ hh v).1
  have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet.compl
  have hv : ∀ ξ ∈ D, power φ h v ξ ≤ C^2*massWeight ξ := by
    intro ξ hξ
    have ht : R < ‖ξ‖ := by simpa [D,Metric.mem_closedBall] using hξ
    rw [power,massWeight,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have hp := pow_le_pow_left₀ (by positivity) (he ξ ht) 2
    rwa [mul_pow,← pow_mul,show (2:ℕ)*2 = 4 by rfl] at hp
  have hl := setIntegral_mono_on hi.integrableOn (weight_summable.const_mul (C^2)).integrableOn hD hv
  have hm := setIntegral_le_integral (weight_summable.const_mul (C^2))
    (Eventually.of_forall fun ξ => by unfold massWeight; positivity) (s:=D)
  conv_rhs at hm => rw [integral_const_mul]
  have hp : 0 ≤ outside φ R h v := integral_nonneg fun _ => sq_nonneg _
  rw [Real.norm_of_nonneg hp]
  exact hl.trans hm

theorem tight_of_compact (ht : ∀ n, 0 < t n) (ha : StrictAnti t)
    (hz : Tendsto t atTop (𝓝 0)) (loc : Localization A)
    (hu : Moderate t u) (tail : OffWindow.Tail t u)
    (hs : ∀ x ∈ WF A t u, ‖x.1‖ < 4 → ‖x.2‖ ≤ 5) (hd : ‖z‖ < 4) :
    TightAt t u z := by
  have h0 : z ∈ Metric.ball (0:ℂ) 4 := by simpa [Metric.mem_ball] using hd
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Metric.isOpen_ball.mem_nhds h0)
  refine ⟨r,hr,6,?_⟩
  intro T hT φ hφ hc hφ' d
  have hδ := hφ'.trans hsub
  obtain ⟨R,H⟩ := tail φ hφ hc hδ
  let V := Metric.closedBall (0:ℂ) R ∩ {ξ | T ≤ ‖ξ‖}
  have hV : IsCompact V := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_id.norm)
  have hdis (x : ℂ) (hx : x ∈ tsupport φ) (ξ : ℂ) (hξ : ξ ∈ V) : (x,ξ) ∉ WF A t u := by
    intro hw
    have hp : ‖ξ‖ ≤ 5 := hs (x,ξ) hw (by simpa [Metric.mem_ball] using hδ hx)
    exact (show (5:ℝ)<6 by norm_num).not_ge (hT.trans (hξ.2.trans hp))
  obtain ⟨C,hC⟩ := compact_samples ht ha hz loc hu hV φ hφ hc hδ hdis d
  obtain ⟨D,hD⟩ := H (d+2)
  let B := max (|C| * (1+|R|)^2) |D|
  have hb : 0 ≤ B := (abs_nonneg D).trans (le_max_right _ _)
  have hm : 0 ≤ ∫ ξ, massWeight ξ := integral_nonneg fun _ => by unfold massWeight; positivity
  refine ⟨B^2 * ∫ ξ, massWeight ξ,?_⟩
  filter_upwards [hC,hD,hz.eventually (gt_mem_nhds zero_lt_one)] with n hh hg hn
  have hp := ht n
  have h₁ : t n ≤ 1 := hn.le
  have hbound (ξ : ℂ) (hξ : T < ‖ξ‖) :
      ‖sample φ (t n) ξ (u n)‖ * (1+‖ξ‖)^2 ≤ B*t n^d := by
    rcases le_total ‖ξ‖ R with h|h
    · have he : ξ ∈ V := ⟨by simpa [Metric.mem_closedBall] using h,hξ.le⟩
      calc
        _ ≤ |C| * t n^d * (1+|R|)^2 := mul_le_mul
          ((hh ξ he).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
          (pow_le_pow_left₀ (by positivity) (by linarith [le_abs_self R]) 2)
          (by positivity) (by positivity)
        _ = |C| * (1+|R|)^2 * t n^d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc
      _ ≤ ‖sample φ (t n) ξ (u n)‖ * (1+‖ξ‖)^(d+2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀
          (le_add_of_nonneg_right (norm_nonneg _)) (by omega)) (norm_nonneg _)
      _ ≤ D*t n^(d+2) := hg ξ h
      _ ≤ B*t n^d := mul_le_mul ((le_abs_self _).trans (le_max_right _ _))
        (pow_le_pow_of_le_one hp.le h₁ (by omega)) (by positivity) hb
  refine (outside_weighted hp φ _ hbound).trans ?_
  rw [mul_pow,← pow_mul,mul_right_comm (B^2) (t n ^ (d*2))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le h₁ (by omega)) (by positivity)

#print axioms tight_of_compact
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
