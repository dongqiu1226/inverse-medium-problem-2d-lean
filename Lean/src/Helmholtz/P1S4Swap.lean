import Helmholtz.P1S4Rotate

/-! Lemma 4.4, C. A second substitution, ζ = ξ + η, using the
relative angle. All changes of integration order are justified on
bounded supports. At the potentially singular angle the integrand
vanishes on a full neighborhood. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Data Helmholtz.P1S4Circle
open scoped Real
namespace Helmholtz.P1S4Radial

def before (f g : Plane → ℂ) (r : ℝ) (p : Plane × ℝ) :=
  f p.1 * g (rotate p.1 r p.2)

def after (f g : Plane → ℂ) (r : ℝ) (p : Plane × ℝ) :=
  (‖circleMap 1 r p.2‖^2)⁻¹ •
    (f (param p.1 r p.2) * g (p.1 - param p.1 r p.2))

theorem exchange {H : Plane × ℝ → ℂ} {R : ℝ}
    (hc : Continuous H) (hb : ∀ ξ t, H (ξ,t) ≠ 0 → ‖ξ‖ ≤ R) :
    (∫ ξ, ∫ t in Ioc (-π) π, H (ξ,t)) = ∫ t in Ioc (-π) π, ∫ ξ, H (ξ,t) := by
  have hi : IntegrableOn H (univ ×ˢ Ioc (-π) π) (volume.prod volume) := by
    apply IntegrableOn.of_inter_support (MeasurableSet.univ.prod measurableSet_Ioc)
    refine (hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall (0:Plane) R).prod
        (isCompact_Icc (a := -π) (b := π)))).mono_set ?_
    intro p hp
    refine ⟨?_,hp.1.2.1.le,hp.1.2.2⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb p.1 p.2 hp.2
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at hi
  exact integral_integral_swap (f := fun ξ θ => H (ξ,θ)) hi

variable {f g : Plane → ℂ} {l R b : ℝ}

def Separated (f g : Plane → ℂ) (b : ℝ) :=
  ∀ ξ η, f ξ ≠ 0 → g η ≠ 0 → b ≤ ‖ξ+η‖

theorem active_after (hf : Annular f l R) (hg : Annular g l R)
    (hsep : Separated f g b) (hR : 0 < R) (r : ℝ) (p : Plane × ℝ)
    (ha : after f g r p ≠ 0) :
    b/R ≤ ‖circleMap 1 r p.2‖ ∧ ‖p.1‖ ≤ 2*R := by
  let ξ := param p.1 r p.2
  have hu : circleMap 1 r p.2 ≠ 0 := fun he => ha (by simp [after,he])
  have h₁ : f ξ ≠ 0 := fun he => ha (by simp [after,← show ξ = param p.1 r p.2 from rfl,he])
  have h₂ : g (p.1 - ξ) ≠ 0 := fun he => ha (by simp [after,← show ξ = param p.1 r p.2 from rfl,he])
  have hξ := (hf.support ξ h₁).2
  have hη := (hg.support _ h₂).2
  have h := hsep ξ _ h₁ h₂
  rw [add_sub_cancel] at h
  have he : coord ξ = coord p.1 / circleMap 1 r p.2 := coord.apply_symm_apply _
  have hq := congrArg norm ((eq_div_iff hu).mp he)
  rw [norm_mul,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at hq
  have hz := norm_add_le ξ (p.1-ξ)
  rw [add_sub_cancel] at hz
  refine ⟨(div_le_iff₀ hR).mpr (h.trans (hq.symm.le.trans ?_)),?_⟩
  · rw [mul_comm ‖ξ‖]
    exact mul_le_mul_of_nonneg_left hξ (norm_nonneg _)
  · linarith only [hz,hξ,hη]

theorem continuous_after (hf : Annular f l R) (hg : Annular g l R)
    (hsep : Separated f g b) (hb : 0 < b) (hR : 0 < R) (r : ℝ) :
    Continuous (after f g r) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hc : Continuous (fun q : Plane × ℝ => circleMap 1 r q.2) :=
    (continuous_circleMap _ _).comp continuous_snd
  by_cases hu : circleMap 1 r p.2 = 0
  · have hp : ‖circleMap 1 r p.2‖ < b/R := by rw [hu,norm_zero]; exact div_pos hb hR
    have he : ∀ᶠ q : Plane × ℝ in 𝓝 p, ‖circleMap 1 r q.2‖ < b/R :=
      hc.continuousAt.norm.preimage_mem_nhds (Iio_mem_nhds hp)
    refine (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [he] with q hq
    by_contra hne
    exact hq.not_ge (active_after hf hg hsep hR r q hne).1
  · have hv : ContinuousAt (fun q : Plane × ℝ => param q.1 r q.2) p :=
      coord.symm.continuous.continuousAt.comp
        ((coord.continuous.comp continuous_fst).continuousAt.div hc.continuousAt hu)
    have hd := ((hc.continuousAt (x := p)).norm.pow 2).inv₀
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))
    exact hd.smul ((hf.smooth.continuous.continuousAt.comp hv).mul
      (hg.smooth.continuous.continuousAt.comp (continuousAt_fst.sub hv)))

theorem substitution (hsep : Separated f g b) (hb : 0 < b) (r θ : ℝ) :
    (∫ ξ, before f g r (ξ,θ)) = ∫ ζ, after f g r (ζ,θ) := by
  let D := circleMap 1 r θ
  by_cases hu : D = 0
  · have he (ξ : Plane) : before f g r (ξ,θ) = 0 := by
      by_contra h
      have h₁ : f ξ ≠ 0 := fun he => h (by simp [before,he])
      have h₂ : g (rotate ξ r θ) ≠ 0 := fun he => h (by simp [before,he])
      have hk := hsep _ _ h₁ h₂
      rw [← coord.norm_map,sum_coord,show circleMap 1 r θ = 0 from hu,zero_mul,norm_zero] at hk
      exact hb.not_ge hk
    simp [he,after,show circleMap 1 r θ = 0 from hu]
  · let G := fun ζ => f (param ζ r θ) * g (ζ - param ζ r θ)
    have he (ξ : Plane) : before f g r (ξ,θ) = G (coord.symm (D * coord ξ)) := by
      have he' : coord.symm (D * coord ξ) = ξ + rotate ξ r θ := by
        unfold D
        rw [← sum_coord,LinearIsometryEquiv.symm_apply_apply]
      rw [he']
      simp [G,undo hu,before]
    simp_rw [he]
    rw [similarity D G]
    exact (integral_smul _ _).symm

#print axioms exchange
#print axioms active_after
#print axioms continuous_after
#print axioms substitution
end Helmholtz.P1S4Radial
end
