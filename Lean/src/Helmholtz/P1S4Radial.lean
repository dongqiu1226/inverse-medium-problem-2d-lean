import Helmholtz.P1S4Circle

/-! Lemma 4.4, C. Exact polar and energy substitutions for the
frozen Fourier integral, with unnormalized angular measure. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.P1S4Circle
open scoped Real
namespace Helmholtz.P1S4Radial

def ray (r θ : ℝ) : Plane := coord.symm (circleMap 0 r θ)

theorem ray_norm (r θ : ℝ) : ‖ray r θ‖ = |r| := by
  rw [ray,LinearIsometryEquiv.norm_map,norm_circleMap_zero]

theorem ray_continuous : Continuous (fun p : ℝ × ℝ => ray p.1 p.2) := by
  unfold ray circleMap
  exact coord.symm.continuous.comp (by fun_prop)

theorem polar (f : Plane → ℂ) (hf : Continuous f) (hk : HasCompactSupport f) :
    ∫ ξ, f ξ = ∫ r in Ioi (0 : ℝ), (r:ℂ) *
      ∫ θ in Ioc (-π) π, f (ray r θ) := by
  let G : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * f (ray p.1 p.2)
  have hg : Continuous G := (Complex.continuous_ofReal.comp continuous_fst).mul
    (hf.comp ray_continuous)
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.exists_norm_le
  have hi : IntegrableOn G (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume) := by
    apply IntegrableOn.of_inter_support (measurableSet_Ioi.prod measurableSet_Ioo)
    refine (hg.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0:ℝ)) (b := R)).prod
        (isCompact_Icc (a := -π) (b := π)))).mono_set ?_
    intro p hp
    have hu : f (ray p.1 p.2) ≠ 0 := by
      intro he
      exact hp.2 (by simp [G,he])
    have hb := hR _ (subset_tsupport f hu)
    rw [ray_norm] at hb
    exact ⟨⟨le_of_lt hp.1.1,(le_abs_self _).trans hb⟩,
      le_of_lt hp.1.2.1,le_of_lt hp.1.2.2⟩
  have h := Complex.integral_comp_polarCoord_symm (fun z => f (coord.symm z))
  rw [coord.symm.measurePreserving.integral_comp coord.symm.toHomeomorph.measurableEmbedding] at h
  have he : (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, G p ∂volume.prod volume) = ∫ ξ, f ξ := by
    refine Eq.trans ?_ h
    change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, G p ∂volume.prod volume) =
      ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
        p.1 • f (coord.symm (Complex.polarCoord.symm p)) ∂volume.prod volume
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p _
    simp [G,ray,circleMap,Complex.exp_ofReal_mul_I,Complex.real_smul]
  rw [← he,setIntegral_prod G hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  dsimp only
  rw [integral_Ioc_eq_integral_Ioo,← integral_const_mul]

theorem radial {m : ℝ} (hm : 0 < m) (f : ℝ → ℂ) :
    (∫ r in Ioi (0:ℝ), (r : ℂ) * f r) =
      ∫ E in Ioi (0:ℝ), ((m:ℂ)/2) * f (Real.sqrt (m*E)) := by
  let e : ℝ → ℝ := fun r => r^2/m
  have hder : ∀ r ∈ Ioi (0:ℝ), HasDerivWithinAt e (2*r/m) (Ioi 0) r := by
    intro r _
    simpa [e] using (((hasDerivAt_id' r).pow 2).div_const m).hasDerivWithinAt
  have hi : InjOn e (Ioi 0) := by
    intro r hr s hs he
    exact (sq_eq_sq₀ (le_of_lt hr) (le_of_lt hs)).mp
      ((div_left_inj' hm.ne').mp he)
  have hsur : e '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact div_pos (sq_pos_of_pos hr) hm
    · intro ht
      refine ⟨Real.sqrt (m*t),Real.sqrt_pos.mpr (mul_pos hm ht),?_⟩
      exact (div_eq_iff hm.ne').mpr ((Real.sq_sqrt (mul_pos hm ht).le).trans (mul_comm _ _))
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hi
    (fun E => ((m:ℂ)/2) * f (Real.sqrt (m*E)))
  rw [hsur] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  have he : m * e r = r^2 := mul_div_cancel₀ _ hm.ne'
  dsimp only
  rw [he,Real.sqrt_sq hr'.le,abs_of_pos (by positivity),Complex.real_smul]
  have hn := Complex.ofReal_ne_zero.mpr hm.ne'
  push_cast
  field_simp

def shell (m : ℝ) (f : Plane → ℂ) (E : ℝ) : ℂ :=
  ((m:ℂ)/2) * ∫ θ in Ioc (-π) π, f (ray (Real.sqrt (m*E)) θ)

theorem shell_integral {m : ℝ} (hm : 0 < m)
    (f : Plane → ℂ) (hf : Continuous f) (hk : HasCompactSupport f) :
    ∫ ξ, f ξ = ∫ E in Ioi (0:ℝ), shell m f E := by
  rw [polar _ hf hk]
  exact radial hm (fun r => ∫ θ in Ioc (-π) π, f (ray r θ))

#print axioms ray_norm
#print axioms ray_continuous
#print axioms polar
#print axioms radial
#print axioms shell_integral
end Helmholtz.P1S4Radial
end
