import HourFKernel
import RealGenerator

/-! The Wigner midpoint formula and the two triangular changes
of variables. All exchanges below are on compact supports. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace

variable {a : Slice ℂ}

theorem atom_continuous (ha : Continuous a) (hk : HasCompactSupport a) (t : ℝ) :
    Continuous (Function.uncurry (atom t a)) := by
  let f (p : ℂ × ℂ) (ξ : ℂ) := (a (mid p.1 p.2,ξ):ℂ) * plane t (p.2-p.1) ξ
  have hc : Continuous (Function.uncurry f) := by
    have hm : Continuous (fun q : (ℂ × ℂ) × ℂ => (mid q.1.1 q.1.2,q.2)) := by unfold mid; fun_prop
    have hp : Continuous (fun q : (ℂ × ℂ) × ℂ => plane t (q.1.2-q.1.1) q.2) := by unfold plane osc; fun_prop
    exact (Complex.continuous_ofReal.comp (ha.comp hm)).mul hp
  let K := Prod.snd '' tsupport a
  have hK : IsCompact K := hk.isCompact.image continuous_snd
  have he (p : ℂ × ℂ) : (∫ ξ in K, f p ξ) = atom t a p.1 p.2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro ξ hξ
    have hz : a (mid p.1 p.2,ξ) = 0 := by
      by_contra h
      exact hξ ⟨_,subset_tsupport _ h,rfl⟩
    simp [f,hz]
  have h := continuous_parametric_integral_of_continuous (μ:=volume) hc hK
  simp_rw [he] at h
  exact h

theorem weyl_continuous (ha : Continuous a) (hk : HasCompactSupport a) (t : ℝ) :
    Continuous (Function.uncurry (weylKernel t a)) :=
  (continuous_const (y := normalization t)).smul (atom_continuous ha hk t)

theorem midpoint_pair (z y : ℂ) :
    mid (z-(2:ℝ)⁻¹ • y) (z+(2:ℝ)⁻¹ • y) = z ∧
      (z+(2:ℝ)⁻¹ • y)-(z-(2:ℝ)⁻¹ • y) = y := by
  unfold mid
  constructor
  · rw [show z - (2:ℝ)⁻¹ • y + (z + (2:ℝ)⁻¹ • y) = z + z by abel,
      smul_add,← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]
  · rw [show z + (2:ℝ)⁻¹ • y - (z - (2:ℝ)⁻¹ • y) =
        (2:ℝ)⁻¹ • y + (2:ℝ)⁻¹ • y by abel,
      ← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]

theorem shear (F : ℂ → ℂ → ℂ) (hc : Continuous (Function.uncurry F))
    (hk : HasCompactSupport (Function.uncurry F)) :
    (∫ z, ∫ y, F (z-(2:ℝ)⁻¹ • y) (z+(2:ℝ)⁻¹ • y)) = ∫ x, ∫ b, F x b := by
  let G := fun z y : ℂ => F (z-(2:ℝ)⁻¹ • y) (z+(2:ℝ)⁻¹ • y)
  let H := fun y x : ℂ => F x (x+y)
  let K := tsupport (Function.uncurry F)
  have hK : IsCompact K := hk
  have hg : Integrable (Function.uncurry G) (volume.prod volume) := by
    have h : Continuous (Function.uncurry G) := hc.comp
      (show Continuous (fun p : ℂ × ℂ =>
        (p.1-(2:ℝ)⁻¹ • p.2,p.1+(2:ℝ)⁻¹ • p.2)) by fun_prop)
    apply h.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hK.image
      (show Continuous (fun p : ℂ × ℂ => (mid p.1 p.2,p.2-p.1)) by unfold mid; fun_prop))
    rintro ⟨z,y⟩ hz
    refine ⟨(z-(2:ℝ)⁻¹ • y,z+(2:ℝ)⁻¹ • y),subset_tsupport _ hz,?_⟩
    exact Prod.ext (midpoint_pair z y).1 (midpoint_pair z y).2
  have hh : Integrable (Function.uncurry H) (volume.prod volume) := by
    have h : Continuous (Function.uncurry H) := hc.comp
      (show Continuous (fun p : ℂ × ℂ => (p.2,p.2+p.1)) by fun_prop)
    apply h.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hK.image
      (show Continuous (fun p : ℂ × ℂ => (p.2-p.1,p.1)) by fun_prop))
    rintro ⟨y,x⟩ hy
    refine ⟨(x,x+y),subset_tsupport _ hy,?_⟩
    simp
  have ht (y : ℂ) : (∫ z, G z y) = ∫ x, H y x := by
    rw [← integral_add_right_eq_self (fun z => G z y) ((2:ℝ)⁻¹ • y)]
    apply integral_congr_ae
    filter_upwards with x
    unfold G H
    rw [add_sub_cancel_right,add_assoc,← add_smul,
      show (2:ℝ)⁻¹+2⁻¹ = 1 by norm_num,one_smul]
  change (∫ z, ∫ y, G z y) = _
  rw [integral_integral_swap hg]
  simp_rw [ht]
  rw [integral_integral_swap hh]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_add_left_eq_self (F x) x

theorem wigner_atom (ha : Continuous a) (hk : HasCompactSupport a)
    (f g : CompactTest) (t : ℝ) (z : ℂ) :
    (∫ ξ, (a (z,ξ):ℂ) * wigner f g z t ξ) =
      ∫ y, atom t a (z-(2:ℝ)⁻¹ • y) (z+(2:ℝ)⁻¹ • y) * window f g z y := by
  let F := fun ξ y : ℂ => (a (z,ξ):ℂ) * (plane t y ξ * window f g z y)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hw := (window_smooth f g z).continuous
    have hc : Continuous (Function.uncurry F) := by
      unfold F Function.uncurry plane osc
      exact (Complex.continuous_ofReal.comp (ha.comp (show Continuous (fun q : ℂ × ℂ => (z,q.1)) from continuous_const.prodMk continuous_fst))).mul
        ((by unfold plane osc; fun_prop : Continuous (fun p : ℂ × ℂ => plane t p.2 p.1)).mul (hw.comp (show Continuous (@Prod.snd ℂ ℂ) from continuous_snd)))
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      ((hk.isCompact.image continuous_snd).prod (window_compact f g z).isCompact)
    rintro ⟨ξ,y⟩ h
    change (a (z,ξ):ℂ)*(plane t y ξ * window f g z y) ≠ 0 at h
    refine ⟨⟨(z,ξ),subset_tsupport a ?_,rfl⟩,subset_tsupport _ (right_ne_zero_of_mul
      (right_ne_zero_of_mul h))⟩
    exact fun he => left_ne_zero_of_mul h (by rw [he,Complex.ofReal_zero])
  simp only [wigner,oscillatory,← integral_const_mul]
  change (∫ ξ, ∫ y, F ξ y) = _
  rw [integral_integral_swap hF]
  apply integral_congr_ae
  filter_upwards with y
  rw [atom,(midpoint_pair z y).1,(midpoint_pair z y).2,← integral_mul_const]
  simp only [F,mul_assoc]

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
