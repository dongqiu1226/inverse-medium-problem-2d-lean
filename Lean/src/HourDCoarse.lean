import HourTraceRows
import HourAGradient
import Helmholtz.P1S4RowLip

/-! Polynomial bounds used before the pointwise angular estimate.
Only the volume representation and the synthesis estimate on the
physical disk are used. In particular no angular row bound enters. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate ContDiff
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control (Eligible freeImage)
open Helmholtz.Optimality.AngularParity.Disk.Wide (diskMass)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (Bounds)
open Helmholtz.Nontrapping.ShellGain.Elliptic (PoissonGradient PoissonOn)
namespace Helmholtz.HourD

variable {H : Profile} {m : Medium} {G : Set Medium} {D : Operators}
  {a b h k k₀ J M L S P : ℝ}

theorem polynomial_row (c : ClassicalFacts H) (hS : 0 < S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k → ∀ x : Plane, ∀ f : Space,
      ‖freeImage H S k f x‖ ≤ k^2*C*‖f‖ := by
  let A := ‖H 0 0‖^2
  let B := (∫ _y, A ∂volDisk S) + S*diskMass/4
  refine ⟨Real.sqrt B,Real.sqrt_nonneg _,?_⟩
  intro k hk x f
  have hp := zero_lt_one.trans_le hk
  have hm : Measurable (fun y => freqKernel H k (x,y)) :=
    (freqKernel_meas c.relations hp).comp (measurable_const.prodMk measurable_id)
  have hi := row_square c.nicholson c.relations hS hp x
  obtain ⟨_,he⟩ := disk_apply hm hi f
  obtain ⟨hi',hs⟩ := scaled_singular hS x
  have hB : 0 ≤ B := add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
    (div_nonneg ((integral_nonneg fun _ => by positivity).trans hs) (by norm_num))
  have ht : (∫ y, ‖freqKernel H k (x,y)‖^2 ∂volDisk S) ≤ k^4*B := by
    calc
      _ ≤ ∫ y, k^4 * (A + ‖x-y‖⁻¹/4) ∂volDisk S := by
        refine integral_mono hi (((integrable_const A).add (hi'.div_const 4)).const_mul _) ?_
        intro y
        refine (freqKernel_bound c.nicholson hp le_rfl (x,y)).trans ?_
        unfold kernelEnvelope
        dsimp only
        rw [mul_add]
        apply add_le_add le_rfl
        have h' : k^3 ≤ k^4 := by
          rw [show (4:ℕ) = 3+1 by decide,pow_succ]
          exact le_mul_of_one_le_right (by positivity) hk
        linarith [mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ ‖x-y‖⁻¹)]
      _ ≤ _ := by
        rw [integral_const_mul,integral_add (integrable_const A) (hi'.div_const 4),integral_div]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (div_le_div_of_nonneg_right hs (by norm_num))) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  exact he.trans ((mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans_eq
    (by rw [mul_pow,mul_pow,Real.sq_sqrt hB];ring))

theorem coarse_field (c : ClassicalFacts H) (hS : 3/2 < S)
    (hc : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ J)
    (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m ∈ G, Eligible a m → Bounds m M →
      ∀ k : ℝ, 1 ≤ k → k₀ ≤ k → ∀ g : CircleL2, ∀ x : Plane,
        ‖synthesisValue (D.U m k) g x‖ ≤ A*k^2*‖g‖ := by
  obtain ⟨C,hC,hf⟩ := polynomial_row c (show 0 < S by linarith)
  let b := Real.sqrt (2*π)/(2*π)
  have hp : 0 ≤ b := by unfold b; positivity
  have hj := hb.nonneg
  refine ⟨b+C*(M+1)*J,by positivity,?_⟩
  intro m hm he hB k hk hk' g x
  have hk'' := zero_lt_one.trans_le hk
  obtain ⟨W,hw⟩ := free_synthesis hk'' S
  obtain ⟨P,hP⟩ := WFA2.contrast_exists he.1.continuous he.2.2 (by norm_num)
  obtain ⟨E,hE⟩ := plane_evaluation k
  have hv : ‖D.V m k g‖ ≤ J * ‖g‖ :=
    ((D.V m k).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hb.synthesis _ hm k hk').trans (div_le_self hj (Real.one_le_sqrt.mpr hk))) (norm_nonneg _))
  have hP' (v : Space) : ‖P v‖ ≤ (M+1)*‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hP v] with y hy
    rw [hy,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Pi.one_apply]
    exact abs_le.mpr ⟨by linarith [hB.pos y,hB.upper y],by linarith [hB.upper y]⟩
  rw [volume_evaluation c ha hS hc hm he hk'' hw hP,← (hE x g).1]
  have h₁ := (hE x g).2.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hp (show 1 ≤ k^2 by nlinarith)) (norm_nonneg _))
  have h₂ := (hf k hk x _).trans (mul_le_mul_of_nonneg_left
    ((hP' (D.V m k g)).trans (mul_le_mul_of_nonneg_left hv (by positivity))) (by positivity))
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold b;ring))

theorem coarse_increment (grad : PoissonGradient P) (hp : 0 ≤ P)
    (hm : Bounds m M) (hd : ContDiff ℝ 1 m) {A : ℝ} (ha : 0 ≤ A)
    (hk : 1 ≤ k) {u : Plane → ℂ} (hu : Continuous u)
    (he : Concentration.LocalResolvent.equation (1/k) m u 0)
    (hb : ∀ z, ‖u z‖ ≤ A*k^2) {x y : Plane} (hy : ‖y-x‖ ≤ 1/2) :
    ‖u y-u x‖ ≤ P*(1+M)*A*k^4*‖y-x‖ := by
  let f (z : Plane) := (k:ℂ)^2*(m z:ℂ)*u z
  have hf : Continuous f :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hd.continuous)).mul hu
  have hk' := zero_lt_one.trans_le hk
  have hM := hm.cp
  have hw : PoissonOn x 1 u f := by
    intro ψ hψ hψ' _
    refine Eq.trans (integral_congr_ae ?_) (zero_forcing hk' he ψ hψ hψ').2
    filter_upwards with z
    simp only [f,Pi.zero_apply]
    ring
  have ht (z : Plane) (_ : z ∈ Metric.ball x 1) : ‖f z‖ ≤ k^2*M*(A*k^2) := by
    unfold f
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg hk'.le,
      Complex.norm_of_nonneg (hm.pos z).le]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hm.upper z) (sq_nonneg _))
      (hb _) (norm_nonneg _) (by positivity)
  have hstep := grad x 1 one_pos u f hu hf hw _ _ (by positivity : 0 ≤ A*k^2)
    (by positivity : 0 ≤ k^2*M*(A*k^2)) (fun z _ => hb z) ht y hy
  rw [one_mul,one_pow,one_mul] at hstep
  refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h₁ := mul_le_mul_of_nonneg_left (show k^2 ≤ k^4 by
    nlinarith [show 1 ≤ k^2 by nlinarith,sq_nonneg (k^2-1)]) (mul_nonneg hp ha)
  linarith

#print axioms polynomial_row
#print axioms coarse_field
#print axioms coarse_increment
end Helmholtz.HourD
end
