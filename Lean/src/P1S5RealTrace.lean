import P1S5SliceLine

/-!
Class C. Lemma 5.9, source/main.tex 3102–3112.
Differentiate the real line profile in the intercept and justify
integrability of every derivative needed for Fourier inversion.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Helmholtz.Concentration Helmholtz.Concentration.Lines Helmholtz.P1S5Cone
open MeasureTheory Real Filter Set
open scoped Topology FourierTransform
set_option maxHeartbeats 1450000

def proj : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

def realPart (G : Plane → ℂ) (x : Plane) := proj (G x)

def realTrace (G : Plane → ℂ) (v : ℝ) (k : ℕ) (y : ℝ) := proj (∫ x, row G v k y x)

variable {G : Plane → ℂ} {c v : ℝ} {k D : ℕ}

theorem realTrace_deriv (hg : ConeDecay G c D) (hd : 4 ≤ D) (hk : k+1 < D)
    (v y : ℝ) : HasDerivAt (realTrace G v k) (realTrace G v (k+1) y) y := by
  obtain ⟨B,hB,hr⟩ := hg.2.2
  have hi (t : ℝ) := (row_decay hg (by omega : k < D) v t).int (by omega)
  have hb (x t : ℝ) : ‖row G v (k+1) t x‖ ≤ B*2^(k+1)*(1+x^2)⁻¹ :=
    (row_bound hr hB.le hk.le v t x).trans
      (mul_le_mul_of_nonneg_left (simple_kernel (by omega : 2 ≤ D) x) (by positivity))
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=row G v k) (F':=row G v (k+1)) (x₀:=y) univ_mem
    (Eventually.of_forall (fun t => (hi t).aestronglyMeasurable)) (hi y)
    (row_cont hg.2.1 hk v y).aestronglyMeasurable
    (Eventually.of_forall (fun x t _ => hb x t))
    (integrable_inv_one_add_sq.const_mul (B*2^(k+1)))
    (Eventually.of_forall (fun x t _ => row_deriv hg.2.1 (by omega) v t x))).2
  exact proj.hasFDerivAt.comp_hasDerivAt y he

theorem test_int (hg : ConeDecay G c D) (hd : 4 ≤ D) (hk : k < D) :
    Integrable (test G (upVec k)) := by
  obtain ⟨B,hB,hr⟩ := hg.2.2
  apply integrable_of_decay hd _ (by positivity : 0 ≤ B*2^k)
  · intro z
    rw [mul_right_comm]
    exact radius_bound hr hk.le (fun _ => up_norm) z
  apply continuous_iff_continuousAt.mpr
  intro p
  have hh : DifferentiableAt ℝ (iteratedFDeriv ℝ k G) p :=
    hg.2.1.differentiable_iteratedFDeriv (by exact_mod_cast hk) p
  exact (hh.continuousMultilinear_apply_const (upVec k)).continuousAt

theorem realTrace_int (hg : ConeDecay G c D) (hd : 4 ≤ D) (hk : k < D) (v : ℝ) :
    Integrable (realTrace G v k) := by
  have he : (fun y => ∫ x, row G v k y x) = profile (test G (upVec k)) v 0 := by
    funext y
    simp [profile,row,osc]
  have hi := profile_integrable (test_int hg hd hk) v 0
  rw [← he] at hi
  exact proj.integrable_comp hi

theorem trace_zero (hg : ConeDecay G c D) (hd : 4 ≤ D) (v : ℝ) :
    realTrace G v 0 = profile (realPart G) v 0 := by
  funext y
  have hi := (row_decay hg (by omega : 0 < D) v y).int (by omega)
  rw [realTrace,← proj.integral_comp_comm hi]
  simp [row,profile,osc,realPart,test]

theorem trace_fourier (hg : ConeDecay G c D) (hd : 4 ≤ D) (hk : k+1 < D)
    (v ξ : ℝ) :
    𝓕 (realTrace G v (k+1)) ξ = (2*(π:ℂ)*Complex.I*(ξ:ℂ))*𝓕 (realTrace G v k) ξ := by
  have h (y : ℝ) := realTrace_deriv hg hd (by omega : k+1 < D) v y
  have he : deriv (realTrace G v k) = realTrace G v (k+1) := funext fun y => (h y).deriv
  have hi := realTrace_int hg hd (by omega : k+1 < D) v
  rw [← he] at hi ⊢
  rw [Real.fourier_deriv (realTrace_int hg hd (by omega : k < D) v)
    (fun y => (h y).differentiableAt) hi] <;> rfl

#print axioms realTrace_deriv
#print axioms test_int
#print axioms realTrace_int
#print axioms trace_zero
#print axioms trace_fourier
end Helmholtz.P1S5Slice
end
