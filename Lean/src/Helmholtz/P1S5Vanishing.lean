import Helmholtz.P1S5HalfPlane
import Helmholtz.P1S5Decay

/-!
Class C. Lemma 5.9, source/main.tex 3131–3142.
Differentiate a vanishing real-parameter integral using an integrable
majorant. This rule is used for the intercept and for frequency moments.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open MeasureTheory Real Set Filter
open scoped Topology
set_option maxHeartbeats 1450000

variable {s ν : ℝ} {f g : ℝ → ℂ}

theorem vanishing_derivative {F H : ℝ → ℝ → ℂ} {b : ℝ → ℝ} {y : ℝ}
    (hi : ∀ t, Integrable (F t)) (hc : Continuous (H y))
    (hm : ∀ x t, ‖H t x‖ ≤ b x) (hb : Integrable b)
    (hd : ∀ x t, HasDerivAt (fun u => F u x) (H t x) t)
    (hz : ∀ᶠ t in 𝓝 y, (∫ x, F t x) = 0) :
    (∫ x, H y x) = 0 := by
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=H) (x₀:=y) univ_mem
    (Eventually.of_forall (fun t => (hi t).aestronglyMeasurable)) (hi y)
    hc.aestronglyMeasurable (Eventually.of_forall (fun x t _ => hm x t)) hb
    (Eventually.of_forall (fun x t _ => hd x t))).2
  exact he.unique ((hasDerivAt_const y (0:ℂ)).congr_of_eventuallyEq hz)

theorem mod_int (hf : Integrable f) (ν : ℝ) :
    Integrable (fun x => osc ν x*f x) := by
  have ht : Continuous (osc ν) := by unfold osc; fun_prop
  exact hf.norm.mono' (ht.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp [norm_osc])

theorem Orth.zero (ho : Orth s f) (hf : Integrable f) : (∫ x, f x) = 0 := by
  have ht : Continuous (fun t : ℝ => ∫ x, osc (s*t) x*f x) := by
    apply continuous_of_dominated (bound:=fun x => ‖f x‖)
    · intro t
      exact (mod_int hf _).aestronglyMeasurable
    · exact fun t => Eventually.of_forall (fun x => by simp [norm_osc])
    · exact hf.norm
    exact Eventually.of_forall (fun x => by unfold osc; fun_prop)
  have he : Set.EqOn (fun t : ℝ => ∫ x, osc (s*t) x*f x) (fun _ => 0) (Ioi 0) :=
    fun t ht => ho t ht
  have hz := he.closure ht continuous_const (show (0:ℝ) ∈ closure (Ioi 0) by simp)
  simpa [osc] using hz

theorem Orth.add (hu : Orth s f) (hv : Orth s g) (hf : Integrable f) (hg : Integrable g) :
    Orth s (fun x => f x+g x) := by
  intro t ht
  simp only [mul_add]
  rw [integral_add (mod_int hf _) (mod_int hg _),hu t ht,hv t ht,add_zero]

theorem Orth.scale (hu : Orth s f) (c : ℂ) : Orth s (fun x => c*f x) := by
  intro t ht
  simp_rw [mul_left_comm (osc (s*t) _) c,integral_const_mul,hu t ht,mul_zero]

theorem osc_deriv (s t x : ℝ) :
    HasDerivAt (fun u => osc (s*u) x)
      (Complex.I*(s:ℂ)*(osc (s*t) x*x)) t := by
  have he := (((((hasDerivAt_id' t).const_mul s).ofReal_comp).const_mul
    Complex.I).mul_const (x:ℂ)).cexp
  have hu : Complex.I*(s:ℂ)*(osc (s*t) x*x) =
      Complex.exp (Complex.I*↑(s*t)*x)*(Complex.I*↑(s*1)*x) := by
    unfold osc
    rw [mul_one]
    ring
  rw [hu]
  exact he

#print axioms vanishing_derivative
#print axioms mod_int
#print axioms Orth.zero
#print axioms Orth.add
#print axioms Orth.scale
#print axioms osc_deriv
end Helmholtz.P1S5Slice
end
