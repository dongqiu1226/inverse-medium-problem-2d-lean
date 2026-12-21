import CnMultiplier

/-!
Lemma 2.1, Appendix A, display (trace). The majorant is chosen for each orthonormal frame, before the measurable graph, the curve, or the interpolation parameter.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

def Supported (F : Fn) (B : ℝ) : Prop :=
  ∀ O : Frame, ∃ g : ℝ → ℝ, Continuous g ∧ Integrable g ∧ (∀ t, 0 ≤ g t) ∧
    (∫ t, g t) ≤ B ∧ ∀ p : Plane, (F p)^2 ≤ g (foot O p)

variable {F G : Fn} {B D : ℝ}

theorem Supported.graph (h : Supported F B) (hF : Continuous F) (O : Frame)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Integrable (fun x ↦ (F (point O x (φ x)))^2) ∧
    (∫ x, (F (point O x (φ x)))^2) ≤ B := by
  obtain ⟨g,_,hi,_,hb,hg⟩ := h O
  have hp : Continuous (fun p : ℝ × ℝ ↦ point O p.1 p.2) :=
    O.continuous.comp (by unfold pair; fun_prop)
  have hm := (hF.comp hp).measurable.comp (measurable_id.prodMk hφ)
  have he (x : ℝ) : (F (point O x (φ x)))^2 ≤ g x := by
    have ht : foot O (point O x (φ x)) = x := by
      simp [foot,point,pair,basis]
    simpa only [ht] using hg (point O x (φ x))
  have hj : Integrable (fun x ↦ (F (point O x (φ x)))^2) := by
    refine hi.mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact he x
  exact ⟨hj,(integral_mono hj hi he).trans hb⟩

theorem Supported.mono (h : Supported F B)
    (hf : ∀ p, (G p)^2 ≤ (F p)^2) (hb : B ≤ D) : Supported G D := by
  intro O
  obtain ⟨g,hc,hi,hn,hu,hg⟩ := h O
  exact ⟨g,hc,hi,hn,hu.trans hb,fun p ↦ (hf p).trans (hg p)⟩

theorem Supported.add (h : Supported F B) (k : Supported G D) :
    Supported (fun p ↦ F p+G p) (2*(B+D)) := by
  intro O
  obtain ⟨g,hc,hi,hn,hu,hg⟩ := h O
  obtain ⟨f,hd,hj,hm,hv,hf⟩ := k O
  refine ⟨fun t ↦ 2*(g t+f t),continuous_const.mul (hc.add hd),(hi.add hj).const_mul 2,
    fun t ↦ mul_nonneg (by norm_num) (add_nonneg (hn t) (hm t)),?_,?_⟩
  · rw [integral_const_mul,integral_add hi hj]
    linarith
  · intro p
    nlinarith only [hg p,hf p,sq_nonneg (F p-G p)]

theorem Supported.scale (h : Supported F B) (c : ℝ) :
    Supported (fun p ↦ c*F p) (c^2*B) := by
  intro O
  obtain ⟨g,hc,hi,hn,hu,hg⟩ := h O
  refine ⟨fun t ↦ c^2*g t,continuous_const.mul hc,hi.const_mul _,
    fun t ↦ mul_nonneg (sq_nonneg _) (hn t),?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  · intro p
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hg p) (sq_nonneg _)

theorem Supported.absolute (h : Supported F B) : Supported (fun p ↦ |F p|) B :=
  h.mono (fun p ↦ (sq_abs _).le) le_rfl

variable {ρ w : Fn} {M : ℝ}

theorem trace_uniform (hi : Inversion) (hP : Plancherel) (hS : PartialSchwartz)
    (hd : Differentiation) (hc : Convolution) (hw : Continuous w)
    (hs : HasCompactSupport w) (hr : Bump ρ) (h₅ : Hfive w M) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∀ a b : Plane, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
        Supported (route a (route b (smooth ρ w ε))) (A*(-Real.log ε)) := by
  obtain ⟨K,hK,hbump⟩ := hr.decay_all hS
  have hF : 0 ≤ fee K := by unfold fee; positivity
  refine ⟨1+4*fee K*M^2,by positivity,?_⟩
  intro ε hε he a b ha hb O
  have he' : ε ≤ 1 := by linarith
  let f := route a (route b (smooth ρ w ε))
  have ht : test f := test_route (test_route (hc w ρ hw hs hr.smooth ε hε).1 b) a
  have h := hS _ ht O
  have hl : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε (by linarith))
  let D := 4*(-Real.log ε)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨fun t ↦ D*envelope (vertical O f) ε t,
    continuous_const.mul (h.envelope_cont hε he'),(h.envelope_int hε he').const_mul _,
    fun t ↦ mul_nonneg hD.le (envelope_nn _ hε t),?_,?_⟩
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (envelope_bound hP hS hd hc hw hs hr h₅ hbump
      hε he' O ha hb) hD.le).trans
    unfold D
    nlinarith only [hl]
  · intro p
    have hh := pointwise hi ht h hε he (foot O p) (height O p)
    rw [point_back] at hh
    exact hh

#print axioms Supported.graph
#print axioms Supported.mono
#print axioms Supported.add
#print axioms Supported.scale
#print axioms Supported.absolute
#print axioms trace_uniform

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
