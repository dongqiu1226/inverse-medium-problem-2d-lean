import NextB2Cubic

/-! Complex scalar modulation of incoming data. The angular integral
is a real operator; its two complex components are evaluated on
genuine incoming L² classes. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Polar (Coeffs)
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput pull_up)
open MeasureTheory Filter FourierTransform Metric Set
open scoped Real
set_option maxHeartbeats 2200000

variable {s : Survey} {a : Medium} {S : Set Medium} {g : Coeffs}
  {C D B R c A : ℝ} {b : EndsE → ℂ}

theorem positive_add {F G : SpectrumE} (h : MassE F positiveE A) (k : MassE G positiveE B) :
    MassE (F+G) positiveE (A+B) := by
  have hm : Measurable (F+G) := h.meas.add k.meas
  apply (positive_iff hm).mp
  refine (((positive_iff h.meas).mpr h).add ((positive_iff k.meas).mpr k)).transfer
    (fun _ => by unfold rootMass;positivity)
    (weight_continuous.measurable.sqrt.mul hm.norm) ?_
  filter_upwards with ξ
  simp only [rootMass,Pi.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem positive_i {F : SpectrumE} (h : MassE (𝓕 F) positiveE A) :
    MassE (𝓕 (fun x => Complex.I*F x)) positiveE A := by
  have he : 𝓕 (fun x => Complex.I*F x) = fun ξ => Complex.I*𝓕 F ξ := by
    funext ξ
    rw [Real.fourier_eq',Real.fourier_eq',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul]
    ring
  rw [he]
  refine positive_transfer h (measurable_const.mul h.meas) ?_
  filter_upwards with ξ
  rw [norm_mul,Complex.norm_I,one_mul]

theorem incoming_multiply {r : EndsE → ℝ} (hr : Measurable r) (ha : 0 ≤ A)
    (hb : ∀ q, ‖r q‖ ≤ A) (v : InData s.b) :
    ∃ u : InData s.b, ‖u‖ ≤ A*‖v‖ ∧ ∀ᵐ q ∂incomingMeasure s.b, u q = r q*v q := by
  have hm : MemLp (fun q => r q*v q) 2 (incomingMeasure s.b) := by
    refine ((Lp.memLp v).const_mul A).of_le
      (hr.mul (Lp.stronglyMeasurable v).measurable).aestronglyMeasurable ?_
    filter_upwards with q
    rw [norm_mul,norm_mul,Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  refine ⟨hm.toLp _,?_,hm.coeFn_toLp⟩
  rw [← Real.norm_of_nonneg ha,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hm.coeFn_toLp,Lp.coeFn_smul A v] with q hx hy
  rw [hx,hy,Pi.smul_apply,norm_smul,norm_mul,Real.norm_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

def complexBack (s : Survey) (a : Medium) (b : EndsE → ℂ) (v : InData s.b) (x : Plane) :=
  (cut s x:ℂ)*(∫ θ, b (s.entry a x θ)*(v (s.entry a x θ):ℂ) ∂circle)

theorem complex_split (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (hb : Measurable b) (ha : 0 ≤ A)
    (hA : ∀ q, ‖b q‖ ≤ A) (v : InData s.b) :
    ∃ u w : InData s.b, ‖u‖ ≤ A*‖v‖ ∧ ‖w‖ ≤ A*‖v‖ ∧
      complexBack s a b v =ᵐ[volume] backC s a u + (fun x => Complex.I*backC s a w x) := by
  obtain ⟨u,hu,he⟩ := incoming_multiply (s:=s) (Complex.continuous_re.measurable.comp hb)
    ha (fun q => (Complex.abs_re_le_norm _).trans (hA q)) v
  obtain ⟨w,hw,hf⟩ := incoming_multiply (s:=s) (Complex.continuous_im.measurable.comp hb)
    ha (fun q => (Complex.abs_im_le_norm _).trans (hA q)) v
  obtain ⟨T,ht⟩ := flight_exists h
  have hh : ∀ᵐ x ∂diskArea s.b, complexBack s a b v x =
      backC s a u x + Complex.I*backC s a w x := by
    filter_upwards [pull_up ht le_rfl _ he,pull_up ht le_rfl _ hf,pull_int_ae h u,
      pull_int_ae h w] with x hx hy hi hj
    have hid : (fun θ => b (s.entry a x θ)*(v (s.entry a x θ):ℂ)) =ᵐ[circle]
        fun θ => (u (s.entry a x θ):ℂ)+Complex.I*(w (s.entry a x θ):ℂ) := by
      filter_upwards [hx,hy] with θ h₁ h₂
      rw [h₁,h₂]
      let q := s.entry a x θ
      change b q*(v q:ℂ) = (((b q).re*v q : ℝ):ℂ)+Complex.I*(((b q).im*v q : ℝ):ℂ)
      push_cast
      linear_combination -(v q:ℂ) * Complex.re_add_im (b q)
    rw [complexBack,integral_congr_ae hid,integral_add hi.ofReal (hj.ofReal.const_mul _),
      integral_const_mul,integral_complex_ofReal,integral_complex_ofReal]
    unfold backC back angularE
    push_cast
    ring
  refine ⟨u,w,hu,hw,?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hh] with x hx
  by_cases hz : x ∈ ball (0:Plane) s.b
  · exact hx hz
  have hn := (mid_lt s).le.trans (s.hb.le.trans (show s.b ≤ ‖x‖ by simpa [mem_ball] using hz))
  simp [complexBack,backC,back,cut_zero hn]

theorem complex_mass (hs : s.Valid S) (ha : a ∈ S) (h : LocalGeometry s a g R c B C D)
    (hb : Measurable b) (hA : 0 ≤ A) (hle : ∀ q, ‖b q‖ ≤ A) (v : InData s.b) :
    Integrable (complexBack s a b v) ∧
      MassE (𝓕 (complexBack s a b v)) positiveE (2*rayCost s C D*A*‖v‖) := by
  obtain ⟨u,w,hu,hw,he⟩ := complex_split h.polar hb hA hle v
  have hi : Integrable (backC s a u) := (back_int h.polar u).ofReal
  have hj : Integrable (fun x => Complex.I*backC s a w x) :=
    (back_int h.polar w).ofReal.const_mul _
  refine ⟨(hi.add hj).congr he.symm,?_⟩
  have hk := VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hi hj
  have hmass (v : InData s.b) :=
    back_mass hs ha h.polar h.radius h.pos h.disk h.full h.kernel h.symbols h.budget v
  have hsum : 𝓕 (backC s a u + fun x => Complex.I * backC s a w x) =
      𝓕 (backC s a u) + 𝓕 (fun x => Complex.I * backC s a w x) := hk
  rw [funext (Real.fourier_congr_ae he),hsum]
  refine positive_grow (positive_add (hmass u) (positive_i (hmass w))) ?_
  have hn : 0 ≤ rayCost s C D := Real.sqrt_nonneg _
  exact (add_le_add (mul_le_mul_of_nonneg_left hu hn)
    (mul_le_mul_of_nonneg_left hw hn)).trans_eq (by ring)

end Helmholtz.Simple.Upper.HalfOrder
end
