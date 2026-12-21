import NextB2Complex

/-! Fubini for the inverse Fourier expansion of localized angular
coefficients. Both spectral and spatial variables are unrestricted.
The incoming Fourier modes need not be continuous in the ray. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput)
open MeasureTheory Filter FourierTransform Set Metric
set_option maxHeartbeats 2400000

variable {s : Survey} {a : Medium} {k : Coefficient} {D : ℝ}

def synth (s : Survey) (a : Medium) (k : Coefficient) (v : InData s.b) (x : Plane) :=
  cut s x * ∫ θ, k (s.entry a x θ) x * v (s.entry a x θ) ∂circle

def synthC (s : Survey) (a : Medium) (k : Coefficient) (v : InData s.b) (x : Plane) :=
  (synth s a k v x:ℂ)

def packet (s : Survey) (a : Medium) (k : Coefficient) (v : InData s.b)
    (z x : Plane) := osc z x*complexBack s a (modes k z) v x

theorem packet_meas (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (hk : Amplitude k D) (v : InData s.b) :
    Measurable (Function.uncurry (packet s a k v)) := by
  have ho : Continuous (Function.uncurry osc) := by
    unfold Function.uncurry osc P1S5Riesz.phase;fun_prop
  have hq : Measurable (fun p : (Plane × Plane) × ℝ => s.entry a p.1.2 p.2) :=
    h.flow.phase.fst.comp (measurable_fst.snd.prodMk measurable_snd)
  have hm := (hk.mode_meas.comp (measurable_fst.fst.prodMk hq)).mul
    (Complex.continuous_ofReal.measurable.comp ((Lp.stronglyMeasurable v).measurable.comp hq))
  exact ho.measurable.mul ((Complex.continuous_ofReal.measurable.comp
    ((cut_smooth s).continuous.measurable.comp measurable_snd)).mul
      (hm.stronglyMeasurable.integral_prod_right' (ν:=circle)).measurable)

def major (s : Survey) (a : Medium) (v : InData s.b) (x : Plane) :=
  cut s x * ∫ θ, ‖v (s.entry a x θ)‖ ∂circle

theorem major_int (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (v : InData s.b) : Integrable (major s a v) := by
  let u : InData s.b := (Lp.memLp v).norm.toLp _
  have he : ⇑u =ᵐ[incomingMeasure s.b] fun q => ‖v q‖ := (Lp.memLp v).norm.coeFn_toLp
  obtain ⟨T,ht⟩ := flight_exists h
  have hh := Incoming.Boundary.pull_up ht le_rfl _ he
  refine (back_int h u).congr ?_
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hh] with x hx
  by_cases hz : x ∈ ball (0:Plane) s.b
  · rw [back,angularE,major,integral_congr_ae (hx hz)]
  have hn := (mid_lt s).le.trans (s.hb.le.trans (show s.b ≤ ‖x‖ by simpa [mem_ball] using hz))
  simp [back,major,cut_zero hn]

theorem packet_bound (hk : Amplitude k D) (v : InData s.b) (z x : Plane)
    (hi : Integrable (fun θ => v (s.entry a x θ)) circle) :
    ‖packet s a k v z x‖ ≤ envelope3 D z * major s a v x := by
  rw [packet,norm_mul,osc_norm,one_mul,complexBack,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (cut_nonneg _ _),major,mul_left_comm,← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hi.norm.const_mul _) ?_)
    (cut_nonneg _ _)
  filter_upwards with θ
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hk.mode_bound _ _) (norm_nonneg _)

theorem packet_int (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (hk : Amplitude k D) (v : InData s.b) :
    Integrable (Function.uncurry (packet s a k v)) (volume.prod volume) := by
  refine ((envelope3_int D).mul_prod (major_int h v)).mono'
    (packet_meas h hk v).aestronglyMeasurable ?_
  have he := (ae_restrict_iff' measurableSet_ball).mp (pull_int_ae h v)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure Plane))
    (ν:=(volume : Measure Plane))).ae he] with p hp
  by_cases hx : p.2 ∈ ball (0:Plane) s.b
  · exact packet_bound hk v p.1 p.2 (hp hx)
  have hn := (mid_lt s).le.trans (s.hb.le.trans (show s.b ≤ ‖p.2‖ by simpa [mem_ball] using hx))
  change ‖packet s a k v p.1 p.2‖ ≤ envelope3 D p.1 * major s a v p.2
  simp [packet,complexBack,major,cut_zero hn]

theorem packet_sum (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (hk : Amplitude k D) (v : InData s.b) :
    (fun x => ∫ z, packet s a k v z x) =ᵐ[volume] synthC s a k v := by
  have he := (ae_restrict_iff' measurableSet_ball).mp (pull_int_ae h v)
  filter_upwards [he] with x hx
  by_cases hz : x ∈ ball (0:Plane) s.b
  swap
  · have hn := (mid_lt s).le.trans (s.hb.le.trans (show s.b ≤ ‖x‖ by simpa [mem_ball] using hz))
    simp [packet,complexBack,synthC,synth,cut_zero hn]
  let H := fun z θ => osc z x * (modes k z (s.entry a x θ)*(v (s.entry a x θ):ℂ))
  have hi : Integrable (Function.uncurry H) (volume.prod circle) := by
    have hq : Measurable (fun p : Plane × ℝ => s.entry a x p.2) :=
      h.flow.phase.fst.comp (measurable_const.prodMk measurable_snd)
    have ho : Continuous (fun p : Plane × ℝ => osc p.1 x) := by
      unfold osc P1S5Riesz.phase;fun_prop
    have hm := ho.measurable.mul ((hk.mode_meas.comp (measurable_fst.prodMk hq)).mul
      (Complex.continuous_ofReal.measurable.comp ((Lp.stronglyMeasurable v).measurable.comp hq)))
    refine ((envelope3_int D).mul_prod (hx hz).norm).mono' hm.aestronglyMeasurable ?_
    filter_upwards with p
    change ‖H p.1 p.2‖ ≤ envelope3 D p.1*‖v (s.entry a x p.2)‖
    unfold H
    rw [norm_mul,osc_norm,one_mul,norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hk.mode_bound _ _) (norm_nonneg _)
  have hp (z : Plane) : packet s a k v z x = (cut s x:ℂ) * ∫ θ, H z θ ∂circle := by
    unfold packet complexBack H
    rw [integral_const_mul,mul_left_comm]
  simp_rw [hp]
  rw [integral_const_mul,integral_integral_swap hi,synthC,synth,Complex.ofReal_mul,
    ← integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  unfold H
  simp_rw [← mul_assoc]
  rw [integral_mul_const,hk.invert,cpx,Complex.ofReal_mul]

theorem synth_int (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (hk : Amplitude k D) (v : InData s.b) :
    Integrable (synthC s a k v) := (packet_int h hk v).integral_prod_right.congr
      (packet_sum h hk v)

end Helmholtz.Simple.Upper.HalfOrder
end
