import Helmholtz.P1S5RieszState

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Translate actual real L² contrasts and track the support and the
homogeneous Fourier coordinate of each signed difference.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S5Kernel
open Helmholtz.Interfaces.RayCompactness MeasureTheory Metric Filter FourierTransform
open scoped ComplexConjugate
set_option maxHeartbeats 1100000

def Inside (r : ℝ) (v : Contrast) : Prop :=
  ∀ᵐ x ∂(volume : Measure Plane), r ≤ ‖x‖ → v x = 0

variable {r s : ℝ} {v w : Contrast} {u : State}

theorem Inside.integrable (hv : Inside r v) : Integrable (⇑v) volume := by
  have hi := ((Lp.memLp v).locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall (0:Plane) r)
  apply hi.integrable_of_ae_notMem_eq_zero
  filter_upwards [hv] with x hx
  intro hn
  exact hx (not_le.mp (by simpa [mem_closedBall] using hn : ¬ ‖x‖ ≤ r)).le

theorem Inside.mono (hv : Inside r v) (h : r ≤ s) : Inside s v := by
  filter_upwards [hv] with x hx
  exact fun h' => hx (h.trans h')

theorem Inside.sub (hv : Inside r v) (hw : Inside r w) : Inside r (v-w) := by
  filter_upwards [hv,hw,Lp.coeFn_sub v w] with x hx hy he
  intro h
  rw [he,Pi.sub_apply,hx h,hy h,sub_zero]

variable (j : Fin 2) (t : ℝ)

theorem shifted_mem (v : Contrast) :
    MemLp (fun x => v (x+t • direction j)) 2 volume :=
  (Lp.memLp v).comp_measurePreserving (measurePreserving_add_right volume (t • direction j))

def shifted (v : Contrast) : Contrast := (shifted_mem j t v).toLp _

def inc (v : Contrast) : Contrast := shifted j t v - v

theorem shifted_ae (v : Contrast) :
    ∀ᵐ x ∂volume, shifted j t v x = v (x+t • direction j) :=
  (shifted_mem j t v).coeFn_toLp

theorem Inside.shifted (hv : Inside r v) : Inside (r+|t|) (shifted j t v) := by
  have hp := (measurePreserving_add_right (volume : Measure Plane) (t • direction j)).quasiMeasurePreserving
  filter_upwards [hp.ae hv,shifted_ae j t v] with x hx he
  intro h
  rw [he]
  apply hx
  have hh := norm_sub_le (x+t • direction j) (t • direction j)
  rw [add_sub_cancel_right,norm_smul,dir_norm,Real.norm_eq_abs,mul_one] at hh
  linarith

theorem Inside.inc (hv : Inside r v) : Inside (r+|t|) (inc j t v) :=
  (hv.shifted j t).sub (hv.mono (le_add_of_nonneg_right (abs_nonneg _)))

theorem freq_shift (hv : Inside r v) :
    ∀ᵐ ξ ∂volume, freq (shifted j t v) ξ = phase j ξ t * freq v ξ := by
  have he : liftR (shifted j t v) =ᵐ[volume] fun x => liftR v (x+t • direction j) := by
    filter_upwards [shifted_ae j t v] with x hx
    simp [liftR,hx]
  filter_upwards [lift_fourier (hv.shifted j t).integrable,lift_fourier hv.integrable] with ξ hx hy
  rw [hx,hy,Real.fourier_congr_ae he,shift_fourier]

theorem freq_inc (hv : Inside r v) :
    ∀ᵐ ξ ∂volume, freq (inc j t v) ξ = (phase j ξ t-1) * freq v ξ := by
  filter_upwards [freq_shift j t hv,Lp.coeFn_sub (freq (shifted j t v)) (freq v)] with ξ hx he
  rw [inc,freq_minus,he,Pi.sub_apply,hx,sub_mul,one_mul]

theorem conj_phase (ξ : Plane) : phase j ξ (-t) = conj (phase j ξ t) := by
  simp only [phase,factor,← Complex.exp_conj,Complex.ofReal_neg,map_mul,Complex.conj_I,
    Complex.conj_ofReal]
  congr 1
  ring

theorem phase_pair (ξ : Plane) :
    (phase j ξ (-t)-1) * (phase j ξ t-1) = ((mult 0 j t ξ : ℝ):ℂ) := by
  rw [mult,wave_phase,conj_phase,mul_comm,
    show conj (phase j ξ t)-1 = conj (phase j ξ t-1) by simp,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

#print axioms Inside.integrable
#print axioms Inside.mono
#print axioms Inside.sub
#print axioms shifted_mem
#print axioms shifted_ae
#print axioms Inside.shifted
#print axioms Inside.inc
#print axioms freq_shift
#print axioms freq_inc
#print axioms conj_phase
#print axioms phase_pair
end Helmholtz.P1S5Gain
end
