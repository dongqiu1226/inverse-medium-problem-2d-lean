import Helmholtz.P1S4Mode
import Helmholtz.P1Quarter

/-! Lemma 4.2, C. Strongly continuous L² rows obtained by
modulating any continuous square-integrable symbol. DCT applies
to the squared distance, with a single integrable majorant. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mode
open scoped Real ComplexConjugate
namespace Helmholtz.P1S4Resolvent

def amplitude (a : Plane → ℂ) (x ξ : Plane) := conj (mode x ξ * a ξ)

variable {a : Plane → ℂ}

theorem norm_amp (a : Plane → ℂ) (x ξ : Plane) : ‖amplitude a x ξ‖ = ‖a ξ‖ := by
  rw [amplitude,RCLike.norm_conj,norm_mul,mode_norm,one_mul]

theorem amp_cont (hc : Continuous a) :
    Continuous (Function.uncurry (amplitude a)) :=
  (mode_continuous.mul (hc.comp continuous_snd)).star

theorem amp_mem (hc : Continuous a) (ha : MemLp a 2 volume) (x : Plane) :
    MemLp (amplitude a x) 2 volume :=
  ha.mono ((amp_cont hc).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_amp _ _ _).le)

def packet (hc : Continuous a) (ha : MemLp a 2 volume) (x : Plane) : State :=
  (amp_mem hc ha x).toLp (amplitude a x)

theorem packet_ae (hc : Continuous a) (ha : MemLp a 2 volume) (x : Plane) :
    ⇑(packet hc ha x) =ᵐ[volume] amplitude a x := (amp_mem hc ha x).coeFn_toLp

theorem norm_packet (hc : Continuous a) (ha : MemLp a 2 volume) (x : Plane) :
    ‖packet hc ha x‖ ≤ ‖ha.toLp a‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [packet_ae hc ha x,ha.coeFn_toLp] with ξ hξ he
  rw [hξ,he,norm_amp]

theorem distance (hc : Continuous a) (ha : MemLp a 2 volume) (x y : Plane) :
    ‖packet hc ha x - packet hc ha y‖^2 =
      ∫ ξ, ‖amplitude a x ξ - amplitude a y ξ‖^2 := by
  rw [Helmholtz.Nontrapping.signal_energy]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (packet hc ha x) (packet hc ha y),packet_ae hc ha x,
    packet_ae hc ha y] with ξ he h₁ h₂
  rw [he,Pi.sub_apply,h₁,h₂]

set_option maxHeartbeats 750000 in
theorem packet_cont (hc : Continuous a) (ha : MemLp a 2 volume) :
    Continuous (packet hc ha) := by
  rw [continuous_iff_continuousAt]
  intro y
  have h₁ (x : Plane) : Continuous (amplitude a x) :=
    by unfold amplitude; simp only [mode_eq]; fun_prop
  have h₂ (ξ : Plane) : Continuous (fun x => amplitude a x ξ) :=
    by unfold amplitude; simp only [mode_eq]; fun_prop
  have hi : Continuous (fun x => ∫ ξ, ‖amplitude a x ξ - amplitude a y ξ‖^2) := by
    apply continuous_of_dominated (bound:=fun ξ => 4 * ‖a ξ‖^2)
    · intro x
      exact (((h₁ x).sub (h₁ y)).norm.pow 2).aestronglyMeasurable
    · intro x
      filter_upwards with ξ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := norm_sub_le (amplitude a x ξ) (amplitude a y ξ)
      rw [norm_amp,norm_amp] at h
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
    · exact ha.norm.integrable_sq.const_mul 4
    · filter_upwards with ξ
      exact ((h₂ ξ).sub continuous_const).norm.pow 2
  have hdist : Continuous fun x => dist (packet hc ha x) (packet hc ha y) := by
    convert hi.sqrt using 1
    ext x
    rw [dist_eq_norm,← distance hc ha,Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa [ContinuousAt] using hdist.continuousAt (x:=y))

#print axioms norm_amp
#print axioms amp_cont
#print axioms amp_mem
#print axioms packet_ae
#print axioms norm_packet
#print axioms distance
#print axioms packet_cont
end Helmholtz.P1S4Resolvent
end
