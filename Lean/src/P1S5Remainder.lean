import P1S5Normal
import RayDomination
import Helmholtz.P1S5Bounded

/-!
Class C. Lemma 5.5, source/main.tex 1640–1663.
The regularized kernel only has to agree off the diagonal on the disk.
There is no norm assumption on the operator or on its quadratic form.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel MeasureTheory Set Metric
set_option maxHeartbeats 1100000

def Localized (C R : ℝ) (K : Kernel) : Prop :=
  ∃ A : Kernel, Regular C R A ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → A x y = K x y

theorem supported_pair {A K : Kernel} {C R : ℝ} (ha : Regular C R A)
    (he : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → A x y = K x y) {v : Contrast} (hv : Supported v) :
    form K v = inner ℝ v (ha.bound.act v) := by
  rw [ha.bound.pair]
  have hm : Integrable (mixed A v v) square := by
    unfold square area
    rw [Measure.prod_restrict]
    exact (ha.bound.mixed_int v v).restrict
  have hs : score K v =ᵐ[square] mixed A v v := by
    unfold square area
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball),
      ae_restrict_of_ae Helmholtz.P1S5Riesz.off_diag] with p hp hn
    rw [score,mixed,he p.1 hp.1 p.2 hp.2 (sub_ne_zero.mp hn)]
  rw [← score_integral (hm.congr hs.symm),integral_congr_ae hs]
  unfold square area
  rw [Measure.prod_restrict]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv,
    Measure.quasiMeasurePreserving_snd.ae hv] with p hx hy
  intro hp
  have hn : 1 ≤ ‖p.1‖ ∨ 1 ≤ ‖p.2‖ := by
    by_contra! h
    exact hp ⟨mem_ball_zero_iff.mpr h.1,mem_ball_zero_iff.mpr h.2⟩
  rcases hn with h|h
  · simp [mixed,hx h]
  simp [mixed,hy h]

theorem remainder_estimate {K : Kernel} {C R : ℝ} (hk : Localized C R K)
    {v : Contrast} (hv : Supported v) :
    |form K v| ≤ 4*M (cover C R) * ‖down v‖^2 := by
  obtain ⟨A,ha,he⟩ := hk
  obtain ⟨_,hh,hi,_⟩ := supported_representative hv
  rw [supported_pair ha he hv,pow_two,← mul_assoc]
  exact ha.hminus_one (hi.congr hh.symm) v

theorem compact_decomposition {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) {Q : Entry} {P : Center}
    (hq : PullbackNull b Q) (hp : Through n τ Q P) (hs : Santalo n b u τ Q)
    {j : Kernel} (hl : PolarLaw n u τ Q P j)
    (hj : Measurable (Function.uncurry j))
    (hsym : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → j x y = j y x)
    {U T : ℝ} (hu : 0 ≤ U) (hnm : ∀ y ∈ D, (n.n y)⁻¹ ≤ U)
    (ht : ∀ᵐ x ∂area, ∀ᵐ θ ∂circle, τ n (Q x θ) ≤ T)
    {C R : ℝ} (he : Localized C R (residual n j))
    {v : Contrast} (hv : Supported v) :
    ∃ w : Contrast, ∃ E : ℝ,
      (∀ᵐ x ∂(volume : Measure Plane), w x = (Real.sqrt (Real.sqrt (n.n x)))⁻¹ * v x) ∧
      ‖J n v‖^2 = 2 * (∫ ξ, riesz w ξ) + E ∧ |E| ≤ 4*M (cover C R) * ‖down v‖^2 := by
  obtain ⟨w,hw,_,_⟩ := Helmholtz.P1S5Symbol.weight_exists n v hv
  exact ⟨w,form (residual n j) v,hw,normal_identity hn hrep hq hp hs hl hj
    (polar_schur hl hj hp hsym hu hnm ht) hv hw,remainder_estimate he hv⟩

#print axioms supported_pair
#print axioms remainder_estimate
#print axioms compact_decomposition
end Helmholtz.Interfaces.RayForms
end
