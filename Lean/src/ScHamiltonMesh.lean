import ScArcExtension
import ScNoLoop

/-!
Lemma 4.2. Identify the limiting polygonal dynamics with
the Hamilton equations for |ξ|²/m at arbitrary energy.
Time windows are joint constraints on the start, travel time
and finish. A negative propagator uses the negative field.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


def hamField (m : Fn) (z : Phase) : Phase :=
  ((2/m z.1) • z.2,sampledEnergy m z • force m z.1)

variable {m : Fn} {z : Ray}

theorem ham_continuous (hd : ContDiff ℝ 1 m) (hm : ∀ x, 0 < m x) :
    Continuous (hamField m) := by
  obtain ⟨J,hJ⟩ := plane_riesz
  have hs : force m = fun x ↦ (1/m x) • J (fderiv ℝ m x) := by
    funext x
    apply same_vector
    intro w
    rw [show inner ℝ (force m x) w = inner ℝ w (force m x) from real_inner_comm _ _,
      force_inner,real_inner_smul_left,hJ]
  have hc := hd.continuous
  have hF : Continuous (force m) := by
    rw [hs]
    exact (continuous_const.div hc (fun x ↦ (hm x).ne')).smul
      (J.continuous.comp (hd.continuous_fderiv (by simp)))
  have hM : Continuous (fun z : Phase ↦ m z.1) := hc.comp continuous_fst
  have hn (z : Phase) := (hm z.1).ne'
  exact ((continuous_const.div hM hn).smul continuous_snd).prodMk
    (((continuous_snd.norm.pow 2).div hM hn).smul (hF.comp continuous_fst))

theorem ham_derivative (hm : ∀ x, 0 < m x) (hz : actual m z) (t : ℝ) :
    HasDerivAt z (hamField m (z t)) t := by
  obtain ⟨hx,u,hu,hv⟩ := hz t
  have he : u = sampledEnergy m (z t) • force m (z t).1 := by
    apply same_vector
    intro w
    rw [show inner ℝ u w = inner ℝ w u from real_inner_comm _ _,
      show inner ℝ (sampledEnergy m (z t) • force m (z t).1) w =
        inner ℝ w (sampledEnergy m (z t) • force m (z t).1) from real_inner_comm _ _,
      real_inner_smul_right,hv,force_inner,sampledEnergy]
    field_simp [(hm (z t).1).ne'] <;> ring
  rw [he] at hu
  exact hx.prodMk hu

theorem actual_of_derivative (hm : ∀ x, 0 < m x)
    (hz : ∀ t, HasDerivAt z (hamField m (z t)) t) : actual m z := by
  intro t
  refine ⟨(ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt t (hz t),
    sampledEnergy m (z t) • force m (z t).1,
    (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt t (hz t),?_⟩
  intro w
  rw [real_inner_smul_right,force_inner,sampledEnergy]
  field_simp [(hm (z t).1).ne'] <;> ring

theorem ham_total (hf : CompleteFlow m) (hm : ∀ x, 0 < m x) :
    TotalField (hamField m) := by
  intro p
  obtain ⟨z,hz,hz'⟩ := hf.1 p.1 p.2
  exact ⟨z,hz,ham_derivative hm hz'⟩

def signedField (m : Fn) (σ : ℝ) (p : Phase) := σ • hamField m p

theorem physical_arc (hf : CompleteFlow m) (hd : ContDiff ℝ 1 m)
    (hm : ∀ x, 0 < m x) {σ T : ℝ} {x : Ray}
    (hx : IntegralArc (signedField m σ) T x) :
    ∃ z : Ray, actual m z ∧ z 0 = x 0 ∧ z (σ*T) = x 1 := by
  have hi : IntegralArc (hamField m) (σ*T) x := by
    refine ⟨hx.1,?_⟩
    intro t ht
    simpa only [signedField,← mul_smul,mul_comm T σ] using hx.2 t ht
  obtain ⟨z,hz,hz',ha⟩ :=
    extend_integral_arc (ham_total hf hm) (ham_continuous hd hm) hi
  exact ⟨z,actual_of_derivative hm ha,hz,hz'⟩


theorem exclude_hamilton (compact : ArcCompactness Phase)
    (hf : CompleteFlow m) (hd : ContDiff ℝ 1 m) (hm : ∀ x, 0 < m x)
    {D σ : ℝ} {A B : Set Phase} {S : Set (Phase × ℝ × Phase)}
    (hs : IsClosed S)
    (hno : ∀ t ∈ Icc (0:ℝ) D, ∀ z : Ray, actual m z → (z 0,t,z (σ*t)) ∉ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d ε : ℝ, 0 < d → d < δ → 0 ≤ ε → ε < δ →
      ¬KeepTime (signedField m σ) A B S D d ε := by
  have hy : Continuous (signedField m σ) := by
    unfold signedField
    exact (ham_continuous hd hm).const_smul σ
  apply timed_exclusion compact hy hs
  intro t ht x hx hmem
  obtain ⟨z,hz,h0,h1⟩ := physical_arc hf hd hm hx
  exact hno t ht z hz (by rwa [h0,h1])

#print axioms ham_continuous
#print axioms ham_derivative
#print axioms actual_of_derivative
#print axioms ham_total
#print axioms physical_arc
#print axioms exclude_hamilton

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
