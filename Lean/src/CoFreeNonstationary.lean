import CoFreeDivergence

/-! Paper 1533–1535. Iterate only on compactly supported amplitudes;
a single constant controls all the physical parameters in the hypotheses. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

variable {S : Set Plane} {Y : Velocity} {r ψ : ScalarField} {f : Amplitude}
  {k A B : ℝ} {n : ℕ}

def drift (Y : Velocity) (r : ScalarField) :=
  asComplex (divergence (normalizedField Y r))

theorem free_integral_bound (hm : volume S ≠ ⊤) (k : ℝ) (ψ : ScalarField)
    (hb : ∀ x ∈ S, ‖f x‖ ≤ B) :
    ‖phaseIntegral S k ψ f‖ ≤ B * (volume S).toReal := by
  apply norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr hm)
  intro x hx
  rw [norm_mul,oscillation_unit,one_mul]
  exact hb x hx

theorem iterated_integral (hB : DivergenceRule) (ho : IsOpen S)
    (hV : ContDiffOn ℝ 1 (normalizedField Y r) S)
    (hp : ContDiffOn ℝ 1 ψ S) (hy : ∀ z ∈ S, r z * transport Y ψ z = 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : jetBound Y S (n-1) A (asComplex r))
    (hd : jetBound Y S (n-1) A (drift Y r))
    (hj : jetBound Y S n B f) (hf : HasCompactSupport f) (hs : tsupport f ⊆ S)
    (hk : 0 < k) :
    k^n*‖phaseIntegral S k ψ f‖ =
      ‖phaseIntegral S k ψ (ibpPower Y (asComplex r) (drift Y r) n f)‖ := by
  induction n generalizing f B with
  | zero => simp [ibpPower]
  | succ n ih =>
    have hi := congrArg norm
      (integrate_once (k:=k) hB ho hV hp hy (hj.smooth_one hs) hf hs)
    rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hk,one_mul,norm_neg] at hi
    rw [pow_succ,mul_assoc,hi,ibpPower]
    exact ih (B:=2*2^n*A*B) (by positivity) (hr.restrict (by omega))
      (hd.restrict (by omega)) (ibp_one ho ha hb hr hd hj)
      (compact_step Y (asComplex r) (drift Y r) hf) ((step_support Y (asComplex r) (drift Y r) f).trans hs)

theorem nonstationary (hB : DivergenceRule) (ho : IsOpen S) (hm : volume S ≠ ⊤)
    (hV : ContDiffOn ℝ 1 (normalizedField Y r) S)
    (hp : ContDiffOn ℝ 1 ψ S) (hy : ∀ z ∈ S, r z * transport Y ψ z = 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : jetBound Y S (n-1) A (asComplex r))
    (hd : jetBound Y S (n-1) A (drift Y r))
    (hj : jetBound Y S n B f) (hf : HasCompactSupport f) (hs : tsupport f ⊆ S)
    (hk : 0 < k) :
    ‖phaseIntegral S k ψ f‖ ≤ partsCost n A * B * (volume S).toReal / k^n := by
  rw [le_div_iff₀ (pow_pos hk _),mul_comm,iterated_integral hB ho hV hp hy ha hb hr hd hj hf hs hk]
  exact free_integral_bound hm k ψ (ibp_bound ho ha hb hr hd hj)

#print axioms free_integral_bound
#print axioms iterated_integral
#print axioms nonstationary
end Helmholtz.Paper.WKB
end
