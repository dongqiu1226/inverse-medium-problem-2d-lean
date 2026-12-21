import CoLapBound
import CoWKBFreeTail

/-! Lemma 5.2, lines 1535–1538. Use the same cut resolvent as in 4.5,
for -Δ-k²n. Its norm gain compensates one power of k² in the
first resolvent identity. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Direct.Cut Helmholtz.Paper.SmoothRows
open Helmholtz.Concentration.LocalResolvent

variable {n : Medium} {R : Resolvent} {k L C D A B : ℝ}

def correctedWave (R : Resolvent) (k : ℝ) (u q f : Space) :=
  u + ((k:ℂ)^2) • R q + R f

theorem cutoff_correction {u q f : Space} (hk : 1 ≤ k)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : ‖R‖ ≤ C/k) (hu : ‖u‖ ≤ A/(k^2*Real.sqrt k))
    (hq : ‖q‖ ≤ D*‖u‖) (hf : ‖f‖ ≤ B/Real.sqrt k) :
    ‖correctedWave R k u q f‖ ≤ (A+C*D*A+C*B)/(k*Real.sqrt k) := by
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hs := Real.sqrt_pos.mpr hk'
  have hq' : ‖R q‖ ≤ C/k*(D*(A/(k^2*Real.sqrt k))) :=
    (R.le_opNorm q).trans (mul_le_mul hr
      (hq.trans (mul_le_mul_of_nonneg_left hu hd)) (norm_nonneg _) (by positivity))
  have hf' : ‖R f‖ ≤ C/k*(B/Real.sqrt k) :=
    (R.le_opNorm f).trans (mul_le_mul hr hf (norm_nonneg _) (by positivity))
  have hu' : ‖u‖ ≤ A/(k*Real.sqrt k) :=
    hu.trans (div_le_div_of_nonneg_left ha (by positivity)
      (mul_le_mul_of_nonneg_right (by nlinarith) hs.le))
  unfold correctedWave
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk']
  refine (add_le_add (add_le_add hu' (mul_le_mul_of_nonneg_left hq' (sq_nonneg _)))
    hf').trans_eq ?_
  field_simp
  <;> ring

theorem cutoff_multiplier (hn : Continuous n) (hd : ∀ x, |n x-1| ≤ D)
    (u : Space) :
    ∃ q : Space, (∀ᵐ x : Helmholtz.Concentration.Plane, q x = ((n x:ℂ)-1)*u x) ∧ ‖q‖ ≤ D*‖u‖ := by
  obtain ⟨q,hq,hb⟩ := times_medium (n:=fun x ↦ n x-1) (hn.sub continuous_const) hd u
  exact ⟨q,by simpa using hq,hb⟩

theorem physical_correction {u q f : Space} {v U W F : Wave}
    (hu : agreesOn U u L) (hq : agreesOn W (R q) L) (hf : agreesOn F (R f) L)
    (hv : ∀ x, ‖x‖ ≤ L → v x = U x + (k:ℂ)^2 * W x + F x) :
    agreesOn v (correctedWave R k u q f) L := by
  filter_upwards [hu,hq,hf,Lp.coeFn_add (u + ((k:ℂ)^2) • R q) (R f),
    Lp.coeFn_add u (((k:ℂ)^2) • R q),Lp.coeFn_smul ((k:ℂ)^2) (R q)]
      with x h₁ h₂ h₃ h₄ h₅ h₆
  intro hx
  rw [correctedWave,h₄,Pi.add_apply,h₅,Pi.add_apply,h₆,Pi.smul_apply,smul_eq_mul,
    h₁ hx,h₂ hx,h₃ hx,hv x hx]

#print axioms cutoff_correction
#print axioms cutoff_multiplier
#print axioms physical_correction
end Helmholtz.Paper.WKB
end
