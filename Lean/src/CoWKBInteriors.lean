import CoWKBResolvent

/-! Paper 1535–1539. The outer source is zero near the observation disk.
Use the local equation there rather than assuming a global bound on S. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Direct.Cut Helmholtz.Paper.SmoothRows
open Helmholtz.Concentration.LocalResolvent

variable {n : Medium} {R : Resolvent} {k L C D A B : ℝ}

def localEquation (L k : ℝ) (n : Medium) (u F : Wave) :=
  ∀ φ : Wave, testIn L φ →
    let g := fun x ↦ u x * (-((1/k:ℝ):ℂ)^2*lap φ x) -
      ((n x:ℂ)*u x + ((1/k:ℝ):ℂ)^2*F x)*φ x
    Integrable g volume ∧ (∫ x : Helmholtz.Direct.Cut.Plane, g x) = 0

def diskInterior (L l P : ℝ) :=
  0 < l → l < L → ∀ k : ℝ, 1 ≤ k → ∀ n : Medium, (∃ M, ∀ x, |n x| ≤ M) → ∀ (u F : Wave) (g f : Space),
    Continuous u → Continuous n → agreesOn u g L → agreesOn F f L →
    localEquation L k n u F →
    scaledH2 l (1/k) u (P*(‖g‖ + ‖f‖/k^2 + ‖g‖*(⨆ x : Helmholtz.Direct.Cut.Plane, |n x|)))

theorem interior_gain {U V P E : ℝ} (hk : 1 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hu : U ≤ A/(k*Real.sqrt k))
    (hv : V ≤ B/Real.sqrt k) :
    P*(U + V/k^2 + U*E) ≤ P*(A+B+A*E)/(k*Real.sqrt k) := by
  have hk' : 0 < k := by linarith
  have hs := Real.sqrt_pos.mpr hk'
  have hv' : V/k^2 ≤ B/(k*Real.sqrt k) := by
    rw [div_le_iff₀ (by positivity : 0 < k^2)]
    refine hv.trans ?_
    field_simp
    nlinarith
  rw [mul_div_assoc,add_div,add_div]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hu hv') (by rw [mul_div_right_comm A E]; exact mul_le_mul_of_nonneg_right hu hE)) hP

theorem interior_remainder {u q f : Space} {l P : ℝ} {v F : Wave}
    (hk : 1 ≤ k) (hc : 0 ≤ C) (hd : 0 ≤ D) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : ‖R‖ ≤ C/k) (hu : ‖u‖ ≤ A/(k^2*Real.sqrt k))
    (hq : ‖q‖ ≤ D*‖u‖) (hf : ‖f‖ ≤ B/Real.sqrt k)
    (hl : 0 < l) (hl' : l < L) (hP : 0 ≤ P) (hi : diskInterior L l P)
    (hv : agreesOn v (correctedWave R k u q f) L) (hF : agreesOn F f L)
    (hn : Continuous n) (hcn : Continuous v) (he : localEquation L k n v F)
    (hs : ∀ x, |n x| ≤ D+1) :
    let G := A+C*D*A+C*B
    scaledH2 l (1/k) v (P*(G+B+G*(D+1))/(k*Real.sqrt k)) := by
  have h0 := cutoff_correction hk hc hd ha hb hr hu hq hf
  have hn' : (⨆ x : Helmholtz.Direct.Cut.Plane, |n x|) ≤ D+1 := ciSup_le hs
  apply (hi hl hl' k hk n ⟨D+1,hs⟩ v F _ _ hcn hn hv hF he).mono
  refine le_trans ?_ (interior_gain hk (by positivity) hb hP (by positivity) h0 hf)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn' (norm_nonneg _))) hP

#print axioms interior_gain
#print axioms interior_remainder
end Helmholtz.Paper.WKB
end
