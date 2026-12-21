import CoWKBJetPatch

/-! Paper 1532–1535. Put the free Hankel factors into one complex amplitude
multiplying each WKB coefficient. Three and two integrations give the
same k^(-5/2) strength. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

variable {S : Set Plane} {Y : Velocity} {r ψ : ScalarField}
    {a c p q : Amplitude} {A B D k : ℝ}

def outerIntegral (S : Set Plane) (k : ℝ) (ψ : ScalarField)
    (a c p q : Amplitude) :=
  (Real.sqrt k:ℂ) * phaseIntegral S k ψ (a*p) +
    phaseIntegral S k ψ (c*q) / (Real.sqrt k:ℂ)

def tailCost (S : Set Plane) (A B D : ℝ) :=
  (partsCost 3 A * (2^3*B*D) + partsCost 2 A * (2^2*B*D)) * (volume S).toReal

theorem support_factor (a p : Amplitude) : tsupport (a*p) ⊆ tsupport p := by
  apply closure_mono
  intro x hx hp
  exact hx (by simp [show p x = 0 from hp])

theorem combine_powers {u v : ℂ} (hk : 0 < k) (ha : ‖u‖ ≤ A/k^3)
    (hb : ‖v‖ ≤ B/k^2) :
    ‖(Real.sqrt k:ℂ)*u+v/(Real.sqrt k:ℂ)‖ ≤ (A+B)/(k^2*Real.sqrt k) := by
  have hs := Real.sqrt_pos.mpr hk
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left ha hs.le)
    (div_le_div_of_nonneg_right hb hs.le)).trans_eq ?_
  field_simp
  nlinarith [congrArg (fun t : ℝ ↦ A*t) (Real.sq_sqrt hk.le)]

theorem outer_five_halves (hB : DivergenceRule) (ho : IsOpen S) (hm : volume S ≠ ⊤)
    (hV : ContDiffOn ℝ 1 (normalizedField Y r) S)
    (hψ : ContDiffOn ℝ 1 ψ S) (hy : ∀ z ∈ S, r z * transport Y ψ z = 1)
    (hA : 0 ≤ A) (hB' : 0 ≤ B) (hD : 0 ≤ D)
    (hr : jetBound Y S 2 A (asComplex r)) (hd : jetBound Y S 2 A (drift Y r))
    (ha : jetBound Y S 3 B a) (hc : jetBound Y S 2 B c)
    (hp : jetBound Y S 3 D p) (hq : jetBound Y S 2 D q)
    (hp' : HasCompactSupport p) (hq' : HasCompactSupport q)
    (hs : tsupport p ⊆ S) (hs' : tsupport q ⊆ S) (hk : 0 < k) :
    ‖outerIntegral S k ψ a c p q‖ ≤ tailCost S A B D/(k^2*Real.sqrt k) := by
  have hu := nonstationary hB ho hm hV hψ hy hA (by positivity : 0 ≤ (2:ℝ)^3*B*D)
    hr hd (ha.times ho hB' hD hp)
    (IsCompact.of_isClosed_subset hp' (isClosed_tsupport _) (support_factor a p))
    ((support_factor a p).trans hs) hk
  have hv := nonstationary hB ho hm hV hψ hy hA (by positivity : 0 ≤ (2:ℝ)^2*B*D)
    (hr.restrict (by decide)) (hd.restrict (by decide)) (hc.times ho hB' hD hq)
    (IsCompact.of_isClosed_subset hq' (isClosed_tsupport _) (support_factor c q))
    ((support_factor c q).trans hs') hk
  unfold tailCost
  rw [add_mul]
  exact combine_powers hk hu hv

#print axioms support_factor
#print axioms combine_powers
#print axioms outer_five_halves
end Helmholtz.Paper.WKB
end
