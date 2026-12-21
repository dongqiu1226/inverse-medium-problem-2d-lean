import NextB3Symbol

/-! The exterior cutoff factor is explicitly a sum of fixed cutoff
derivatives times the two scalar Hankel columns. The frequency in the
radial derivative is absorbed by the two square roots of k. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell
open Helmholtz.Data (Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB
open Helmholtz.Direct.Comparison (freeKernel)
open Helmholtz.Simple.PhaseLift (wave)
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1800000

variable {H : Profile} {χ : ScalarField} {k L U V A B C : ℝ} {x z : Plane} {S : Set Plane}

theorem free_part (h : Relations H) (hk : 0 < k) (hz : z ≠ x) (i : Fin 2) :
    dirOne (freeKernel H k x) z i = Complex.I/4 *
      (((k*dirOne (radialDist x) z i:ℝ):ℂ)*(-H 1 (k*‖z-x‖))) := by
  have hr := (radius_smooth hz).diff
  have hr' := mul_pos hk (norm_sub_pos_iff.mpr hz)
  have hd := (((h.1 (k*‖z-x‖) hr').hasFDerivAt.comp z
    (hr.hasFDerivAt.const_mul k))).const_mul (Complex.I/4)
  change fderiv ℝ (fun y => Complex.I/4 * (H 0 ∘ fun w => k * radialDist x w) y)
    z (basisVec i) = _
  rw [hd.fderiv]
  simp [ContinuousLinearMap.smulRight_apply,Complex.real_smul,dirOne,mul_assoc]

def crossRadial (χ r : ScalarField) : ScalarField :=
  part 0 χ * part 0 r + part 1 χ * part 1 r

def factored (H : Profile) (χ : ScalarField) (k : ℝ) (r : ScalarField) : Amplitude :=
  (fun _ => Complex.I/4) *
    (((fun _ => (k:ℂ)⁻¹) * asComplex (laplace χ)) * (column H 0 k 0 ∘ r) +
     (-((fun _ => (2:ℂ)) * asComplex (crossRadial χ r))) * (column H 1 k 0 ∘ r))

theorem factor_eq (h : Relations H) (hk : 0 < k) (hz : z ≠ x) :
    factored H χ k (radialDist x) z = shellFactor χ H k x z := by
  have he : (Real.sqrt k:ℂ)^2 = (k:ℂ) := by exact_mod_cast Real.sq_sqrt hk.le
  have h₀ : (Real.sqrt k:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hk).ne'
  have h₁ : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [shellFactor,outerTerm,crossDerivative,Fin.sum_univ_two,free_part h hk hz,free_part h hk hz]
  simp only [factored,crossRadial,Pi.mul_apply,Pi.add_apply,Pi.neg_apply,Function.comp_apply,
    asComplex,part,column,pow_zero,mul_one,iteratedDeriv_zero,raw,freeKernel,
    radialDist,Complex.ofReal_add,Complex.ofReal_mul,wave,PhaseLift.wave]
  field_simp
  <;> ring_nf
  <;> simp only [he]
  <;> ring

theorem cross_rect (ho : IsOpen S) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hχ : Rect S 4 C χ) {r : ScalarField} (hr : Rect S 4 A r) :
    Rect S 3 (combination C A 3) (crossRadial χ r) :=
  ((hχ.next 0).times ho hC hA (hr.next 0)).plus ho
    ((hχ.next 1).times ho hC hA (hr.next 1))

def factorCost (A B C : ℝ) :=
  let u : ℝ := 2^3*1*C
  let v : ℝ := 2^3*2*combination C A 3
  (2:ℝ)^3*1*(2^3*u*B+2^3*v*B)

theorem factor_rect (ho : IsOpen S) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hχ : Rect S 4 C χ) (hχ' : Rect S 3 C (laplace χ))
    {r : ScalarField} (hr : Rect S 4 A r)
    (hh : ∀ ν : ℕ, ν ≤ 1 → Rect S 3 B (column H ν k 0 ∘ r)) (hk : 1 ≤ k) :
    Rect S 3 (factorCost A B C) (factored H χ k r) := by
  have hi : ‖(k:ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hk)]
    exact inv_le_one_of_one_le₀ hk
  have he : ‖Complex.I/4‖ ≤ 1 := by rw [norm_div,Complex.norm_I]; norm_num
  have h₂ : ‖(2:ℂ)‖ ≤ (2:ℝ) := by norm_num
  have hc := cross_rect ho hA hC hχ hr
  have h' := combine_nonneg hC hA 3
  have h₁ := (Rect.constant S 3 _ hi).times ho zero_le_one hC (hχ'.complex ho)
  have h₃ := ((Rect.constant S 3 _ h₂).times ho (by norm_num) h' (hc.complex ho)).neg ho
  have hu := h₁.times ho (by positivity) hB (hh 0 (by decide))
  have hv := h₃.times ho (by positivity) hB (hh 1 le_rfl)
  exact (Rect.constant S 3 _ he).times ho zero_le_one (by positivity) (hu.plus ho hv)

theorem shell_bounds (hr : Relations H) (h : HankelSymbol H) (hU : L < U)
    (V : ℝ) (hχ : ContDiff ℝ ∞ χ) (hB : 0 ≤ B) :
    ∃ K D : ℝ, 1 ≤ K ∧ 0 ≤ D ∧ ∀ Y : Velocity, Coords (annulus U V) 3 B Y →
      ∀ k : ℝ, K ≤ k → ∀ x : Plane, ‖x‖ ≤ L →
        jetBound Y (annulus U V) 3 D (shellFactor χ H k x) := by
  obtain ⟨A,hA,ha⟩ := radial_rect hU V
  obtain ⟨C,hC,hc,hc'⟩ := cutoff_rect hχ U V
  obtain ⟨K,J,hK,hJ,hg⟩ := symbol_rect h (sub_pos.mpr hU) hA.le
  have hF : 0 ≤ factorCost A J C := by unfold factorCost combination; positivity
  refine ⟨K,flowCost B 3 (factorCost A J C),hK,flow_cost_nn hF _ _,?_⟩
  intro Y hy k hk x hx
  have ho := annulus_open U V
  have hs (z : Plane) (hz : z ∈ annulus U V) : U-L ≤ radialDist x z :=
    (radial_clear hx (annulus_subset _ _ hz)).1
  have hh := factor_rect ho hA.le hJ hC.le hc hc' (ha x hx)
    (fun ν hν => hg k hk ν hν _ ho _ (ha x hx).down hs) (hK.trans hk)
  apply along ho hB hF hy
  apply hh.congr ho
  intro z hz
  exact factor_eq hr (zero_lt_one.trans_le (hK.trans hk))
    (norm_sub_pos_iff.mp ((sub_pos.mpr hU).trans_le (hs z hz)))

#print axioms factor_eq
#print axioms shell_bounds
end Helmholtz.Simple.Upper.Defect.Shell
end
