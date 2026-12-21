import HourEReverse
import P1S5Close
import TravelUniform
import UniformTaylor

/-! The paper uses the pair-dependent C² size, not the radius of the
fixed admissible class, in the leading amplitude error. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data Metric
open Helmholtz.Simple.OpticalVariation
open Helmholtz.Concentration.P1S5Geometry (closeTwo flatHalf small_close contrast_positive_order
  linear_path linear_cost)
open Helmholtz.Concentration.BTwo (flux traceFlux velocity sqrt_lipschitz_at_one)
open scoped Real ContDiff
set_option maxHeartbeats 1800000

variable {B M ε β : ℝ} {l : ℕ} {n : Medium} {p q : Plane}

theorem sizeE (hn : n ∈ smallClass l β ε) (hl : 2 ≤ l) :
    closeTwo n.n (twoSize n) ∧ twoSize n ≤ ε ∧ flatHalf n.n := by
  obtain ⟨hc,hf⟩ := small_close hn hl
  obtain ⟨_,hd,A,D,hD,hA,ha,_⟩ := hn
  let g := fun j z => ‖iteratedFDeriv ℝ j (fun y => n.n y - 1) z‖
  have hsup (j : ℕ) (hj : j ≤ l) :
      (∀ z, g j z ≤ uniformJet n.n j) ∧ uniformJet n.n j ≤ A j := by
    have hh : ∀ y ∈ Set.range (g j), y ≤ A j := by
      rintro _ ⟨z,rfl⟩
      exact ha j hj z
    exact ⟨fun z => le_csSup ⟨A j,hh⟩ (mem_range_self z),csSup_le (range_nonempty _) hh⟩
  have hnn (j : ℕ) (hj : j ∈ Finset.range 3) : 0 ≤ uniformJet n.n j := by
    have hj' : j < 3 := Finset.mem_range.mp hj
    exact (norm_nonneg _).trans ((hsup j (by omega)).1 0)
  have hh (j : ℕ) (hj : j < 3) (z : Plane) :
      ‖iteratedFDeriv ℝ j (fun y => n.n y - 1) z‖ ≤ twoSize n :=
    ((hsup j (by omega)).1 z).trans
      (Finset.single_le_sum hnn (Finset.mem_range.mpr hj))
  refine ⟨⟨hc.1,?_⟩,?_,hf⟩
  · intro z
    have h0 := hh 0 (by decide) z
    have h1 := hh 1 (by decide) z
    have h2 := hh 2 (by decide) z
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h0
    rw [contrast_positive_order hd (by omega : 1 ≤ l) (by decide),norm_iteratedFDeriv_one] at h1
    rw [contrast_positive_order hd hl (by decide),← norm_iteratedFDeriv_fderiv (n:=1),
      norm_iteratedFDeriv_one] at h2
    exact ⟨h0,h1,h2⟩
  · calc
      twoSize n ≤ ∑ j ∈ Finset.range 3, A j := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        exact (hsup j (by omega)).2
      _ ≤ ∑ j ∈ Finset.range (l+1), A j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intro i hi _
        exact (norm_nonneg _).trans (ha i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) 0)
      _ ≤ ε := by linarith

theorem innerE_chord {e : Plane} (he : ‖e‖ = 1) (hv : ‖q-p‖ • e = q-p) :
    inner ℝ e (q-p) = ‖q-p‖ := by
  calc
    _ = inner ℝ e (‖q-p‖ • e) := by rw [hv]
    _ = _ := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he]; ring

theorem lowerE_length {P : Plane → ℝ} (hP : ContDiff ℝ 1 P)
    (hp : p ∈ disk B) (hq : q ∈ disk B) (n : Medium)
    (e : Plane) (a : ℝ)
    (h : ∀ x ∈ disk B, ∀ v, flux P e a x v ≤ Real.sqrt (n.n x)*‖v‖) :
    inner ℝ e (q-p) + a*(P q-P p) ≤ distance B p q n.n := by
  refine le_csInf ⟨_,_,linear_path hp hq,rfl⟩ ?_
  rintro _ ⟨γ,hγ,rfl⟩
  have ht := fluxE_integral hγ hP e a
  rw [← ht.2]
  exact intervalIntegral.integral_mono_on zero_le_one ht.1
    (length_integrable hγ n.cont.continuousOn)
    (fun t ht' => h _ (hγ.2.2.2 ht') (Helmholtz.Concentration.BTwo.velocity γ t))

theorem lengthE_relative (hn : closeTwo n.n M) (hm : M ≤ 1/2)
    (hp : p ∈ disk B) (hq : q ∈ disk B) :
    |distance B p q n.n - ‖q-p‖| ≤ M * ‖q-p‖ := by
  have hm' := hn.sign
  have h (x : Plane) := abs_le.mp ((sqrt_lipschitz_at_one _).trans (hn.2 x).1)
  obtain ⟨e,he,hv⟩ := unitE_direction (q-p)
  have hu : distance B p q n.n ≤ (1+M)*‖q-p‖ :=
    (competitor (linear_path hp hq) n.n).trans
      (linear_cost hp hq (by positivity) (fun x _ => by linarith [(h x).2]))
  have hl : (1-M)*‖q-p‖ ≤ distance B p q n.n := by
    have hw : inner ℝ ((1-M) • e) (q-p) + 0*((0:ℝ)-0) = (1-M)*‖q-p‖ := by
      rw [real_inner_smul_left,innerE_chord he hv,zero_mul,add_zero]
    rw [← hw]
    apply lowerE_length (P:=fun _ => 0) contDiff_const hp hq
    intro x _ v
    rw [flux,zero_mul,add_zero,real_inner_smul_left]
    have hi : inner ℝ e v ≤ ‖v‖ := by
      simpa [he] using (le_abs_self _).trans (abs_real_inner_le_norm e v)
    exact (mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ 1-M)).trans
      (mul_le_mul_of_nonneg_right (by linarith [(h x).1]) (norm_nonneg _))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem halfE_quadratic (hn : closeTwo n.n M) (hf : flatHalf n.n)
    {v : Plane} (hv : ‖v‖ = 1) {c : ℝ} (hc : 1/2 < c) (x : Plane) :
    1 - M*(inner ℝ v x-c)^2 ≤ n.n x := by
  let y := x - (inner ℝ v x-c) • v
  have hy : 1/2 < ‖y‖ := by
    have hi : inner ℝ v y = c := by
      unfold y
      rw [inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hv]
      ring
    have hh := (le_abs_self _).trans (abs_real_inner_le_norm v y)
    rw [hi,hv,one_mul] at hh
    exact hc.trans_le hh
  have h := Helmholtz.Concentration.Virial.quadraticTaylor hn.sign
    (hn.1.differentiable (by norm_num)) hn.second y x
  have he : x-y = (inner ℝ v x-c) • v := sub_sub_cancel _ _
  rw [hf y hy,hf.derivative hy,ContinuousLinearMap.zero_apply,sub_zero,he,norm_smul,hv,
    mul_one,Real.norm_eq_abs,sq_abs] at h
  linarith [(abs_le.mp h).1]

end Helmholtz.P1S5Flow.Perturb
end
