import CloseHamilton
import PairedProfiles

/- A scale-dependent C² profile inside the already constructed C^r
family. The constants in the endpoint comparison are independent of N
and of the amplitude exponent. No analogous bound is assumed for all
nontrapping metrics. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

theorem gradient_lipschitz {f : Plane → ℝ} (hf : ContDiff ℝ 2 f)
    {M : ℝ} (h : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) (x y : Plane) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ M*‖x-y‖ := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have he (z : Plane) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M := by
    have h' := h z
    have heq := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := f) (x := z)
    rw [norm_iteratedFDeriv_one] at heq
    exact heq.trans_le h'
  exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => he z) (mem_univ y) (mem_univ x)

theorem profile_C2_constants {q : Plane → ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hq : ContDiff ℝ r q) (hk : HasCompactSupport q) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℝ, 1 ≤ N → ∀ m : ℝ, 2 ≤ m → ∀ b : ℝ, |b| ≤ B →
      let f := profile q N 1
      let n := medium f (amplitude N m b)
      Differentiable ℝ n ∧ (∀ z, |n z-1| ≤ 1/2000) ∧
      (∀ z, ‖fderiv ℝ n z‖ ≤ 1/2000) ∧
      (∀ x y, |n x-n y| ≤ ‖x-y‖/2000) ∧
      ∀ x y, ‖fderiv ℝ n x - fderiv ℝ n y‖ ≤ ‖x-y‖/2000 := by
  obtain ⟨J,hJ,h⟩ := power_profile_jets hq hk
  refine ⟨(1/2000)/J,by positivity,?_⟩
  intro N hN m hm b hb
  let a := amplitude N m b
  let p := profile q N a
  let n := medium (profile q N 1) a
  have he : n = fun z => 1 + p z := by
    funext z
    simp [n,medium,p,profile]
  have hh : ContDiff ℝ 2 p := (profile_reg hq N a).of_le (by exact_mod_cast hr)
  have hd : Differentiable ℝ p := hh.differentiable (by norm_num)
  have hsmall (i : ℕ) (hi : i ≤ 2) (z : Plane) :
      ‖iteratedFDeriv ℝ i p z‖ ≤ 1/2000 := by
    apply (h N hN m b i (hi.trans hr) z).trans
    have hmi : (i:ℝ) ≤ 2 := by exact_mod_cast hi
    have hw : N^((i:ℝ)-m) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hN (show (i:ℝ)-m ≤ 0 by linarith)
    exact (mul_le_of_le_one_right (by positivity) hw).trans ((le_div_iff₀ hJ).mp hb)
  have hf (z : Plane) : ‖fderiv ℝ p z‖ ≤ 1/2000 := by
    simpa only [norm_iteratedFDeriv_one] using hsmall 1 (by decide) z
  have hn (z : Plane) : fderiv ℝ n z = fderiv ℝ p z := by
    rw [he]
    exact ((hd z).hasFDerivAt.const_add 1).fderiv
  change Differentiable ℝ n ∧ (∀ z, |n z-1| ≤ 1/2000) ∧
      (∀ z, ‖fderiv ℝ n z‖ ≤ 1/2000) ∧ (∀ x y, |n x-n y| ≤ ‖x-y‖/2000) ∧
      ∀ x y, ‖fderiv ℝ n x - fderiv ℝ n y‖ ≤ ‖x-y‖/2000
  refine ⟨by rw [he]; fun_prop,?_,fun z => by rw [hn]; exact hf z,?_,?_⟩
  · intro z
    rw [he,add_sub_cancel_left]
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hsmall 0 (by decide) z
  · intro x y
    have ht := (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) (fun z _ => hf z) (mem_univ y) (mem_univ x)
    rw [he,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
    exact ht.trans_eq (by ring)
  · intro x y
    rw [hn,hn]
    exact (gradient_lipschitz hh (hsmall 2 le_rfl) x y).trans_eq (by ring)

theorem profile_separation {q : Plane → ℝ} {r : ℕ} (hr : 2 ≤ r) (hq : ContDiff ℝ r q)
    (hk : HasCompactSupport q) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℝ, 1 ≤ N → ∀ m : ℝ, 2 ≤ m → ∀ b : ℝ, |b| ≤ B →
      let n := medium (profile q N 1) (amplitude N m b)
      ∀ X Y P Q : ℝ → Plane, solves n X P → solves n Y Q →
        energy n X P 0 = 1 → energy n Y Q 0 = 1 → X 0 = Y 0 →
        ∀ t ∈ Icc (0:ℝ) 2, t*‖P 0-Q 0‖ ≤ ‖X t-Y t‖ ∧
          ‖X t-Y t‖ ≤ 3*t*‖P 0-Q 0‖ := by
  obtain ⟨B,hB,h⟩ := profile_C2_constants hr hq hk
  refine ⟨B,hB,?_⟩
  intro N hN m hm b hb
  obtain ⟨hd,h₀,h₁,hf,hg⟩ := h N hN m hm b hb
  intro n X Y P Q hx hy he he' hxy t ht
  have v := close_hamilton hd h₀ (fun z => (h₁ z).trans (by norm_num)) hf hg hx hy he he' hxy t ht
  exact ⟨v.1,v.2.1⟩

#print axioms gradient_lipschitz
#print axioms profile_C2_constants
#print axioms profile_separation
end Helmholtz.Concentration.Virial
end
