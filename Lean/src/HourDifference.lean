import WFB3NormBridge
import Helmholtz.SpectralTaylor

/- A finite difference proof of the uniform high-frequency estimate in
   (taylorcut). Taking l+1 differences avoids a moment assumption on the
   cutoff. Every translated term will later be integrated at its own scale. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Data Helmholtz.P1S5Flow Helmholtz.Nontrapping
open Set MeasureTheory
open scoped ContDiff

def regular (l : ℕ) (β ε : ℝ) : Set Medium :=
  {u | let f := fun z => u.n z - 1
       ContDiff ℝ l f ∧
       ∃ B : ℕ → ℝ, ∃ D : ℝ, 0 ≤ D ∧ (∑ j ∈ Finset.range (l+1), B j) + D ≤ ε ∧
         (∀ j ≤ l, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ B j) ∧
         ∀ x y, ‖iteratedFDeriv ℝ l f x - iteratedFDeriv ℝ l f y‖ ≤ D * ‖x-y‖^β}


theorem small_regular {l : ℕ} {β ε : ℝ} : smallClass l β ε ⊆ regular l β ε :=
  fun _ hu => hu.2

section
open scoped ENNReal
variable {l : ℕ} {β ε : ℝ} {u v : Medium}

theorem regular_pointwise (hu : u ∈ regular l β ε) (x : Helmholtz.Data.Plane) :
    ‖u.n x - 1‖ ≤ ε := by
  obtain ⟨_,B,D,hD,hbd,hB,_⟩ := hu
  have h₀ := hB 0 (Nat.zero_le _) x
  rw [norm_iteratedFDeriv_zero] at h₀
  have hsum : B 0 ≤ ∑ j ∈ Finset.range (l+1), B j :=
    Finset.single_le_sum (f := B)
      (fun j hj => (norm_nonneg _).trans (hB j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x))
      (Finset.mem_range.mpr (Nat.succ_pos _))
  exact h₀.trans (hsum.trans ((le_add_of_nonneg_right hD).trans hbd))

theorem regular_uniform_bound (hu : u ∈ regular l β ε) (hv : v ∈ regular l β ε) :
    uniformError u v ≤ 2*ε := by
  have he := (norm_nonneg _).trans (regular_pointwise hu 0)
  have h : ∀ᵐ z ∂(volume : Measure Helmholtz.Data.Plane), ‖(u.linf-v.linf) z‖ ≤ 2*ε := by
    filter_upwards [u.linf_ae,v.linf_ae,Lp.coeFn_sub u.linf v.linf] with z hz hw hi
    rw [hi,Pi.sub_apply,hz,hw,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (regular_pointwise hu z) (regular_pointwise hv z))
  unfold uniformError
  rw [Lp.norm_def,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound h)).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem regular_energy_bound (hu : u ∈ regular l β ε) (hv : v ∈ regular l β ε) :
    energyError u v ≤ supportCost * (2*ε) :=
  (energy_le_uniform u v).trans
    (mul_le_mul_of_nonneg_left (regular_uniform_bound hu hv) supportCost_pos.le)


end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def step (f : Helmholtz.Data.Plane → E) (h : Helmholtz.Data.Plane) : ℕ → Helmholtz.Data.Plane → E
  | 0 => f
  | n+1 => fun x => step f h n x - step f h n (h+x)

theorem step_hasDeriv {f : Helmholtz.Data.Plane → E} (hf : Differentiable ℝ f)
    (h : Helmholtz.Data.Plane) (n : ℕ) (x : Helmholtz.Data.Plane) :
    HasFDerivAt (step f h n) (step (fderiv ℝ f) h n x) x := by
  induction n generalizing x with
  | zero => exact (hf x).hasFDerivAt
  | succ n ih =>
    have hs : HasFDerivAt (fun z : Helmholtz.Data.Plane => h+z) (ContinuousLinearMap.id ℝ Helmholtz.Data.Plane) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).const_add h
    have ht := (ih (h+x)).comp x hs
    simpa only [step,Function.comp_def,ContinuousLinearMap.comp_id, Pi.sub_def] using! (ih x).sub ht

theorem step_holder {f : Helmholtz.Data.Plane → E} {β D : ℝ} {l : ℕ}
    (hb : 0 < β) (hf : ContDiff ℝ l f)
    (hs : ∀ x y, ‖iteratedFDeriv ℝ l f x - iteratedFDeriv ℝ l f y‖ ≤ D * ‖x-y‖^β)
    (h x : Helmholtz.Data.Plane) :
    ‖step f h (l+1) x‖ ≤ D * ‖h‖^((l:ℝ)+β) := by
  induction l generalizing E f x with
  | zero =>
    have ht := hs x (h+x)
    rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,Function.comp_apply,
      ← dist_eq_norm,LinearIsometryEquiv.dist_map,dist_eq_norm,norm_sub_rev (x : Helmholtz.Data.Plane),
      add_sub_cancel_right] at ht
    simpa only [step,Nat.cast_zero,zero_add] using ht
  | succ l ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at hf
    have hd := step_hasDeriv hf.1 h (l+1)
    have bound (z : Helmholtz.Data.Plane) :
        ‖fderiv ℝ (step f h (l+1)) z‖ ≤ D * ‖h‖^((l:ℝ)+β) := by
      rw [(hd z).fderiv]
      apply ih hf.2.2
      intro a b
      have ht := hs a b
      simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply] at ht
      rw [← dist_eq_norm, LinearIsometryEquiv.dist_map, dist_eq_norm] at ht
      exact ht
    have hm := (convex_univ : Convex ℝ (univ : Set Helmholtz.Data.Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hd z).differentiableAt) (fun z _ => bound z)
      (mem_univ (h+x)) (mem_univ x)
    rw [norm_sub_rev (x : Helmholtz.Data.Plane),add_sub_cancel_right] at hm
    rw [Nat.cast_succ,show (l:ℝ)+1+β = l+β+1 by ring,
      Real.rpow_add_of_nonneg (norm_nonneg _) (by positivity) zero_le_one,
      Real.rpow_one,← mul_assoc]
    exact hm

theorem contrast_step {l : ℕ} {β ε : ℝ} {u : Medium}
    (hb : 0 < β) (hu : u ∈ regular l β ε) (h x : Helmholtz.Data.Plane) :
    ‖step (fun z => u.n z - 1) h (l+1) x‖ ≤ ε * ‖h‖^((l:ℝ)+β) := by
  obtain ⟨hf,B,D,_,hcost,hjet,hs⟩ := hu
  have hB : 0 ≤ ∑ j ∈ Finset.range (l+1), B j :=
    Finset.sum_nonneg fun j hj => (norm_nonneg _).trans
      (hjet j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x)
  exact (step_holder hb hf hs h x).trans
    (mul_le_mul_of_nonneg_right (by linarith : D ≤ ε) (by positivity))

theorem step_difference (u v : Medium) (h : Helmholtz.Data.Plane) (n : ℕ) (x : Helmholtz.Data.Plane) :
    step (mediumDifference u v) h n x =
      ((step (fun z => u.n z - 1) h n x - step (fun z => v.n z - 1) h n x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simp [step,mediumDifference]
  | succ n ih =>
    simp only [step,ih,Complex.ofReal_sub]
    ring

theorem pair_step {l : ℕ} {β ε : ℝ} {u v : Medium}
    (hb : 0 < β) (hu : u ∈ regular l β ε) (hv : v ∈ regular l β ε)
    (h x : Helmholtz.Data.Plane) :
    ‖step (mediumDifference u v) h (l+1) x‖ ≤ 2*ε * ‖h‖^((l:ℝ)+β) := by
  rw [step_difference,Complex.norm_real,two_mul,add_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (contrast_step hb hu h x) (contrast_step hb hv h x))

end Helmholtz.Simple.Diff
end
