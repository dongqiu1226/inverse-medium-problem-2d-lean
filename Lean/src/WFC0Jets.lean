import Helmholtz.Data
import Helmholtz.P1S6Oscillator

/-! TeX 2637–2654. Global C^j distances, with the same physical
coordinate as the lens and the oscillatory profile. -/
noncomputable section
open Set Helmholtz.Data
open scoped ContDiff SchwartzMap
namespace Helmholtz.Critical.WFC0

def supJet (j : ℕ) (f : Plane → ℝ) : ℝ :=
  ⨆ x, ‖iteratedFDeriv ℝ j f x‖

def cj (j : ℕ) (a b : Medium) : ℝ :=
  ∑ i ∈ Finset.range (j+1), supJet i (fun x => a.n x - b.n x)

theorem cj_nonneg (j : ℕ) (a b : Medium) : 0 ≤ cj j a b := by
  exact Finset.sum_nonneg fun i _ => Real.iSup_nonneg fun _ => norm_nonneg _

theorem cj_one {a b : Medium} (hb : ∀ z, b.n z = 1) {C D : ℝ}
    (hv : ∀ z, |a.n z - 1| ≤ C) (hd : ∀ z, ‖fderiv ℝ a.n z‖ ≤ D) :
    cj 1 a b ≤ C+D := by
  rw [cj,Finset.sum_range_succ,Finset.sum_range_one]
  apply add_le_add
  · apply ciSup_le
    intro z
    simpa only [norm_iteratedFDeriv_zero,hb,Real.norm_eq_abs] using hv z
  · apply ciSup_le
    intro z
    simp only [hb,norm_iteratedFDeriv_one,fderiv_sub_const]
    exact hd z

open Helmholtz.Instability.P1Flow

theorem cj_ripple {ℓ : Plane →L[ℝ] ℝ} {χ : Plane → ℝ} (hl : ‖ℓ‖ ≤ 1)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℝ, 1 ≤ N → ∀ b : ℝ, ∀ a a₀ : Medium,
      (∀ z, a.n z - a₀.n z = b * Helmholtz.Instability.P1Flow.ripple ℓ χ N z) →
      ∀ m ≤ j, cj m a a₀ ≤ D * |b| * N^j := by
  obtain ⟨C,hC,h⟩ := ripple_bound hl hc hs j
  have hc0 := zero_lt_one.trans_le hC
  refine ⟨((j:ℝ)+1)*C,by positivity,?_⟩
  intro N hN b a a₀ ha m hm
  have hn := zero_lt_one.trans_le hN
  have he : (fun z => a.n z - a₀.n z) = b • Helmholtz.Instability.P1Flow.ripple ℓ χ N := funext ha
  have bound (i : ℕ) (hi : i ≤ j) :
      supJet i (fun z => a.n z - a₀.n z) ≤ |b| * (C*N^j) := by
    rw [he]
    apply ciSup_le
    intro z
    have hd : ContDiffAt ℝ i (Helmholtz.Instability.P1Flow.ripple ℓ χ N) z :=
      (ripple_smooth hc ℓ N).contDiffAt.of_le (by exact_mod_cast (le_top : (i:ℕ∞) ≤ ⊤))
    rw [iteratedFDeriv_const_smul_apply hd,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((h N hN i hi z).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN hi) hc0.le)) (abs_nonneg _)
  unfold cj
  calc
    _ ≤ ∑ _i ∈ Finset.range (m+1), |b| * (C*N^j) :=
      Finset.sum_le_sum (fun i hi => bound i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm))
    _ = ((m:ℝ)+1) * (|b| * (C*N^j)) := by simp
    _ ≤ ((j:ℝ)+1) * (|b| * (C*N^j)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hm) (by positivity)
    _ = _ := by ring

#print axioms cj_nonneg
#print axioms cj_one
#print axioms cj_ripple
end Helmholtz.Critical.WFC0
end
