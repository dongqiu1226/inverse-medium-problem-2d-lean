import InxMoments
import AngularPair

/-!
Lemma 5.8, TeX 2044–2047. Sum of all operator sup norms through
order l and the β-Hölder seminorm of order l. Both the Lipschitz
endpoint and fractional exponents are obtained on the full plane.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ContDiff

namespace Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Concentration

def HolderBudget (l : ℕ) (β C : ℝ) (f : Plane → ℝ) : Prop :=
  ContDiff ℝ l f ∧ ∃ B : ℕ → ℝ, ∃ D : ℝ, 0 ≤ D ∧
  (∑ i ∈ Finset.range (l+1), B i) + D ≤ C ∧
  (∀ i : ℕ, i ≤ l → ∀ z : Plane, ‖iteratedFDeriv ℝ i f z‖ ≤ B i) ∧
  ∀ x y : Plane, ‖iteratedFDeriv ℝ l f x - iteratedFDeriv ℝ l f y‖ ≤ D * ‖x-y‖^β

theorem holder_mono {l : ℕ} {β C C' : ℝ} {f : Plane → ℝ}
    (h : HolderBudget l β C f) (hc : C ≤ C') : HolderBudget l β C' f := by
  obtain ⟨h,B,D,hd,he,hb,hf⟩ := h
  exact ⟨h,B,D,hd,he.trans hc,hb,hf⟩

theorem jet_lipschitz {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {l : ℕ} {L : ℝ}
    (h : ∀ z, ‖iteratedFDeriv ℝ (l+1) f z‖ ≤ L) (x y : Plane) :
    ‖iteratedFDeriv ℝ l f x - iteratedFDeriv ℝ l f y‖ ≤ L*‖x-y‖ := by
  have hf' : ContDiff ℝ (l+1 : ℕ) f :=
    hf.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  have hd : Differentiable ℝ (iteratedFDeriv ℝ l f) :=
    hf'.differentiable_iteratedFDeriv (m := l) (by exact_mod_cast Nat.lt_succ_self l)
  have hl (z : Plane) : ‖fderiv ℝ (iteratedFDeriv ℝ l f) z‖ ≤ L := by
    rw [norm_fderiv_iteratedFDeriv]
    exact h z
  exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hd z) (fun z _ ↦ hl z) (mem_univ y) (mem_univ x)

theorem small_power {x β : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    (hβ : β ≤ 1) : x ≤ x^β := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    exact Real.rpow_nonneg (by norm_num) _
  have he : x^(1-β) ≤ 1 :=
    (Real.rpow_le_rpow hx hu (sub_nonneg.mpr hβ)).trans_eq (Real.one_rpow _)
  calc
    _ = x^β * x^(1-β) := by rw [← Real.rpow_add h,show β + (1-β) = 1 by ring,Real.rpow_one]
    _ ≤ x^β * 1 := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := mul_one _

theorem holder_numeric {A N l s β d v : ℝ} (ha : 0 ≤ A) (hN : 1 ≤ N)
    (hp : 0 ≤ β) (hβ : β ≤ 1) (hs : l+β ≤ s) (hd : 0 ≤ d)
    (h₀ : v ≤ 2*(A*N^(l-s))) (h₁ : v ≤ A*N^(l+1-s)*d) :
    v ≤ (2*A)*d^β := by
  have hn := zero_lt_one.trans_le hN
  have h : v ≤ 2*A*N^(l-s)*(N*d)^β := by
    rcases le_total (N*d) 1 with h|h
    · have hu := small_power (mul_nonneg hn.le hd) h hβ
      have he : N^(l+1-s) = N^(l-s)*N := by
        rw [show l+1-s = l-s+1 by ring,Real.rpow_add hn,Real.rpow_one]
      rw [he] at h₁
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
      rw [show 2*A*N^(l-s)*(N*d) = 2*(A*(N^(l-s)*N)*d) by ring]
      have hv : 0 ≤ A*(N^(l-s)*N)*d := by positivity
      exact h₁.trans (by linarith)
    · have hu : 1 ≤ (N*d)^β := Real.one_le_rpow h hp
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
      simpa only [mul_one,mul_assoc] using h₀
  have hm : N^(l-s+β) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hN (show l-s+β ≤ 0 by linarith)).trans_eq
      (Real.rpow_zero _)
  rw [Real.mul_rpow hn.le hd] at h
  calc
    _ ≤ _ := h
    _ = (2*A*d^β)*N^(l-s+β) := by rw [Real.rpow_add hn]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hm

theorem holder_prior {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {A N s β : ℝ} {l : ℕ}
    (ha : 0 ≤ A) (hN : 1 ≤ N) (hp : 0 ≤ β) (hβ : β ≤ 1) (hs : (l:ℝ)+β ≤ s)
    (hb : ∀ j : ℕ, j ≤ l+1 → ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A*N^((j:ℝ)-s)) :
    HolderBudget l β (((l:ℝ)+3)*A) f := by
  refine ⟨hf.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top),fun _ ↦ A,2*A,by positivity,?_,?_,?_⟩
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)
  · intro i hi z
    have h : (i:ℝ) ≤ (l:ℝ) := by exact_mod_cast hi
    refine (hb i (by omega) z).trans (mul_le_of_le_one_right ha ?_)
    exact (Real.rpow_le_rpow_of_exponent_le hN (show (i:ℝ)-s ≤ 0 by linarith)).trans_eq
      (Real.rpow_zero _)
  · intro x y
    refine holder_numeric ha hN hp hβ hs (norm_nonneg _) ?_ ?_
    · refine (norm_sub_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add (hb l (by omega) x) (hb l (by omega) y)
    · have h := jet_lipschitz hf (hb (l+1) le_rfl) x y
      simpa only [Nat.cast_add,Nat.cast_one] using h

#print axioms holder_mono
#print axioms jet_lipschitz
#print axioms small_power
#print axioms holder_numeric
#print axioms holder_prior

end Helmholtz.Optimality.AngularParity.Disk.LogTail
end
