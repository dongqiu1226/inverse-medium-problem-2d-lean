import P1S5Field

/-!
Class C. Lemma 5.9, source/main.tex 3021–3027, 3092–3104.
Finite Picard stages give a bound for the change in each coefficient
on the full time interval [-1,1]. This also controls inverse flows.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Real Set Helmholtz.Concentration.MetricPair
set_option maxHeartbeats 1450000

def picard (D : ℕ) (A B : ℝ) : ℕ → ℝ
  | 0 => B
  | l+1 => B + cap D (fieldCost A (picard D A B l))

variable {a : GeneratorData} {x : AngularJet} {h t α τ A B C : ℝ} {D n r : ℕ}

theorem picard_nonneg (hB : 0 ≤ B) (l : ℕ) : 0 ≤ picard D A B l := by
  cases l with
  | zero => exact hB
  | succ => exact add_nonneg hB (cap_nonneg _ _)

theorem short_integral {u : ℝ → ℂ} (ht : |t| ≤ 1) (hC : 0 ≤ C)
    (hu : ∀ s : ℝ, |s| ≤ 1 → ‖u s‖ ≤ C) : ‖∫ s in (0:ℝ)..t, u s‖ ≤ C := by
  rw [abs_le] at ht
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans
    (mul_le_of_le_one_right hC (by simpa [abs_le] using ht))
  intro s hs
  have hlo : min 0 t < s := hs.1
  have hhi : s ≤ max 0 t := hs.2
  exact hu s (abs_le.mpr ⟨(le_min (by norm_num) ht.1).trans hlo.le,
    hhi.trans (max_le (by norm_num) ht.2)⟩)

theorem increment (hh : h ∈ Ioc 0 1) (hτ : τ ∈ Icc 0 1)
    (hC : 0 ≤ C) {p : ℝ} {u v : ℂ} (hu : ‖u‖ ≤ B*h^p)
    (hv : ‖v-u‖ ≤ C*h^(p+1/2)*τ) : ‖v‖ ≤ (B+C)*h^p := by
  rw [add_mul]
  have he : ‖v‖ ≤ ‖u‖ + ‖v-u‖ := by
    have ht := norm_add_le u (v-u)
    rw [show u + (v-u) = v by ring] at ht
    exact ht
  exact he.trans (add_le_add hu (hv.trans (absorb hh hτ hC _)))

theorem picard_bound (hh : h ∈ Ioc 0 1) (hτ : τ ∈ Icc 0 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : Gen a D h α A τ) (hx : Budget x D h α B)
    (l : ℕ) (ht : |t| ≤ 1) :
    Budget (stage (vectorField a) l t x) D h α (picard D A B l) := by
  induction l generalizing t with
  | zero => exact hx
  | succ l ih =>
    intro n r hn
    have hp := hh.1
    have hq := hτ.1
    rw [picard]
    refine increment hh hτ (cap_nonneg _ _) (hx n r hn) ?_
    simp only [stage,add_sub_cancel_left]
    have hnn := cap_nonneg D (fieldCost A (picard D A B l))
    refine short_integral ht (by positivity) ?_
    exact fun _ hs => uniform_field hp hq hA (picard_nonneg hB l) ha (ih hs) hn

def moveCost (D : ℕ) (A B : ℝ) :=
  cap D (fun n _ => cap D (fieldCost A (picard D A B n)))

theorem evolve_bound (hh : h ∈ Ioc 0 1) (hτ : τ ∈ Icc 0 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : Gen a D h α A τ) (hx : Budget x D h α B)
    (ht : |t| ≤ 1) (hn : n+r ≤ D) :
    ‖evolve order (vectorField a) t x (n,r) - x (n,r)‖ ≤
      moveCost D A B*h^(weight α n r+1/2)*τ := by
  have hp := hh.1
  have hq := hτ.1
  have hnn : 0 ≤ moveCost D A B := cap_nonneg _ _
  change ‖stage (vectorField a) (n+1) t x (n,r) - x (n,r)‖ ≤ _
  simp only [stage,add_sub_cancel_left]
  refine short_integral ht (by positivity) ?_
  intro s hs
  exact (uniform_field hp hq hA (picard_nonneg hB n) ha
    (picard_bound hh hτ hA hB ha hx n hs) hn).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_cap (by omega : n ≤ D) (by omega : r ≤ D)
        (fun n _ => cap D (fieldCost A (picard D A B n)))) (by positivity)) hq)

#print axioms picard_nonneg
#print axioms short_integral
#print axioms increment
#print axioms picard_bound
#print axioms evolve_bound
end Helmholtz.P1S5Flow
end
