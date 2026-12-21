import Helmholtz.P1S6HankelCauchy
import Helmholtz.P1S6HankelRadius

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform spatial symbol estimates for the outgoing Hankel amplitude from the undifferentiated scalar large-argument expansion. The separated values are exact for every positive h. -/
noncomputable section
open scoped ContDiff Topology
open Set Filter Complex Metric
namespace Helmholtz.Instability.P1Flow.Hankel

open Emission

variable {B : ℂ → ℂ} {t : ℕ → ℝ}

theorem Outgoing.upto (h : Outgoing B) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t s : ℝ), 0 < t → t ≤ 1 → 1/32 < s → ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun r : ℝ => scaled B t r) s‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C,hC,hb⟩ := h.cauchy 0
    refine ⟨C,hC,fun t s ht hu hs j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact hb _ _ ht hu hs
  | succ n ih =>
    obtain ⟨C,hC,hb⟩ := h.cauchy (n+1)
    obtain ⟨D,_,hd⟩ := ih
    refine ⟨max C D,hC.trans_le (le_max_left _ _),fun t s ht hu hs j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hj'
    · exact (hb _ _ ht hu hs).trans (le_max_left _ _)
    exact (hd _ _ ht hu hs j (by omega)).trans (le_max_right _ _)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def free (B : ℂ → ℂ) (h : ℝ) (v : E) := B ((‖v‖:ℂ)/(h:ℂ))
def factor (B : ℂ → ℂ) (h : ℝ) (v : E) := scaled B h (radius v)

theorem exact_away (B : ℂ → ℂ) (h : ℝ) :
    Away h (free B h : E → ℂ) (factor B h) := by
  intro v hv hv'
  have he := (travel_far (by linarith : 1/8 < ‖v‖)).eq_of_nhds
  change free B h v = factor B h v * osc h travel v
  rw [osc,he,factor,radius_far hv hv',scaled,reduced,free,mul_assoc,← Complex.exp_add]
  have hh (a b : ℂ) : -(a / b * I) + a * (I / b) = 0 := by ring
  rw [hh,Complex.exp_zero,mul_one]

variable [FiniteDimensional ℝ E]

theorem Outgoing.uniform (h : Outgoing B) (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) :
    Uniform (fun i => (factor B (t i) : E → ℂ)) := by
  have hp : Set.range (radius (E:=E)) ⊆ Ioi (1/32:ℝ) := by
    rintro _ ⟨v,rfl⟩
    exact radius_positive v
  have hs := (radius_uniform (E:=E)).1 0
  refine ⟨fun i => ?_,fun n => ?_⟩
  · exact (h.smooth (ht i)).comp_contDiff hs (fun x => hp ⟨x,rfl⟩)
  obtain ⟨C,hC,hb⟩ := h.upto n
  obtain ⟨D,hD,hd⟩ := BoundedJets.upto (radius_uniform (E:=E)) (fun _ => zero_le_one) n
  refine ⟨n.factorial*C*(max 1 D)^n,fun i x => ?_⟩
  rw [mul_one]
  refine norm_iteratedFDeriv_comp_le' (n:=n) (C:=C) (D:=max 1 D) hp isOpen_Ioi.uniqueDiffOn (h.smooth (ht i)) hs (mod_cast le_top) x ?_ ?_
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen j isOpen_Ioi (radius_positive x)]
    exact hb _ _ (ht i) (ht' i) (radius_positive x) j hj
  intro j hj hj'
  have h' := hd 0 x j hj'
  rw [mul_one] at h'
  exact h'.trans ((le_max_right _ _).trans
    (le_self_pow₀ (le_max_left _ _) (by omega : j ≠ 0)))

#print axioms Outgoing.upto
#print axioms exact_away
#print axioms Outgoing.uniform
end Helmholtz.Instability.P1Flow.Hankel

