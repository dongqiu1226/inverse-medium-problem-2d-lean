import P1S5Next

/-!
Class C. Lemma 5.9, source/main.tex 3050–3058, 3092–3104.
Finite induction constructs a whole list of pre-projection waves with
a common constant independent of h and θ. The bound remains uniform
for an arbitrary local gain 0 ≤ τ ≤ 1 on the generator data.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration.MetricPair Real Set Function
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000

variable {J n : ℕ} {h α A B C τ : ℝ} {U : Prefix} {F : Family}
    {a : ℝ → GeneratorData} {w : ℕ → Wave}

theorem lower_update (U : Prefix) (w : ℕ → Wave) {j n : ℕ} (hj : j ≤ n) (θ : ℝ) :
    lowerJet (update U n w) j θ = lowerJet U j θ := by
  funext i
  unfold lowerJet
  by_cases hi : i.1 < j
  · rw [update_of_ne (by omega : i.1 ≠ n)]
  simp [hi]

theorem Generates.extend (hu : Generates F a U J n)
    (hw : ∀ q ≤ retained J n+1, ∀ θ,
      asReal (w q) θ = diff F (a θ) (lowerJet U n θ) (n,q)) :
    Generates F a (update U n w) J (n+1) := by
  intro j hj q hq θ
  rw [lower_update U w (by omega : j ≤ n)]
  by_cases he : j = n
  · subst j
    rw [update_self]
    exact hw q hq θ
  rw [update_of_ne he]
  exact hu j (by omega) q hq θ

theorem Graded.extend (hu : Graded U J n h α B τ)
    (hh : 0 < h) (ht : 0 ≤ τ) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hw : Stack w (retained J n))
    (hs : Size w (retained J n+1) h (weight α n 0+1/2) (C*τ)) :
    Graded (update U n w) J (n+1) h α (B+C) τ := by
  intro j hj
  by_cases he : j = n
  · subst j
    rw [update_self]
    refine ⟨hw,?_⟩
    intro q hq
    exact (hs q hq).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ B+C) ht) (by positivity))
  rw [update_of_ne he]
  obtain ⟨hs',hb'⟩ := hu j (by omega)
  refine ⟨hs',?_⟩
  intro q hq
  exact (hb' q hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : B ≤ B+C) ht) (by positivity))

theorem construct (hf : Preserves F) (hr : Regular F)
    (hm : ∀ D, ∃ c, Moves D A F c) (hn : n ≤ J) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {h α τ : ℝ} {a : ℝ → GeneratorData},
      h ∈ Ioc 0 1 → τ ∈ Icc 0 1 → Input a (3*J) h α A τ →
      ∃ U : Prefix, Generates F a U J n ∧ Graded U J n h α B τ := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro h α τ a hh ht ha
    exact ⟨0,fun j hj => (Nat.not_lt_zero j hj).elim,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨B,hB,he⟩ := ih (by omega)
    obtain ⟨c,hc⟩ := hm (required J n)
    have hp := (hc (by positivity : 0 ≤ 2*B)).1
    refine ⟨B+c (2*B),add_nonneg hB hp,?_⟩
    intro h α τ a hh ht ha
    obtain ⟨U,hu,hb⟩ := he hh ht ha
    have ha' := ha.restrict (needed (by omega : n < J))
    obtain ⟨w,hw,hw'⟩ := make_stack hf hr (by omega : n < J) ha' hb
    have hd := make_bound hc (by omega : n < J) ha' hb hh ht hB hw'
    exact ⟨_,hu.extend hw',hb.extend hh.1 ht.1 hB hp hw hd⟩

#print axioms lower_update
#print axioms Generates.extend
#print axioms Graded.extend
#print axioms construct
end Helmholtz.P1S5Flow
end
