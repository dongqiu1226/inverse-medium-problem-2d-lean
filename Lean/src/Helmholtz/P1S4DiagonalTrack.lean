import Helmholtz.P1S4Tracking

/-! Lemma 4.4, C. A choice of failing sites over all scales
upgrades eventual bounds to simultaneous bounds for every site.
One extra decay order absorbs each track-dependent constant. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual
open scoped Real
namespace Helmholtz.P1S4Local

variable {R D : ℝ} {m : ℝ → Plane → ℝ} {b : Symbol} {χ : ℝ → ℝ}

theorem uniform_choice {X : Type} [Nonempty X] {P : ℝ → X → Prop}
    (hp : ∀ f : ℝ → X, ∀ᶠ e in 𝓝[>] (0:ℝ), P e (f e)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x, P e x := by
  classical
  let f := fun e => if h : ∃ x, ¬P e x then h.choose else Classical.arbitrary X
  filter_upwards [hp f] with e he x
  by_contra hn
  have hh : ∃ x, ¬P e x := ⟨x,hn⟩
  rw [show f e = hh.choose by unfold f; rw [dif_pos hh]] at he
  exact hh.choose_spec he

def missed (m : ℝ → Plane → ℝ) (b : Symbol) (ε e : ℝ) (p : Site R D) :=
  Miss (m (p.h e)) b ε p.x p.y p.s

def measured (m : ℝ → Plane → ℝ) (b : Symbol) (χ : ℝ → ℝ) (e : ℝ) (p : Site R D) :=
  ‖core m b χ (p.h e) p.x p.y (p.time e)‖

def decays (m : ℝ → Plane → ℝ) (b : Symbol) (χ : ℝ → ℝ) (ε : ℝ) (p : Track R D) :=
  ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), missed m b ε e (p e) →
    measured m b χ e (p e) ≤ C*e^N

variable {ε : ℝ}

theorem simultaneous (hR : 0 < R) (hD : 0 ≤ D)
    (hp : ∀ p : Track R D, decays m b χ ε p) (N : ℕ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ p : Site R D, missed m b ε e p → measured m b χ e p ≤ e^N := by
  let : Nonempty (Site R D) := ⟨⟨0,0,R,by simpa using hD,
    by simp [distance,abs_of_pos hR,hR],by simp [distance,abs_of_pos hR]⟩⟩
  apply uniform_choice
  intro p
  obtain ⟨C,hC,h₁⟩ := hp p (N+1)
  filter_upwards [self_mem_nhdsWithin,h₁,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (inv_pos.mpr hC))] with e he hb he' hmiss
  have hh : 0 < e := he
  have h₂ : C*e ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hC,one_div]
    exact (show e < C⁻¹ from he').le
  refine (hb hmiss).trans ?_
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h₂

#print axioms uniform_choice
#print axioms simultaneous
end Helmholtz.P1S4Local
end
