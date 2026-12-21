import Helmholtz.P1S6EmissionAmplitude

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform bounds for the entire y and ξ integral. The extra four powers absorb the two-dimensional Weyl factor and the semiclassical free resolvent normalization. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Emission
open Model Filter
open scoped Topology

open MeasureTheory

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {a : ℕ → E × E → ℝ} {g : ℕ → E → ℂ} {ρ : E → ℝ} {t : ℕ → ℝ}

theorem emitted_zero {a : E × E → ℝ} {g : E → ℂ} {x z ξ : E} (hs : Active a)
    (hn : Narrow ρ) (hz : ‖z‖ ≤ 1) (h : 4 < ‖x‖ ∨ 2 < ‖ξ‖) (t : ℝ) :
    emitted ρ t a g x z ξ = 0 := by
  have he (y : E) : amplitude ρ a g x z ξ y = 0 := by
    by_contra hh
    obtain ⟨hm,hy⟩ := active_support hs hn hh
    exact h.elim (fun h => h.not_ge (separated hm hy hz).1) (fun h => h.not_ge hm.2.2.2)
  simp [emitted,he]

theorem emitted_uniform (ha : Uniform a) (hs : ∀ i, Active (a i))
    (hg : Uniform g) (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ)
    (hn : Narrow ρ) (ht : ∀ i, 0 < t i) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x z ξ, ‖z‖ ≤ 1 →
      ‖emitted ρ (t i) (a i) (g i) x z ξ‖ ≤ C*t i^r := by
  let Y := {p : ℕ × E × E × E // ‖p.2.1‖ ≤ 4 ∧ ‖p.2.2.1‖ ≤ 1}
  let f (p : Y) := ‖emitted ρ (t p.val.1) (a p.val.1) (g p.val.1)
    p.val.2.1 p.val.2.2.1 p.val.2.2.2‖ / t p.val.1^r
  have hh (p : ℕ → Y) : ∃ C : ℝ, ∀ i, f (p i) ≤ C := by
    let j (i : ℕ) := (p i).val.1
    have hu {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : ℕ → F → G}
        (h : Uniform u) : Uniform (fun i => u (j i)) := by
      refine ⟨fun _ => h.1 _,fun n => ?_⟩
      obtain ⟨C,hC⟩ := h.2 n
      exact ⟨C,fun i => hC (j i)⟩
    obtain ⟨C,_,hC⟩ := emitted_seq (hu ha) (fun i => hs (j i)) (hu hg) hρ hk hn
      (fun i => ht (j i)) (x:=fun i => (p i).val.2.1) (z:=fun i => (p i).val.2.2.1)
      (fun i => (p i).property.1) (fun i => (p i).property.2) (fun i => (p i).val.2.2.2) r
    exact ⟨C,fun i => (div_le_iff₀ (pow_pos (ht (j i)) r)).mpr (hC i)⟩
  obtain ⟨C,hC,h⟩ := diagonal_bound f hh
  refine ⟨C,hC,fun i x z ξ hz => ?_⟩
  rcases le_or_gt ‖x‖ 4 with hx|hx
  · exact (div_le_iff₀ (pow_pos (ht i) r)).mp (h ⟨(i,x,z,ξ),hx,hz⟩)
  rw [emitted_zero (hs i) hn hz (Or.inl hx),norm_zero]
  exact mul_nonneg hC (pow_pos (ht i) r).le

def packet (ρ : E → ℝ) (t : ℝ) (a : E × E → ℝ) (g : E → ℂ) (x z : E) :=
  (t^4:ℝ)⁻¹ • ∫ ξ, emitted ρ t a g x z ξ

theorem packet_uniform (ha : Uniform a) (hs : ∀ i, Active (a i))
    (hg : Uniform g) (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ)
    (hn : Narrow ρ) (ht : ∀ i, 0 < t i) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x z, ‖z‖ ≤ 1 →
      ‖packet ρ (t i) (a i) (g i) x z‖ ≤ C*t i^r := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨C,hC,h⟩ := emitted_uniform ha hs hg hρ hk hn ht (r+4)
  let s := Metric.closedBall (0:E) 2
  refine ⟨C * volume.real s,by positivity,fun i x z hz => ?_⟩
  rw [packet,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pow_pos (ht i) 4)).le,
    inv_mul_le_iff₀ (pow_pos (ht i) 4)]
  have hz' (ξ : E) (hξ : ξ ∉ s) : emitted ρ (t i) (a i) (g i) x z ξ = 0 :=
    emitted_zero (hs i) hn hz (Or.inr (by simpa [s,Metric.mem_closedBall] using hξ)) _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz']
  refine (norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall (0:E) 2).measure_lt_top (fun ξ _ => h i x z ξ hz)).trans_eq ?_
  unfold s
  ring

#print axioms emitted_zero
#print axioms emitted_uniform
#print axioms packet_uniform
end Emission
end Helmholtz.Instability.P1Flow

