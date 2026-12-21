import FinishAGraphApply
import FinishAGarding

/-! Lemma 4.2 with pure spatial multipliers permitted independently
at either end. The family of scales is built from scalar data at one
scale by first fixing the desired regularity. At a given h the local
argument yields all orders separately, without intersecting a countable
collection of eventual assertions. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces Helmholtz.P1S4Profile
open Helmholtz.P1S4Resolvent Helmholtz.StaticConstruction
open Helmholtz.StaticConstruction.Standard.Fixed (eventually_range)
namespace Helmholtz.Main.Evaluation
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] probeGroup probeSpace
set_option maxHeartbeats 2000000

variable {m : ℝ → Plane → ℝ}

theorem uniform_size (hm : Smoothing m) (r : ℕ) :
    ∃ B > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, LocalSize (m h) h x r B := by
  induction r with
  | zero =>
    refine ⟨1,zero_lt_one,Eventually.of_forall ?_⟩
    intro h x i hi hi'
    omega
  | succ r ih =>
    obtain ⟨B,hB,h₁⟩ := ih
    obtain ⟨D,hD,h₂⟩ := hm.2.2 (r+1) (by omega)
    refine ⟨max B D,hB.trans_le (le_max_left _ _),?_⟩
    filter_upwards [eventually_range,h₁,h₂] with h hr hp hq x i hi hi' y hy
    rcases hi'.eq_or_lt with rfl|hi'
    · apply le_trans _ (le_max_right B D)
      have hh := hr.1
      refine (mul_le_mul_of_nonneg_left (hq y) (pow_nonneg hh.le _)).trans ?_
      rw [mul_left_comm,← Real.rpow_natCast,← Real.rpow_add hh]
      exact mul_le_of_le_one_right hD.le (Real.rpow_le_one hh.le hr.2
        (by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) r)]))
    exact (hp x i hi (Nat.le_of_lt_succ hi') y hy).trans (le_max_left _ _)

theorem fixed_powers (e : Interior) (hm : Smoothing m) : WFA0.FixedPowers m := by
  obtain ⟨c,C,hc,hC,h₁⟩ := hm.1
  filter_upwards [eventually_range,h₁] with h hr ha j
  obtain ⟨p,r,hb⟩ := e (j+1)
  obtain ⟨s⟩ := scalar_family (fun B hB => hb c C B hc hC hB)
    hc hC hr.1 hr.2 ha.1 ha.2
  exact ⟨p,row s,row_smooth s,reads s⟩

theorem power_rows (e : Interior) (hm : Smoothing m) : WFA0.PowerRows m := by
  intro j
  obtain ⟨c,C,hc,hC,h₁⟩ := hm.1
  obtain ⟨p,r,hb⟩ := e (j+1)
  obtain ⟨B,hB,h₂⟩ := uniform_size hm r
  obtain ⟨D,hD,he⟩ := hb c C B hc hC hB
  have ht := cost_pos hc hC hD p
  refine ⟨p,(1+‖recover State‖)*cost p c C D,by positivity,?_⟩
  filter_upwards [eventually_range,h₁,h₂] with h hr ha hg
  obtain ⟨s⟩ := scalar_family (fun B hB => hb c C B hc hC hB)
    hc hC hr.1 hr.2 ha.1 ha.2
  refine ⟨row s,row_smooth s,reads s,row_estimate s ht hr.1 ?_⟩
  intro i hi
  exact scalar_bounds he hc hC hr.1 hr.2 ha.1 ha.2 hg s i (by omega)

theorem lemma_4_2 (hc : StaticFacts) (e : Interior)
    (hs : Smoothing m) (hu : LimitUniqueness m) (Ψ : ℝ → ℝ → Pair → Pair)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    {b d : Kernel} {B D : ℝ → Op} (hb : Cutoff b B) (hd : Cutoff d D)
    {χ : ℝ → ℝ} (H : Profile χ) {S : Set Pair} (hS : IsCompact S)
    {T ε : ℝ} (hT : 0 < T) (he : 0 < ε) :
    ∃ U W, PropagationInput m Ψ (operator m χ) U W b d B D χ S T ε :=
  WFA0.propagation_of_powers hs hu Ψ hΨ hb hd H hS hT he
    (fixed_powers e hs) (power_rows e hs)
    (hc.reference.calculus m b d B D χ T ε hs hb hd H hT.le he)

#print axioms fixed_powers
#print axioms power_rows
#print axioms lemma_4_2
end Helmholtz.Main.Evaluation
end
