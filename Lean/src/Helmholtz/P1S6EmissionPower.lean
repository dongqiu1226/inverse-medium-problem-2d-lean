import Helmholtz.P1S6HankelAmplitude
import Helmholtz.P1S6EmissionReal

/-! Lemma 6.3, lines 2513–2555. Class C. Pass from the exact outgoing phase to polynomial losses for the complete incoming row, without any restriction of the form N tending to infinity as h tends to zero. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Emission Hankel MeasureTheory

variable [MeasurableSpace E] [BorelSpace E]

theorem packet_scale (ρ : E → ℝ) (h : ℝ) (a : Slice E) (g : E → ℂ)
    (x z : E) (c : ℝ) : packet ρ h (c • a) g x z = c • packet ρ h a g x z := by
  have he (ξ y : E) : Emission.amplitude ρ (c • a) g x z ξ y *
      osc h (phase x z ξ) y =
      c • (Emission.amplitude ρ a g x z ξ y * osc h (phase x z ξ) y) := by
    simp only [Emission.amplitude,Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
    ring
  simp only [packet,emitted,he,integral_smul]
  exact smul_comm _ _ _

variable (e : OrthonormalBasis (Fin 2) ℝ E)

omit [MeasurableSpace E] [BorelSpace E] in
theorem incoming_cont (r : ℕ) (x : Regime) (ht : x.h ≤ 1) :
    Continuous (M.incomingReal lee e r x) := by
  have h := ((M.incoming_normalized lee e r (fun _ => x) (fun _ => ht)).1 0).continuous
  simpa using h

theorem incoming_packets (bg : M.Background) {B : ℂ → ℂ} (hB : Outgoing B)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hn : Narrow ρ)
    (r d : ℕ) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∃ L : ℕ,
    ∀ x : Regime, A ≤ x.N → x.h ≤ 1 →
      Active (M.incomingReal lee e r x) ∧ ∀ y z : E, ‖z‖ ≤ 1 →
        ‖packet ρ x.h (M.incomingReal lee e r x) (factor B x.h) y z‖ ≤ C*x.h^d*x.N^L := by
  obtain ⟨A,hA,hadm⟩ := M.admissible bg
  have hs (x : Regime) (hx : A ≤ x.N) : Active (M.incomingReal lee e r x) := by
    have h := inv_pos.mpr (pow_pos (zero_lt_one.trans_le x.hn) 3)
    exact M.incoming_active lee e r x (hadm _ hx _ (by linarith [x.hb]))
  refine ⟨A,?_⟩
  by_contra! hbad
  have h (i : ℕ) : ∃ (x : Regime) (y z : E), A ≤ x.N ∧ x.h ≤ 1 ∧ ‖z‖ ≤ 1 ∧
      ((i:ℝ)+1)*x.h^d*x.N^i <
      ‖packet ρ x.h (M.incomingReal lee e r x) (factor B x.h) y z‖ := by
    obtain ⟨x,hx,ht,hx'⟩ := hbad ((i:ℝ)+1) hA (by positivity) i
    obtain ⟨y,z,hz,h'⟩ := hx' (hs x hx)
    exact ⟨x,y,z,hx,ht,hz,h'⟩
  choose x y z hx ht hz he using h
  have hs' (i : ℕ) : Active (((x i).N^i)⁻¹ • M.incomingReal lee e r (x i)) := by
    intro p hp
    exact hs _ (hx i) p (fun hh => hp (by simp [hh]))
  obtain ⟨D,_,hD⟩ := packet_uniform (M.incoming_normalized lee e r x ht) hs'
    (hB.uniform (fun i => (x i).hp) ht) hρ hc hn (fun i => (x i).hp) d
  obtain ⟨n,hn⟩ := exists_nat_gt D
  have hh := hD n (y n) (z n) (hz n)
  have hp := pow_pos (zero_lt_one.trans_le (x n).hn) n
  rw [packet_scale,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,
    mul_comm ((x n).N^n)] at hh
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show D ≤ (n:ℝ)+1 by linarith) (pow_pos (x n).hp d).le) hp.le
  exact (he n).not_ge (hh.trans hi)

#print axioms packet_scale
#print axioms incoming_cont
#print axioms incoming_packets
end Model
end Helmholtz.Instability.P1Flow

