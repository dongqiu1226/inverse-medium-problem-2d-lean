import Helmholtz.P1S6OperatorRate

/-! Lemma 6.3, lines 2513–2555. Class C. Pass from a bounded-symbol-sequence estimate to actual mixed b derivatives of the input symbols. The threshold is independent of N, including fixed N. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open P1Uniform Filter
open scoped Topology

abbrev Slice (E : Type) := E × E → ℝ

def LinearSequence (w : E × E → ℝ) (B : ℝ → Slice E → F) :=
  ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → Tendsto t atTop (𝓝 0) →
  ∀ a : ℕ → Slice E, SymbolSequence w a → ∃ C : ℝ, ∀ᶠ i in atTop,
    ‖B (t i) (a i)‖ ≤ C

def BilinearSequence (w v : E × E → ℝ) (r : ℕ) (B : ℝ → Slice E → Slice E → F) :=
  ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → Tendsto t atTop (𝓝 0) →
  ∀ a d : ℕ → Slice E, SymbolSequence w a → SymbolSequence v d →
  ∃ C : ℝ, ∀ᶠ i in atTop, ‖B (t i) (a i) (d i)‖ ≤ C*t i^r

def input (a : ℝ → Phase E → ℝ) (n : ℕ) (x : Regime) :=
  frozenJet a n x.N x.b

theorem pass_linear {w : E × E → ℝ} {a : ℝ → Phase E → ℝ}
    (ha : Weighted (fun y => w (project y)) a) (i : ℕ)
    {B : ℝ → Slice E → F} (hh : ∀ t a (c : ℝ), 0 < c → B t (c • a) = c • B t a)
    (h : LinearSequence w B) : Rate 0 (fun x => B x.h (input a i x)) := by
  apply Rate.iff_semi.mpr
  apply uniform_threshold Regime.hn Regime.hp 1
  intro x hx
  let c (k : ℕ) := ((x k).N^k)⁻¹
  have hc (k) : 0 < c k := inv_pos.mpr (pow_pos (zero_lt_one.trans_le (x k).hn) k)
  have hs := normalize_symbol ha i (fun k => (x k).hn) (fun k => (x k).hb)
  obtain ⟨C,hC⟩ := h _ (fun k => (x k).hp) hx (fun k => c k • input a i (x k)) hs
  refine ⟨C,hC.mono fun k hk => ?_⟩
  rw [hh _ _ _ (hc k),norm_smul,Real.norm_of_nonneg (hc k).le] at hk
  simpa only [pow_one,pow_zero,div_one] using hk

theorem pass_bilinear {w v : E × E → ℝ} {a d : ℝ → Phase E → ℝ}
    (ha : Weighted (fun y => w (project y)) a)
    (hd : Weighted (fun y => v (project y)) d) (i j : ℕ)
    {B : ℝ → Slice E → Slice E → F} {r : ℕ}
    (hh : ∀ t a d (c : ℝ), 0 < c → B t (c • a) (c • d) = (c^2) • B t a d)
    (h : BilinearSequence w v r B) :
    Rate r (fun x => B x.h (input a i x) (input d j x)) := by
  apply Rate.iff_semi.mpr
  apply uniform_threshold Regime.hn Regime.hp 2
  intro x hx
  let c (k : ℕ) := ((x k).N^k)⁻¹
  have hc (k) : 0 < c k := inv_pos.mpr (pow_pos (zero_lt_one.trans_le (x k).hn) k)
  have hs := normalize_symbol ha i (fun k => (x k).hn) (fun k => (x k).hb)
  have ht := normalize_symbol hd j (fun k => (x k).hn) (fun k => (x k).hb)
  obtain ⟨C,hC⟩ := h _ (fun k => (x k).hp) hx (fun k => c k • input a i (x k))
    (fun k => c k • input d j (x k)) hs ht
  refine ⟨C,hC.mono fun k hk => ?_⟩
  rw [hh _ _ _ _ (hc k),norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at hk
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (pow_pos (x k).hp _)).mpr hk

#print axioms LinearSequence
#print axioms BilinearSequence
#print axioms input
#print axioms pass_linear
#print axioms pass_bilinear
end Helmholtz.Instability.P1Flow

