import WaPerturb

/-! Lemma 2.2, line 445. The local low-frequency argument applies to limits
outside the initial family. The free cut is continuous only at positive
frequencies, and the physical cut at a limit is used at a single k. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)

def FreeCut (S : ℝ) (G : ℝ → Resolvent) :=
  ∀ k : ℝ, 0 < k → Canonical (G k) 1 k S ∧ ContinuousAt G k

def PointwiseSolvable (S : ℝ) (Z : Set Coef) :=
  ∀ m ∈ Z, ∀ k : ℝ, 0 < k → ∃ R : Resolvent, Canonical R m k S

def HasContrast (A : Set Coef) (P : Coef → Resolvent) :=
  ∀ m ∈ A, Contrast m 1 (P m)

theorem low_along (hd : DiskUnique) {S a k₀ : ℝ} {G : ℝ → Resolvent}
    {m : Coef} {P₀ R₀ : Resolvent} {n : ℕ → Coef} {k : ℕ → ℝ}
    {P R : ℕ → Resolvent} (hg : FreeCut S G) (ha : 0 < a)
    (hm : Eligible a m) (hP₀ : Contrast m 1 P₀) (hk₀ : 0 < k₀)
    (hR₀ : Canonical R₀ m k₀ S)
    (hn : ∀ i, Eligible a (n i)) (hP : ∀ i, Contrast (n i) 1 (P i))
    (hk : ∀ i, 0 < k i) (hR : ∀ i, Canonical (R i) (n i) (k i) S)
    (ht : TendsOnThree n m) (hl : Tendsto k atTop (𝓝 k₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ‖R i‖ ≤ C := by
  have hB := contrast_tendsto ht hm.2.2 (fun i ↦ (hn i).2.2) hP₀ hP
  have hG : Tendsto (fun i ↦ G (k i)) atTop (𝓝 (G k₀)) :=
    (hg k₀ hk₀).2.tendsto.comp hl
  have hi := left_inverse (volume_right hd hR₀ (hg k₀ hk₀).1 hP₀ ha hm)
  have he := fun i ↦ volume_left hd (hR i) (hg _ (hk i)).1 (hP i)
  exact perturb_limit hi he (hG.mul (strength_limit hB hl)) hG

theorem TendsOnThree.subseq {n : ℕ → Coef} {m : Coef} (h : TendsOnThree n m)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : TendsOnThree (n ∘ φ) m :=
  fun ε hε ↦ hφ.tendsto_atTop.eventually (h ε hε)

#print axioms low_along
#print axioms TendsOnThree.subseq
end Helmholtz.WaveWindow.Control
end
