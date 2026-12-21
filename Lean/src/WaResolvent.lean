import WaKernel

/-! Paper Lemma 2.2, lines 429–490. Both assertions for canonical outgoing
cuts. The lower frequency is arbitrary and positive. The same V and R
are used for the jump and the smaller physical observation disks. -/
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
variable {n m : Coef} {u F : Field} {k S : ℝ} {R G A : Resolvent}
open Helmholtz.Radial (Profile Relations Nicholson)
open Helmholtz.Direct.Comparison (freeKernel freeField FreeGreen Herglotz)
open Helmholtz.Optimality.AngularParity.Disk (green bessel)
open Helmholtz.Optimality.AngularParity.Disk.Wide.Regional (local_jump)
open Helmholtz.Direct.Cut (Jump)
variable {H : Profile} {W : Synthesis}

theorem lemma_2_2 {A Z : Set Coef} {R : Coef → ℝ → Resolvent}
    {V : Coef → ℝ → Synthesis} {W : ℝ → Synthesis}
    {P : Coef → Resolvent} {G : ℝ → Resolvent} {S a k₀ : ℝ} {H : Profile}
    (hG : ClassicalGreen) (hd : HomogeneousUnique) (hp : Herglotz)
    (d : Relations H) (h : Nicholson H)
    (hr : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    (hf : FreeGreen H) (hg : FreeCut S G)
    (hw : ∀ k : ℝ, 0 < k → FreeSynthesis (W k) k S)
    (ha : 0 < a) (hk₀ : 0 < k₀) (hS : 3/2 < S) (hA : ∀ n ∈ A, Eligible a n)
    (hZ : ∀ m ∈ Z, Eligible a m ∧ LocalThree m) (hc : LimitCompact A Z)
    (hP : HasContrast (A ∪ Z) P) (hpoint : PointwiseSolvable S Z)
    (hR : ∀ n ∈ A, ∀ k : ℝ, k₀ ≤ k → Canonical (R n k) n k S)
    (hV : ∀ n ∈ A, ∀ k : ℝ, k₀ ≤ k → PhysicalTotal (V n k) n k S) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ResolventBound A R k₀ C ∧ SynthesisBound A V k₀ D ∧
      ∀ n ∈ A, ∀ k : ℝ, k₀ ≤ k →
        Jump (R n k) (V n k) ∧
        ∀ r L : ℝ, r < S → L < S → cutResolvent (R n k) n k r L := by
  exact direct_of_free_jump hG hd hp hg hw
    (fun k hk ↦ free_cut_jump d h hr (disk_unique hd) hf hk hS (hg k hk).1 (hw k hk))
    ha hk₀ hS hA hZ hc hP hpoint hR hV

theorem resolvent_for_tests {A Z : Set Coef} {R : Coef → ℝ → Resolvent}
    {P : Coef → Resolvent} {G : ℝ → Resolvent} {S a : ℝ}
    (hG : ClassicalGreen) (hd : HomogeneousUnique) (hg : FreeCut S G)
    (ha : 0 < a) (hS : 7 < S) (hA : ∀ n ∈ A, Eligible a n)
    (hZ : ∀ m ∈ Z, Eligible a m ∧ LocalThree m) (hc : LimitCompact A Z)
    (hP : HasContrast (A ∪ Z) P) (hpoint : PointwiseSolvable S Z)
    (hR : ∀ n ∈ A, ∀ k : ℝ, 0 < k → Canonical (R n k) n k S) :
    (∀ n ∈ A, ∀ k : ℝ, 0 < k → cutResolvent (R n k) n k 7 7) ∧
    ∀ k₀ : ℝ, 0 < k₀ → ∃ C : ℝ, 0 ≤ C ∧ ResolventBound A R k₀ C := by
  constructor
  · exact fun n hn k hk ↦ cut_from_canonical (disk_unique hd) (hR n hn k hk)
      ha (hA n hn) hk (by linarith) hS hS
  · intro k₀ hk₀
    exact uniform_resolvent hG (disk_unique hd) hg ha hk₀ hA hZ hc hP hpoint
      (fun n hn k hk ↦ hR n hn k (hk₀.trans_le hk))

#print axioms lemma_2_2
#print axioms resolvent_for_tests
end Helmholtz.WaveWindow.Control
end
