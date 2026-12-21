import WaHermitian

/-! Lemma 2.2, lines 482–490. Factor the jump through the free one. The
circle measure is dθ, the synthesis integral contains 1/(2π), and the
resulting scalar identity is π‖V†w‖² = 2 Im ⟨w,Rw⟩. -/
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
open Helmholtz.Direct.Cut (Jump transfer)

def TotalCorrection (R B : Resolvent) (V W : Synthesis) :=
  ∀ g, V g = W g + R (B (W g))

theorem transfer_jump {B : Resolvent} {V W : Synthesis}
    (hb : Hermitian B) (hv : R = G+R*B*G)
    (hw : Jump G W) (hu : TotalCorrection R B V W) : Jump R V := by
  intro w
  obtain ⟨b,h₁,h₂⟩ := hw (testBack R B w)
  refine ⟨b,?_,?_⟩
  · intro g
    rw [hu,← transfer_pair hb]
    exact h₁ g
  · rw [jump_diagonal hb hv] at h₂
    exact h₂

theorem physical_jump {V W : Synthesis} {a : ℝ}
    (hd : DiskUnique) (hR : Canonical R n k S)
    (hG : Canonical G 1 k S) (hA : Contrast n 1 A)
    (ha : 0 < a) (hn : Eligible a n)
    (hw : Jump G W) (hu : TotalCorrection R (strength k A) V W) :
    Jump R V :=
  transfer_jump (strength_symmetric hA k) (volume_right hd hR hG hA ha hn) hw hu

#print axioms transfer_jump
#print axioms physical_jump
end Helmholtz.WaveWindow.Control
end
