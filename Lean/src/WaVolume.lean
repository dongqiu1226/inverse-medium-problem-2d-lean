import WaExchange
import CnDiskUnique

/-! Lemma 2.2, lines 445 and 482–484. Derive both volume equations by
applying uniqueness only to identical physical media with equal sources. -/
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

theorem same_solution (hd : DiskUnique) (hR : Canonical R n k S)
    (hu : OutgoingDisk n u F k S) {f : Ltwo}
    (hf : ∀ᵐ x : Node, F x = (ball S).indicator (fun y ↦ f y) x) :
    ∀ᵐ x : Node, R f x = (ball S).indicator u x := by
  obtain ⟨v,H,hv,he,ho⟩ := hR f
  have e := hd n k S v u H F hv hu (by
    filter_upwards [he,hf] with x hx hy using hx.trans hy.symm)
  rwa [e] at ho

theorem exchange_resolvent (hd : DiskUnique) (hR : Canonical R n k S)
    (hG : Canonical G m k S) (hA : Contrast n m A) {a : ℝ}
    (ha : 0 < a) (hm : Eligible a m) (f : Ltwo) :
    R f = G (f+strength k A (R f)) := by
  obtain ⟨u,F,h,hf,hu⟩ := hR f
  have he := shift_data hA k hu hf h.flat hm.2.2 h.radius
  have hv := shift_outgoing h ha hm he
  apply Lp.ext
  filter_upwards [hu,same_solution hd hG hv he] with x hx hy using hx.trans hy.symm

theorem unit_eligible : Eligible 1 1 :=
  ⟨contDiff_const,fun _ ↦ le_rfl,fun _ _ ↦ rfl⟩

theorem volume_left (hd : DiskUnique) (hR : Canonical R n k S)
    (hG : Canonical G 1 k S) (hA : Contrast n 1 A) :
    R = G + G * strength k A * R := by
  ext1 f
  change R f = G f + G (strength k A (R f))
  simpa only [map_add] using exchange_resolvent hd hR hG hA zero_lt_one unit_eligible f

theorem volume_right (hd : DiskUnique) (hR : Canonical R n k S)
    (hG : Canonical G 1 k S) (hA : Contrast n 1 A) {a : ℝ}
    (ha : 0 < a) (hn : Eligible a n) :
    R = G + R * strength k A * G := by
  ext1 f
  change R f = G f + R (strength k A (G f))
  have h := exchange_resolvent hd hG hR hA.flip ha hn f
  have e : strength k (-A) = -strength k A := by rw [strength,strength,smul_neg]
  rw [e,ContinuousLinearMap.neg_apply,map_add,map_neg] at h
  exact (sub_eq_iff_eq_add.mp (by simpa [sub_eq_add_neg] using h.symm))

#print axioms same_solution
#print axioms exchange_resolvent
#print axioms unit_eligible
#print axioms volume_left
#print axioms volume_right
end Helmholtz.WaveWindow.Control
end
