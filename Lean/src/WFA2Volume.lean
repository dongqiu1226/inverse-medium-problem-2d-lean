import CnCut
import Mathlib.Analysis.Normed.Ring.Units

/-!
Positive-frequency continuity on the common complex L² space (Lemma 2.2,
lines 445 and 482–484). Both volume equations are essential. Only pointwise
solvability is used. No bound on a band or at the zero frequency is assumed.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Direct.Cut
namespace Helmholtz.WFA2

theorem volume_unit {R G B : Resolvent}
    (hl : R = G + G * B * R) (hr : R = G + R * B * G) :
    IsUnit (1 - G * B) := by
  refine isUnit_iff_exists.mpr ⟨1 + R * B, ?_, ?_⟩
  · calc
      _ = 1 + (R * B - (G + G * B * R) * B) := by noncomm_ring
      _ = 1 := by rw [← hl, sub_self, add_zero]
  · calc
      _ = 1 + (R * B - (G + R * B * G) * B) := by noncomm_ring
      _ = 1 := by rw [← hr, sub_self, add_zero]

theorem volume_formula {R G B : Resolvent}
    (hl : R = G + G * B * R) (hr : R = G + R * B * G) :
    R = Ring.inverse (1 - G * B) * G := by
  symm
  apply (Ring.inverse_mul_eq_iff_eq_mul _ _ _ (volume_unit hl hr)).mpr
  rw [sub_mul, one_mul]
  exact (sub_eq_of_eq_add hl).symm

theorem volume_continuous {R G B : ℝ → Resolvent} {k : ℝ} (hk : 0 < k)
    (hg : ContinuousAt G k) (hb : ContinuousAt B k)
    (hl : ∀ t : ℝ, 0 < t → R t = G t + G t * B t * R t)
    (hr : ∀ t : ℝ, 0 < t → R t = G t + R t * B t * G t) :
    ContinuousAt R k := by
  have hu := volume_unit (hl k hk) (hr k hk)
  have hc : ContinuousAt Ring.inverse (1 - G k * B k) :=
    NormedRing.inverse_continuousAt hu.unit
  have hsub : ContinuousAt (fun t ↦ (1 : Resolvent) - G t * B t) k :=
    continuousAt_const.sub (hg.mul hb)
  have h : ContinuousAt (fun t ↦ Ring.inverse (1 - G t * B t) * G t) k :=
    (hc.comp_of_eq hsub rfl).mul hg
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hk] with t ht
  exact volume_formula (hl t ht) (hr t ht)

#print axioms volume_unit
#print axioms volume_formula
#print axioms volume_continuous
end Helmholtz.WFA2
end
