import P1S5Boundary
import P1S5AngleWeight
import P1S5Change
import Helmholtz.P1S5Semicircle

/-!
Class C. Lemma 5.9, source/main.tex 3131–3157, 3197–3206.
The original cone and finite decay assumptions imply the boundary
spectrum at every exterior point. No sign assumption is added.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.P1S5Slice Helmholtz.P1ChordArea
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real Set
set_option maxHeartbeats 1500000

variable {G : Plane → ℂ} {J D : ℕ} {h c κ m B C : ℝ} {z : Plane}
    {U V : ListField}

theorem forbidden_sign (hc : 0 < c) (he : c < |z 0|) {l : ℤ}
    (hl : l ∉ Set.range (mode (side z))) :
    ∃ s : ℝ, Exterior c s (z 0) ∧ -(l:ℝ) = s*l.natAbs := by
  rcases lt_or_gt_of_ne (show z 0 ≠ 0 from abs_pos.mp (hc.trans he)) with hn|hn
  · rw [abs_of_neg hn] at he
    rw [side,decide_eq_true hn,range_pos] at hl
    refine ⟨1,Or.inl ⟨rfl,by linarith⟩,?_⟩
    rw [one_mul,← Int.cast_natCast,← Int.cast_neg]
    exact_mod_cast (show -l=(l.natAbs:ℤ) by omega)
  rw [abs_of_pos hn] at he
  rw [side,decide_eq_false hn.not_gt,range_neg] at hl
  refine ⟨-1,Or.inr ⟨rfl,he⟩,?_⟩
  rw [neg_one_mul,neg_inj,← Int.cast_natCast]
  exact_mod_cast (show l=(l.natAbs:ℤ) by omega)

theorem cone_boundary (hg : ConeDecay G c D) (hc : 0 < c)
    (hd : 2*J+4 ≤ D) (κ m : ℝ) : Boundary G κ m c J := by
  intro h hh z hz he k hk l hl
  obtain ⟨s,hs,hsn⟩ := forbidden_sign hc he hl
  have hn : s = 1 ∨ s = -1 := hs.imp And.left And.left
  have hu : (fun t => datum G κ h m z t k 0) = atPoint (generator G κ h m) k z := by
    funext t
    simp only [datum,component,iteratedDeriv_zero]
  have ht := datum_cont hg (r:=J) (by omega) κ m hh (z:=z) (by linarith) k 0 (by omega)
  rw [hu] at ht
  refine coeff_zero ht ?_ hn hsn (k:=k) ?_ ?_
  · intro t
    simp only [← hu,datum_periodic G κ h m z t]
  · intro t
    simp only [← hu,turn_data,turn]
  intro hp
  rw [angular_formula hg.2.1 (by omega) hh.1,
    weighted_row hg hc hs (by omega) (by omega) hh.1 hp,mul_zero]

theorem cone_outside (hg : ConeDecay G c D) (hc : 0 < c)
    (hd : 2*(3*J)+J+4 ≤ D) (hu : Built G κ m B J left U)
    (hv : Built G κ m C J right V) : OutsideLaw G κ m c J U V :=
  boundary_law (cone_boundary hg hc (by omega : 2*J+4 ≤ D) κ m) hg hd hu hv

theorem cone_oblique (hg : ConeDecay G c D) (hc : 0 < c)
    (hd : 2*(3*J)+J+4 ≤ D) (hc' : c < 1/32) (hu : Built G κ m B J left U)
    (hv : Built G κ m C J right V) (hB : 0 ≤ B) (hC : 0 ≤ C) (E : Set Plane) :
    Oblique J E 1 (m-5/2) (phase U) (phase V) :=
  exterior_oblique (cone_boundary hg hc (by omega : 2*J+4 ≤ D) κ m) hg hd hc'
    hu hv hB hC E

#print axioms forbidden_sign
#print axioms cone_boundary
#print axioms cone_outside
#print axioms cone_oblique
end Helmholtz.P1S5Flow
end
