import CnJet

/-!
Appendix A, lines 2680–2699 and Section 4. Unit-energy Hamilton equations are recorded in their integrated form on a closed interval. Interior derivatives are consequences of continuity. Endpoints do not require an extension of the trajectory.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

structure UnitArc (m : Fn) (T : ℝ) (X P : ℝ → Plane) : Prop where
  xcont : ContinuousOn X (Icc 0 T)
  pcont : ContinuousOn P (Icc 0 T)
  mass : ∀ t ∈ Icc 0 T, ‖P t‖^2 = m (X t)
  move : ∀ t ∈ Icc 0 T, X t = X 0 + ∫ s in (0:ℝ)..t, (2/m (X s)) • P s
  force_eq : ∀ t ∈ Icc 0 T, P t = P 0 + ∫ s in (0:ℝ)..t, force m (X s)

def UniqueArc (m : Fn) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ X P Y Q : ℝ → Plane,
    UnitArc m T X P → UnitArc m T Y Q → X 0 = Y 0 → P 0 = Q 0 →
      ∀ t ∈ Icc 0 T, X t = Y t ∧ P t = Q t

def UniqueFlow (m : Fn) : Prop :=
  ∀ X P Y Q : ℝ → Plane, solves m X P → solves m Y Q → energy m X P 0 = 1 →
    X 0 = Y 0 → P 0 = Q 0 → ∀ t, X t = Y t ∧ P t = Q t

variable {m : Fn} {C T L : ℝ} {X P : ℝ → Plane}

theorem UnitArc.restrict (h : UnitArc m T X P) (hl : L ≤ T) : UnitArc m L X P := by
  have hs : Icc (0:ℝ) L ⊆ Icc 0 T := Icc_subset_Icc le_rfl hl
  exact ⟨h.xcont.mono hs,h.pcont.mono hs,fun t ht => h.mass t (hs ht),
    fun t ht => h.move t (hs ht),fun t ht => h.force_eq t (hs ht)⟩

theorem UnitArc.pbound (h : UnitArc m T X P) (hm : Bounds m C)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖P t‖ ≤ C+1 := by
  have he := (h.mass t ht).trans_le (hm.upper _)
  nlinarith [hm.one,sq_nonneg (‖P t‖-1)]

theorem UnitArc.moving (h : UnitArc m T X P) (hm : Bounds m C)
    (hc : Continuous m) : ContinuousOn (fun s => (2/m (X s)) • P s) (Icc 0 T) :=
  (continuousOn_const.div (hc.comp_continuousOn h.xcont)
    (fun t _ => (hm.pos _).ne')).smul h.pcont

#print axioms UnitArc.restrict
#print axioms UnitArc.pbound
#print axioms UnitArc.moving

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
