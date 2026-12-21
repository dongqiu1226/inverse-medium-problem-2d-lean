import Helmholtz.P1S4FlatGain

/-! Lemma 4.2, C. The line flow solves the Hamiltonian system
for a constant coefficient, and every compact-open limit of
spatially constant media has the required uniqueness property. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.P1S4Actual

variable {m : ℝ → Plane → ℝ}

def straight (m : ℝ → Plane → ℝ) (h t : ℝ) (z : Pair) :=
  line (m h 0) z.1 z.2 t

theorem Flat.straight (hf : Flat m) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => P1S4Actual.straight m h t z) := by
  filter_upwards [hf] with h hh z
  obtain ⟨a,ha⟩ := hh
  unfold P1S4Actual.straight
  rw [ha]
  exact line_trajectory a _ _

theorem line_unique (a : ℝ) (z : Pair) :
    ∃! u : ℝ → Pair, Trajectory (fun _ => a) z u := by
  refine ⟨line a z.1 z.2,line_trajectory a _ _,?_⟩
  intro u hu
  have hξ (t : ℝ) : HasDerivAt (fun s => (u s).2) 0 t := by
    simpa [gradient] using (P1S4Energy.components hu t).2
  have hv (t : ℝ) : (u t).2 = z.2 := by
    simpa only [hu.1] using is_const_of_deriv_eq_zero
      (fun s => (hξ s).differentiableAt) (fun s => (hξ s).deriv) t 0
  let f := fun t => (u t).1 - t • ((2/a) • z.2)
  have hx (t : ℝ) : HasDerivAt f 0 t := by
    simpa [f,hv] using! (P1S4Energy.components hu t).1.sub
      ((hasDerivAt_id' t).smul_const ((2/a) • z.2))
  funext t
  apply Prod.ext
  · have he := is_const_of_deriv_eq_zero (fun s => (hx s).differentiableAt)
      (fun s => (hx s).deriv) t 0
    simp only [f,hu.1,zero_smul,sub_zero] at he
    exact sub_eq_iff_eq_add.mp he
  exact hv t

theorem Flat.unique (hf : Flat m) : LimitUniqueness m := by
  intro r a hr ha hp hc z hz
  have he : a = fun _ => a 0 := by
    funext x
    by_contra h
    let ε := |a x - a 0| / 3
    have he : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
    obtain ⟨j,h₁,h₂,h₃⟩ := ((hr.eventually hf).and
      ((hc {x} isCompact_singleton ε he).and (hc {0} isCompact_singleton ε he))).exists
    obtain ⟨b,hb⟩ := h₁
    have hm := h₂ x (mem_singleton _)
    have hn := h₃ 0 (mem_singleton _)
    rw [hb] at hm hn
    have h₄ := abs_sub_le (a x) b (a 0)
    rw [abs_sub_comm (a x) b] at h₄
    unfold ε at *
    linarith [norm_nonneg (fderiv ℝ (fun _ : Plane => b) x-fderiv ℝ a x),
      norm_nonneg (fderiv ℝ (fun _ : Plane => b) 0-fderiv ℝ a 0)]
  rw [he]
  exact line_unique _ _

#print axioms Flat.straight
#print axioms line_unique
#print axioms Flat.unique
end Helmholtz.P1S4Actual
end
