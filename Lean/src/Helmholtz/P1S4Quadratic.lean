import Helmholtz.P1S4Acceleration

/-! Lemma 4.4, C. Taylor estimate on any signed time
interval, uniform over all trajectories with bounded initial momentum. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.P1S4Energy

variable {a : Plane → ℝ} {z : Pair} {u : ℝ → Pair} {c D E R : ℝ}

theorem quadratic (ha : Differentiable ℝ a) (hc : 0 < c)
    (hl : ∀ x, c ≤ a x) (hh : ∀ x, a x ≤ D)
    (hE : 0 < E) (hg : ∀ x, ‖fderiv ℝ a x‖ ≤ E)
    (hz : ‖z.2‖ ≤ R) (h : Trajectory a z u) (t : ℝ) :
    ‖z.1 - t • ((2/a z.1) • z.2) - (u (-t)).1‖ ≤ cost c D E R * |t|^2 := by
  let V := (2/a z.1) • z.2
  let f := fun s : ℝ => (u s).1 - s • V
  let g := fun s : ℝ => (2/a (u s).1) • (u s).2 - V
  have hR := (norm_nonneg _).trans hz
  have hD := (hc.trans_le (hl z.1)).trans_le (hh _)
  have hp : 0 ≤ cost c D E R := by unfold cost; positivity
  have hf (s : ℝ) : HasDerivAt f (g s) s := by
    simpa only [f,g,V,id_eq,one_smul] using! (components h s).1.sub
      ((hasDerivAt_id s).smul_const V)
  have hg' (s : ℝ) (hs : s ∈ closedBall (0:ℝ) |t|) : ‖g s‖ ≤ cost c D E R * |t| := by
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hs
    exact (velocity_change ha hc hl hh hE hg hz h s).trans (mul_le_mul_of_nonneg_left hs hp)
  have H := (convex_closedBall (0:ℝ) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hf s).hasDerivWithinAt) hg' (mem_closedBall_self (abs_nonneg _))
    (show -t ∈ closedBall (0:ℝ) |t| by simp [mem_closedBall])
  rw [← norm_neg,show -(z.1 - t • ((2/a z.1) • z.2) - (u (-t)).1) = f (-t) - f 0 by
      simp only [f,V,h.1,neg_smul,zero_smul]; abel,sq,← mul_assoc]
  simpa only [sub_zero,norm_neg,Real.norm_eq_abs] using H

def Controlled (m : Plane → ℝ) (R A : ℝ) :=
  ∀ z : Pair, ‖z.2‖ ≤ R → ∀ u, Trajectory m z u → ∀ t,
    ‖z.1 - t • ((2/m z.1) • z.2) - (u (-t)).1‖ ≤ A * |t|^2

theorem controlled {m : ℝ → Plane → ℝ} (hm : Smoothing m) (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), Controlled (m h) R A := by
  obtain ⟨c,D,hc,hD,h₁⟩ := hm.1
  obtain ⟨E,hE,h₂⟩ := hm.2.2 1 le_rfl
  refine ⟨cost c D E R+1,by unfold cost; positivity,?_⟩
  filter_upwards [h₁,h₂] with h hh hd z hz u hu t
  have hg (x) : ‖fderiv ℝ (m h) x‖ ≤ E := by
    simpa [norm_iteratedFDeriv_one] using hd x
  exact (quadratic (hh.1.differentiable (by simp)) hc (fun x => (hh.2 x).1)
    (fun x => (hh.2 x).2) hE hg hz hu t).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

#print axioms quadratic
#print axioms controlled
end Helmholtz.P1S4Energy
end
