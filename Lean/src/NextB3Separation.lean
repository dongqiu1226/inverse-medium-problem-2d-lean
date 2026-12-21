import NextB3Compact

/-! Uniform separation also follows from the simple critical points
and a bound on the third derivative. Only inequivalence modulo one
period is needed; no uniform modulus is imposed on either endpoint. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1400000

variable {L x y H c r : ℝ} {f : ℝ → ℝ}

theorem consecutive (hf : Controlled 3 H f) (hc : ∀ t, c ≤ pairSize f t)
    (h : x < y) (hx : deriv f x = 0) (hy : deriv f y = 0) :
    c ≤ H*(y-x) := by
  have hv := ctrl_next hf
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (deriv f) h hv.cont.continuousOn
    (fun t _ => (ctrl_diff hv t).differentiableWithinAt)
  have hh : d2 f t = 0 := by simpa [slope_def_field,hx,hy,d2] using he
  have hu := hc x
  rw [pairSize,hx,abs_zero,zero_add] at hu
  have h' := hess_change hf x t
  rw [hh,sub_zero,abs_sub_comm,abs_of_pos (sub_pos.mpr ht.1)] at h'
  exact hu.trans (h'.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2])
    ((norm_nonneg _).trans (hf.value x))))

theorem chord_period (hL : 0 < L) (x : ℝ) : Function.Periodic (chord L x) L := by
  intro y
  have he : (y+L-x)*π/L=(y-x)*π/L+π := by field_simp <;> ring
  rw [chord,chord,he,Real.sin_add_pi,abs_neg]

theorem circular_gap (hL : 0 < L) (hH : 0 < H) (hc : 0 < c) :
    ∃ sep, 0 < sep ∧ ∀ (f : ℝ → ℝ), Controlled 3 H f →
      Function.Periodic f L → (∀ t, c ≤ pairSize f t) →
      ∀ x y, deriv f x = 0 → deriv f y = 0 → chord L x y ≠ 0 → sep ≤ chord L x y := by
  let r := min (L/2) (c/H)
  have hr : 0 < r := lt_min (half_pos hL) (div_pos hc hH)
  have hs : 2*r ≤ L := by linarith [show r ≤ L/2 from min_le_left _ _]
  obtain ⟨sep,hsep,hg⟩ := guard_exists hr hs
  refine ⟨sep,hsep,?_⟩
  intro f hf hp hm x y hx hy hn
  have hv := periodic_derivative (ctrl_diff hf) hp
  obtain ⟨u,hu,he⟩ := reduce_period hL (y-x)
  have h₁ : deriv f (u+x) = 0 := by
    have hh : Function.Periodic (fun z => deriv f (z+x)) L :=
      fun z => by dsimp only; rw [add_right_comm,hv]
    simpa only [sub_add_cancel,hy] using he _ hh
  have h₂ : chord L x (u+x) = chord L x y := by
    have hh : Function.Periodic (fun z => chord L x (z+x)) L :=
      fun z => by dsimp only; rw [add_right_comm,chord_period hL x]
    simpa only [sub_add_cancel] using he _ hh
  have h₃ : deriv f (L+x) = 0 := by rw [add_comm,hv,hx]
  have h₄ : 0 < u := hu.1.lt_of_ne (by
    intro h
    apply hn
    rw [← h₂,← h]
    simp [chord])
  have h₅ : u < L := hu.2.lt_of_ne (by
    intro h
    apply hn
    rw [← h₂,h,add_comm,chord_period hL x]
    simp [chord])
  have hl := consecutive hf hm (show x < u+x by linarith) hx h₁
  have hh := consecutive hf hm (show u+x < L+x by linarith) h₁ h₃
  have hl' : c/H ≤ u := (div_le_iff₀ hH).mpr (by linarith)
  have hh' : c/H ≤ L-u := (div_le_iff₀ hH).mpr (by linarith)
  have h' : r ≤ c/H := min_le_right _ _
  rw [← h₂]
  exact (hg u ⟨h'.trans hl',by linarith⟩ x).le

#print axioms circular_gap
end Helmholtz.Simple.Upper.Adaptive
end
