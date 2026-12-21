import GeArcInverse

/-!
Lemma 5.6, lines 1785–1791 and 1842. Classification C.
The leading coefficient is determined by the absolute Hessian at the
critical point. It is independent of the positive local speed.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R α β b x : ℝ}

theorem Morse.jac_cont (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α) :
    ContinuousAt p.jac x := by
  have ht := (p.at_inv ha hx).1
  have hv := p.inv_cont ha hx
  have hm : ContinuousAt (mean p.h) (p.inv x) :=
    (avg_cont norm_linear.1 p.continuous).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hq : ContinuousAt (Q p.h) (p.inv x) :=
    (avg_cont norm_triangular.1 p.continuous).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hh := ha.trans_le (p.jac_factors ha hx).1
  exact (hq.comp hv).sqrt.div (hm.comp hv) hh.ne'

theorem Morse.inverse_first (p : Morse R α β) (ha : 0 < α) (hb : b < R*Real.sqrt α) :
    First p.inv p.jac (-b) b :=
  ⟨fun _ hx ↦ p.inv_diff ha (window_inside hb hx),
    fun _ hx ↦ (p.jac_cont ha (window_inside hb hx)).continuousWithinAt⟩

theorem Morse.jac_pos (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α) :
    0 < p.jac x := by
  have h := p.jac_factors ha hx
  exact div_pos (Real.sqrt_pos.mpr (ha.trans_le h.2.2.1)) (ha.trans_le h.1)

theorem Morse.jac_bound (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α) :
    p.jac x ≤ Real.sqrt β / α := by
  have h := p.jac_factors ha hx
  exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h.2.2.2)
    (ha.le.trans h.1)).trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) ha h.1)

theorem Morse.jac_center (p : Morse R α β) (hR : 0 < R) (ha : 0 < α) :
    p.jac 0 = 1 / Real.sqrt (p.h 0) := by
  have hh := ha.trans_le (p.pinched 0 ⟨neg_lt_zero.mpr hR,hR⟩).1
  rw [Morse.jac,p.origin hR ha,Q,mean,avg_zero norm_triangular,avg_zero norm_linear,
    div_eq_div_iff hh.ne' (Real.sqrt_pos.mpr hh).ne',one_mul,
    ← sq,Real.sq_sqrt hh.le]

theorem Morse.invariant (p : Morse R α β) (hR : 0 < R) (ha : 0 < α)
    {v H A : ℝ} (hv : 0 < v) (hh : 0 < H) (he : p.h 0 = v^2*H) :
    p.jac 0 * (A*v) = A/Real.sqrt H := by
  have hs := Real.sqrt_pos.mpr hh
  rw [p.jac_center hR ha,he,Real.sqrt_mul (sq_nonneg v),Real.sqrt_sq hv.le]
  field_simp

theorem Morse.invariant_sq (p : Morse R α β) (hR : 0 < R) (ha : 0 < α)
    {v H A : ℝ} (hv : 0 < v) (hh : 0 < H) (he : p.h 0 = v^2*H) :
    (p.jac 0 * (A*v))^2 = A^2/H := by
  rw [p.invariant hR ha hv hh he,div_pow,Real.sq_sqrt hh.le]

#print axioms Morse.jac_cont
#print axioms Morse.inverse_first
#print axioms Morse.jac_pos
#print axioms Morse.jac_bound
#print axioms Morse.jac_center
#print axioms Morse.invariant
#print axioms Morse.invariant_sq
end Helmholtz.Simple.FiniteMorse.RealArc
end
