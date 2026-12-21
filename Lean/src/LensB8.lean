import NativeHigh

/-! A compact symbol controls the weak graph at every 0 < h ≤ 1.
The product is taken on the whole plane before compression. Only the
existing order-zero and first composition bounds are used. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff SchwartzMap
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Model TestSpace
open SchwartzDisk
set_option maxHeartbeats 3200000

variable {A : Op ℂ LocalOp} {P D : CompOp ℂ LocalOp}
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {a : Slice ℂ} {s : ℝ}

theorem compact_minus_two_b8 (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    SchwartzDisk.Class orderMinusTwo a := by
  refine ⟨fun _ => ha,?_⟩
  intro j
  let g := iteratedFDeriv ℝ j a
  have hs : HasCompactSupport g := hc.iteratedFDeriv j
  have hg : Continuous g := (contDiff_infty.mp ha j).continuous_iteratedFDeriv le_rfl
  have hw : Continuous (fun x => ‖g x‖ * orderTwo x) :=
    hg.norm.mul (by unfold orderTwo; fun_prop)
  obtain ⟨B,hB⟩ := hs.isCompact.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨max B 0,?_⟩
  intro i x
  have hp : 0 < orderTwo x := by unfold orderTwo; positivity
  change ‖g x‖ ≤ max B 0 * (orderTwo x)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ hp]
  by_cases hx : x ∈ tsupport g
  · have h := hB x hx
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  rw [image_eq_zero_of_notMem_tsupport hx,norm_zero,zero_mul]
  exact le_max_right _ _

theorem compact_op_bound_b8 (w : WeylBounds e A P D)
    (ha : SchwartzDisk.Class (fun _ => 1) a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ‖realOp A s a‖ ≤ C := by
  obtain ⟨d,h⟩ := w.zero
  obtain ⟨c,hc,hb⟩ := common_box (fun _ => zero_le_one) ha d
  obtain ⟨C,hC⟩ := h c hc
  exact ⟨|C|,abs_nonneg _,fun t ht hu => (hC t ht hu a (hb 0)).trans (le_abs_self _)⟩

theorem compact_kinetic_bound_b8 (w : WeylBounds e A P D)
    (ha : SchwartzDisk.Class orderMinusTwo a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ‖P s kineticSymbol a‖ ≤ C := by
  have hw (x : ℂ × ℂ) : 0 ≤ orderTwo x := by unfold orderTwo; positivity
  have hv (x : ℂ × ℂ) : 0 ≤ orderMinusTwo x := inv_nonneg.mpr (hw x)
  have hx (x : ℂ × ℂ) : orderTwo x * orderMinusTwo x = 1 :=
    mul_inv_cancel₀ (by unfold orderTwo; positivity)
  obtain ⟨d,h⟩ := w.left 1 one_pos
  obtain ⟨c,hc,hk⟩ := common_box hw kinetic_class d
  obtain ⟨b,hb,hf⟩ := common_box hv ha d
  obtain ⟨C,hC⟩ := h c b hc hb
  have he : SchwartzDisk.Class (fun _ => 1) (sliceWeyl e 0 kineticSymbol a) :=
    weyl_bounded e kinetic_class ha hw hv hx 0
  obtain ⟨B,hB,hz⟩ := compact_op_bound_b8 w he
  refine ⟨|C|+B,add_nonneg (abs_nonneg _) hB,?_⟩
  intro t ht hu
  have err := hC t ht hu kineticSymbol a (hk 0) (hf 0)
  simp only [P1Flow.Model.defect,expanded_op,Finset.sum_range_one,pow_zero,one_smul,pow_one] at err
  have hle : C*t ≤ |C| :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) ht.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) hu)
  exact (norm_le_norm_sub_add (P t kineticSymbol a) _).trans
    (add_le_add (err.trans hle) (hz t ht hu))

/-- The full-space kinetic action preserves the compact test class. -/
theorem right_kinetic_test_b8 (r : Realization A P D)
    (hs : 0 < s) (ha : SchwartzDisk.Class orderMinusTwo a) (f : CompactTest) :
    D s a kineticSymbol (insertTest f) = realOp A s a (freeDifferential s f) := by
  obtain ⟨R,c,cr⟩ := r
  let g := R s kineticSymbol (SchwartzDisk.asTest f)
  have he (z : ℂ) : g z = kinetic s f.val z := c.free s hs (SchwartzDisk.asTest f) z
  let k : CompactTest := ⟨⟨g,g.continuous⟩,g.smooth',fun z hz =>
    (he z).trans (kinetic_zero s f hz)⟩
  have htest : insertTest k = freeDifferential s f := by
    apply Lp.ext
    filter_upwards [embed_ae area (k.val.comp coordinates),embed_ae area (kineticDisk s f)]
      with x hx hy
    exact hx.trans ((he (coordinates x)).trans hy.symm)
  rw [← htest,(cr.double s hs a kineticSymbol ha kinetic_class f).2,
    cr.single s hs a (SchwartzDisk.order_zero ha) k]
  have hkg : SchwartzDisk.asTest k = g := by exact SchwartzMap.ext fun _ => rfl
  rw [hkg]

theorem graph_kinetic_b8 (r : Realization A P D) (M : Model ℂ)
    (hs : 0 < s) (ha : SchwartzDisk.Class orderMinusTwo a) (v : Waves area) :
    Graph M s (realOp A s a v)
      (P s kineticSymbol a v - baseOp area coordinates M (realOp A s a v)) := by
  intro f
  have h : inner ℂ (freeDifferential s f) (realOp A s a v) =
      inner ℂ (insertTest f) (P s kineticSymbol a v) := by
    rw [← adjoint_inner_left,wigner_symmetry r.uncut.decay hs ha,
      ← right_kinetic_test_b8 r hs ha,← adjoint_inner_right,
      r.products.dual s hs a kineticSymbol ha kinetic_class]
  rw [differential,inner_sub_left,inner_sub_right,h,← adjoint_inner_right (baseOp area coordinates M),self_base]

theorem cut_regular_b8 (w : WeylBounds e A P D) (r : Realization A P D) :
    CutRegular A := by
  intro M _ a hs hc
  have ha := compact_minus_two_b8 hs hc
  obtain ⟨C,hC,hp⟩ := compact_kinetic_bound_b8 w ha
  obtain ⟨B,hB,hz⟩ := compact_op_bound_b8 w (SchwartzDisk.order_zero ha)
  let V := baseOp area coordinates M
  refine ⟨C + ‖V‖*B,by positivity,?_⟩
  intro t ht hu v
  refine ⟨_,graph_kinetic_b8 r M ht ha v,?_⟩
  have hpv := (P t kineticSymbol a).le_opNorm v
  have hzv := (realOp A t a).le_opNorm v
  rw [add_mul,mul_assoc]
  exact (norm_sub_le _ _).trans (add_le_add
    (hpv.trans (mul_le_mul_of_nonneg_right (hp t ht hu) (norm_nonneg _)))
    ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hzv.trans (mul_le_mul_of_nonneg_right (hz t ht hu) (norm_nonneg _))) (norm_nonneg _))))

#print axioms right_kinetic_test_b8
#print axioms graph_kinetic_b8
#print axioms cut_regular_b8
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end

