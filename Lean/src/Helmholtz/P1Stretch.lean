import Helmholtz.P1ChordArea
import Helmholtz.Data

/-!
Class C, Lemma 5.9, source/main.tex lines 3119–3129.
A single nonzero continuous profile supplies both lower bounds by testing
on a shrinking rectangle, directly in the paper's L² and L∞ spaces.
-/
noncomputable section
namespace Helmholtz.P1Stretch
open Helmholtz.Data Helmholtz.P1ChordArea MeasureTheory Set
open scoped ENNReal Topology

def stretch (h : ℝ) (z : Plane) : Plane := !₂[z 0,z 1 / h]

def box (a : Pair) (r h : ℝ) : Set Plane :=
  {z | z 0 ∈ Ioo (a.1-r) (a.1+r) ∧ z 1 ∈ Ioo (h*(a.2-r)) (h*(a.2+r))}

theorem box_measurable (a : Pair) (r h : ℝ) : MeasurableSet (box a r h) := by
  have hc (i : Fin 2) : Continuous (fun z : Plane => z i) := by fun_prop
  exact (measurableSet_Ioo.preimage (hc 0).measurable).inter
    (measurableSet_Ioo.preimage (hc 1).measurable)

theorem box_volume (a : Pair) {r h : ℝ} (hr : 0 < r) (_hh : 0 < h) :
    volume (box a r h) = ENNReal.ofReal ((2*r)^2*h) := by
  rw [← coordinate_measure _ (box_measurable a r h)]
  change volume ((Ioo (a.1-r) (a.1+r)) ×ˢ Ioo (h*(a.2-r)) (h*(a.2+r))) = _
  rw [Measure.volume_eq_prod,Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith), show (a.1+r-(a.1-r)) * (h*(a.2+r)-h*(a.2-r)) =
      (2*r)^2*h by ring]

theorem nonzero_rectangle {q : Plane → ℝ} (hq : Continuous q) (hne : q ≠ 0) :
    ∃ (a : Pair) (r b : ℝ), 0 < r ∧ 0 < b ∧
      ∀ h : ℝ, 0 < h → ∀ z ∈ box a r h, b ≤ |q (stretch h z)| := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  change q x ≠ 0 at hx
  let a : Pair := (x 0,x 1)
  have ha : coordinates a = x := by ext i; fin_cases i <;> rfl
  have hc : Continuous coordinates := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (f := fun z : Pair => ![z.1,z.2]) ?_
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  let b := |q x|/2
  have hb : 0 < b := half_pos (abs_pos.mpr hx)
  have ha' : b < |q (coordinates a)| := by rw [ha]; exact half_lt_self (abs_pos.mpr hx)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp
    ((hq.comp hc).abs.continuousAt.eventually (lt_mem_nhds ha'))
  refine ⟨a,r,b,hr,hb,?_⟩
  rintro h hh z ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  have hm : dist (z 0,z 1/h) a < r := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt]
    have l : a.2-r < z 1 / h := (lt_div_iff₀ hh).mpr (by linarith)
    have u : z 1 / h < a.2+r := (div_lt_iff₀ hh).mpr (by linarith)
    dsimp
    constructor <;> constructor <;> linarith
  exact (hball hm).le

theorem lower_on_box {a : Pair} {h r B : ℝ} (hr : 0 < r) (hh : 0 < h) (hB : 0 ≤ B)
    {u v : Medium} (hgap : ∀ z ∈ box a r h, B ≤ |u.n z - v.n z|) :
    B ≤ uniformError u v ∧ B * (((2*r)^2*h) ^ ((1:ℝ)/2)) ≤ energyError u v := by
  have hμ := box_volume a hr hh
  have hfin : volume (box a r h) ≠ ⊤ := by rw [hμ]; exact ENNReal.ofReal_ne_top
  have hpos : volume (box a r h) ≠ 0 := by rw [hμ]; positivity
  have hs := box_measurable a r h
  have hnorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp (α := Plane) ℝ p)
      (hf : ∀ᵐ z ∂(volume : Measure Plane), f z = u.n z - v.n z) :
      ‖indicatorConstLp p hs hfin B‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf, @indicatorConstLp_coeFn _ _ _ p _ _ _ hs hfin B] with z hz hi
    rw [hi,hz]
    by_cases hm : z ∈ box a r h
    · rw [indicator_of_mem hm,Real.norm_eq_abs,abs_of_nonneg hB,Real.norm_eq_abs]
      exact hgap z hm
    · simp [indicator_of_notMem hm]
  constructor
  · have h₁ := hnorm ∞ (u.linf-v.linf) (by
      filter_upwards [u.linf_ae,v.linf_ae,Lp.coeFn_sub u.linf v.linf] with z hu hv he
      rw [he,Pi.sub_apply,hu,hv]; ring)
    rw [norm_indicatorConstLp_top hpos,Real.norm_eq_abs,abs_of_nonneg hB] at h₁
    exact h₁
  · have h₂ := hnorm 2 (u.l2-v.l2) (by
      filter_upwards [u.l2_ae,v.l2_ae,Lp.coeFn_sub u.l2 v.l2] with z hu hv he
      rw [he,Pi.sub_apply,hu,hv]; ring)
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),Real.norm_eq_abs,abs_of_nonneg hB,
      measureReal_def,hμ,ENNReal.toReal_ofReal (by positivity)] at h₂
    simpa [energyError] using h₂

/-- The smallness constraint on h is uniform in the two media. The
leading profile is fixed before choosing h. Both estimates concern the
actual Data.Medium representatives, including the essential supremum. -/
theorem stretched_sizes {q : Plane → ℝ} (hq : Continuous q) (hne : q ≠ 0)
    {κ m C : ℝ} (hk : 0 < κ) (hm : 5 ≤ m) (hC : 0 ≤ C) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ u v : Medium,
      (∀ z : Plane, |u.n z - v.n z - 4*κ*h^m*q (stretch h z)| ≤ C*h^(2*m-4)) →
      c*h^m ≤ uniformError u v ∧ c*h^(m+1/2) ≤ energyError u v := by
  obtain ⟨a,r,b,hr,hb,hbox⟩ := nonzero_rectangle hq hne
  let A := 2*κ*b
  have hA : 0 < A := by unfold A; positivity
  refine ⟨min A (A*(2*r)),min 1 (A/(C+1)),by positivity,by positivity,?_⟩
  intro h hh hs u v he
  have h₁ := hs.le.trans (min_le_left _ _)
  have hsmall : C*h ≤ A := by
    have ht := (le_div_iff₀ (by positivity : 0 < C+1)).mp (hs.le.trans (min_le_right _ _))
    linarith
  have htail : C*h^(2*m-4) ≤ A*h^m := by
    have ht := Real.rpow_le_rpow_of_exponent_ge hh h₁ (show 1+m ≤ 2*m-4 by linarith)
    rw [Real.rpow_add hh, Real.rpow_one] at ht
    refine (mul_le_mul_of_nonneg_left ht hC).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (by positivity)
  have lower (z : Plane) (hz : z ∈ box a r h) : A*h^m ≤ |u.n z - v.n z| := by
    have hb' := mul_le_mul_of_nonneg_left (hbox h hh z hz)
      (show 0 ≤ 4*κ*h^m by positivity)
    rw [← abs_of_nonneg (show 0 ≤ 4*κ*h^m by positivity), ← abs_mul] at hb'
    have hgap := norm_sub_norm_le (4*κ*h^m*q (stretch h z)) (u.n z-v.n z)
    simp only [Real.norm_eq_abs] at hgap
    rw [abs_sub_comm (4*κ*h^m*q (stretch h z))] at hgap
    have hm' : 2*(A*h^m) = |4*κ*h^m| * b := by
      rw [abs_of_pos (by positivity)]; unfold A; ring
    linarith only [hgap,hb',hm',(he z).trans htail]
  obtain ⟨hz,hx⟩ := lower_on_box hr hh (by positivity : 0 ≤ A*h^m) lower
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hz, ?_⟩
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
  rw [Real.mul_rpow (sq_nonneg _) hh.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)] at hx
  rw [Real.rpow_add hh]
  exact le_trans (b := A*h^m * ((2*r)*h^((1:ℝ)/2))) (by exact le_of_eq (by ring)) hx

#print axioms stretched_sizes

#print axioms box_measurable
#print axioms box_volume
#print axioms nonzero_rectangle
#print axioms lower_on_box
end Helmholtz.P1Stretch
end
