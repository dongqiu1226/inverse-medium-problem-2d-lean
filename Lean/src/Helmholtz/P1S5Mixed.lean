import Helmholtz.P1S5Pair
import Helmholtz.P1S5HOne

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
Transfer one derivative to either slot of an actual kernel by taking
coordinate differences. No boundary extension of the input is differentiated.
-/
noncomputable section
namespace Helmholtz.P1S5Kernel
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness MeasureTheory Filter
set_option maxHeartbeats 1200000

def diff (j : Fin 2) (t : ℝ) (A : Matrix) (x y : Plane) :=
  t⁻¹ * (A (x+t • direction j) y - A x y)

def First (D : Plane → ℝ) (A : Matrix) : Prop :=
  ∀ j : Fin 2, ∀ t : ℝ, 0 < t → t ≤ 1 → Bound D (diff j t A)

variable {D : Plane → ℝ} {A : Matrix}

theorem Bound.translation (ha : Bound D A) {j : Fin 2} {t : ℝ}
    (hd : Bound D (diff j t A)) (v : Contrast) :
    ∀ᵐ x ∂volume, hd.act v x = t⁻¹*(ha.act v (x+t • direction j)-ha.act v x) := by
  have hp := (measurePreserving_add_right (volume : Measure Plane)
    (t • direction j)).quasiMeasurePreserving
  filter_upwards [ha.ae v,hd.ae v,hp.ae (ha.ae v),ha.row v,hp.ae (ha.row v)] with x h₁ h₂ h₃ hi hj
  rw [h₂,h₁,h₃,raw,raw,raw,← integral_sub hj.1 hi.1,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [diff,mul_assoc,sub_mul]

theorem Bound.gradient (ha : Bound D A) (hx : First D A)
    {v : Contrast} (hv : Integrable (⇑v) volume) : Difference (ha.act v) (M D * ‖v‖) := by
  intro j t ht ht'
  have hd := hx j t ht ht'
  exact ⟨hd.act v,hd.l1 hv,hd.small v,ha.translation hd v⟩

theorem Bound.hminus (ha : Bound D A) (hy : First D (Function.swap A))
    {v : Contrast} (hv : Integrable (⇑v) volume) :
    ‖ha.act v‖ ≤ 2*M D * ‖down v‖ := by
  let u := ha.act v
  have hh := ha.l1 hv
  have hg := ha.adjoint.gradient hy hh
  have hb := dual (ha.adjoint.l1 hh) (ha.adjoint.small u) hg v
  rw [← ha.pair_swap,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at hb
  have hm := ha.mass
  rcases eq_or_lt_of_le (norm_nonneg u) with hz|hz
  · change ‖u‖ ≤ _
    rw [← hz]
    positivity
  apply le_of_mul_le_mul_right _ hz
  change ‖u‖ * ‖u‖ ≤ _
  rw [←sq]
  exact hb.trans_eq (by ring)

theorem Bound.regularize (ha : Bound D A) (hx : First D A)
    (hy : First D (Function.swap A))
    (hm : ∀ j t, 0 < t → t ≤ 1 → First D (Function.swap (diff j t A)))
    {v : Contrast} (hv : Integrable (⇑v) volume) :
    ∀ w : Contrast, |inner ℝ w (ha.act v)| ≤ 4*M D * ‖down w‖ * ‖down v‖ := by
  have hdiff : Difference (ha.act v) (2*M D * ‖down v‖) := by
    intro j t ht ht'
    have hd := hx j t ht ht'
    exact ⟨hd.act v,hd.l1 hv,hd.hminus (hm j t ht ht') hv,ha.translation hd v⟩
  intro w
  exact (dual (ha.l1 hv) (ha.hminus hy hv) hdiff w).trans_eq (by ring)

#print axioms Bound.translation
#print axioms Bound.gradient
#print axioms Bound.hminus
#print axioms Bound.regularize
end Helmholtz.P1S5Kernel
end
