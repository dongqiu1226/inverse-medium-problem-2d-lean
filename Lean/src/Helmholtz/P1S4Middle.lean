import Helmholtz.P1S4Bounded

/-! Lemma 4.7, C. The two momentum cutoffs on the middle
propagator act in different variables. Fubini gives both exact
Fourier representations from the same physical kernel. -/
noncomputable section
open Set MeasureTheory FourierTransform Helmholtz.Data Helmholtz.P1S4Mode
namespace Helmholtz.P1S4Mask

structure Raw (Ω : Set Plane) (U : ℝ) (H : Plane → Func) : Prop where
  measurable : Measurable (Function.uncurry H)
  support : ∀ u v, (u,v) ∉ Ω ×ˢ Ω → H u v = 0
  bound : ∀ u v, ‖H u v‖ ≤ U

def right (b : Func) (H : Plane → Func) (y u : Plane) := input b (H u) y
def left (a : Func) (H : Plane → Func) (z v : Plane) := output a (fun u => H u v) z
def middle (a b : Func) (H : Plane → Func) (z y : Plane) := output a (right b H y) z

variable {Ω : Set Plane} {U V : ℝ} {a b : Func} {H : Plane → Func}

theorem Raw.slice (h : Raw Ω V H) (u : Plane) : Data Ω V (H u) :=
  ⟨h.measurable.comp (measurable_const.prodMk measurable_id),
    fun v hv => h.support u v (fun h' => hv h'.2),h.bound u⟩

theorem Raw.col (h : Raw Ω V H) (v : Plane) : Data Ω V (fun u => H u v) :=
  ⟨h.measurable.comp (measurable_id.prodMk measurable_const),
    fun u hu => h.support u v (fun h' => hu h'.1),fun u => h.bound u v⟩

theorem Raw.right_measurable (h : Raw Ω V H) (hb : Filtered U b) :
    Measurable (fun p : Plane × Plane => right b H p.1 p.2) := by
  have hm : Measurable (fun p : (Plane × Plane) × Plane => row b p.2 p.1.1 * H p.1.2 p.2) :=
    (hb.continuous.measurable.comp (measurable_snd.prodMk measurable_fst.fst)).mul
      (h.measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem Raw.right_data (h : Raw Ω V H) (hk : IsCompact Ω) (hb : Filtered U b) (y : Plane) :
    Data Ω (volume.real Ω * (U*V)) (right b H y) := by
  have hh : Measurable (fun p : Plane => (y,p)) := measurable_const.prodMk measurable_id
  have he := (h.right_measurable hb).comp hh
  simp only [Function.comp_def] at he
  refine ⟨he,?_,
    fun u => hb.test (h.slice u) hk y⟩
  intro u hu
  simp only [right,input,fun v => h.support u v (fun hp => hu hp.1),mul_zero,integral_zero]

theorem Raw.left_data (h : Raw Ω V H) (hk : IsCompact Ω) (ha : Filtered U a) (z : Plane) :
    Data Ω (volume.real Ω * (U*V)) (left a H z) := by
  refine ⟨?_,?_,fun v => ha.send (h.col v) hk z⟩
  · have hm : Measurable (fun p : Plane × Plane => row a z p.2 * H p.2 p.1) :=
      (ha.continuous.measurable.comp (measurable_const.prodMk measurable_snd)).mul
        (h.measurable.comp measurable_swap)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  · intro v hv
    simp only [left,output,fun u => h.support u v (fun hp => hv hp.2),mul_zero,integral_zero]

theorem Raw.middle_measurable (h : Raw Ω V H) (ha : Filtered U a) (hb : Filtered U b) :
    Measurable (Function.uncurry (middle a b H)) := by
  have hh : Measurable (fun p : (Plane × Plane) × Plane => (p.1.2,p.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have he := (h.right_measurable hb).comp hh
  simp only [Function.comp_def] at he
  have hm : Measurable (fun p : (Plane × Plane) × Plane =>
      row a p.1.1 p.2 * right b H p.1.2 p.2) :=
    (ha.continuous.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul he
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem Raw.integrable (h : Raw Ω V H) (hk : IsCompact Ω) :
    Integrable (Function.uncurry H) ((volume : Measure Plane).prod volume) := by
  have hm : Integrable ((Ω ×ˢ Ω).indicator (fun _ => V)) ((volume : Measure Plane).prod volume) :=
    (integrable_indicator_iff (hk.prod hk).measurableSet).mpr
      (integrableOn_const (hk.prod hk).measure_lt_top.ne)
  refine hm.mono' h.measurable.aestronglyMeasurable ?_
  filter_upwards with p
  by_cases hp : p ∈ Ω ×ˢ Ω
  · rw [indicator_of_mem hp]
    exact h.bound _ _
  · simp [Function.uncurry,hp,h.support p.1 p.2 hp]

theorem Raw.swap (h : Raw Ω V H) (hk : IsCompact Ω) (ha : Filtered U a) (hb : Filtered U b)
    (z y : Plane) :
    middle a b H z y = input b (left a H z) y := by
  let F := fun u v => row a z u * (row b v y * H u v)
  have hi : Integrable (Function.uncurry F) ((volume : Measure Plane).prod volume) := by
    refine (((h.integrable hk).norm.const_mul U).const_mul U).mono' ?_ ?_
    · have hc : Measurable (Function.uncurry F) :=
        (ha.continuous.measurable.comp (measurable_const.prodMk measurable_fst)).mul
          ((hb.continuous.measurable.comp (measurable_snd.prodMk measurable_const)).mul h.measurable)
      exact hc.aestronglyMeasurable
    · filter_upwards with p
      have hu := (norm_nonneg _).trans (ha.bound 0)
      simp only [F,Function.uncurry,norm_mul]
      exact mul_le_mul (ha.kernel _ _)
        (mul_le_mul_of_nonneg_right (hb.kernel _ _) (norm_nonneg _)) (by positivity) hu
  unfold middle output right input left output
  simp_rw [← integral_const_mul]
  refine (integral_integral_swap hi).trans ?_
  apply integral_congr_ae
  filter_upwards with v
  apply integral_congr_ae
  filter_upwards with u
  unfold F
  ring

#print axioms Raw.slice
#print axioms Raw.col
#print axioms Raw.right_measurable
#print axioms Raw.right_data
#print axioms Raw.left_data
#print axioms Raw.middle_measurable
#print axioms Raw.integrable
#print axioms Raw.swap
end Helmholtz.P1S4Mask
end
