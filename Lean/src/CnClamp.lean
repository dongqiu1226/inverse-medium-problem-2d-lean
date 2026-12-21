import CnMixed

/-!
Appendix A. The scalar maximum principle uses functions on the line. Extend the time variable on a closed subslab by its endpoint jets. No classical flow beyond its terminal time is needed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

def pin (b t : ℝ) := max 0 (min b t)
def pullTime (b : ℝ) (f : Scalar) : Scalar := fun t u => f (pin b t) u
def prolong (b : ℝ) (f : Scalar) : Scalar :=
  fun t u => f 0 u + ∫ s in (0:ℝ)..t, pullTime b (T f) s u

variable {b t u : ℝ} {f : Scalar}

theorem pin_mem (hb : 0 ≤ b) (s : ℝ) : pin b s ∈ Icc 0 b :=
  ⟨le_max_left _ _,max_le hb (min_le_left _ _)⟩

theorem pin_identity (ht : t ∈ Icc 0 b) : pin b t = t := by
  rw [pin,min_eq_right ht.2,max_eq_right ht.1]

theorem pin_cont (b : ℝ) : Continuous (pin b) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem pull_cont (hb : 0 ≤ b)
    (hf : ∀ s ∈ Icc 0 b, ∀ v, ContinuousAt (unpair f) (s,v)) :
    Continuous (unpair (pullTime b f)) := by
  have he : Continuous (fun z : Axes => (pin b z.1,z.2)) :=
    ((pin_cont _).comp continuous_fst).prodMk continuous_snd
  exact continuous_iff_continuousAt.mpr
    (fun z => (hf _ (pin_mem hb z.1) z.2).comp (f := fun w : Axes => (pin b w.1,w.2)) (x := z) he.continuousAt)

def SliceSmooth (b : ℝ) (f : Scalar) :=
  ∀ s ∈ Icc 0 b, ∀ v, ContDiffAt ℝ ∞ (unpair f) (s,v)

theorem SliceSmooth.time (h : SliceSmooth b f) (hb : 0 ≤ b) :
    Continuous (unpair (pullTime b (T f))) := by
  let j : Axes → Axes := fun z => (pin b z.1,z.2)
  have hj : Continuous j := ((pin_cont _).comp continuous_fst).prodMk continuous_snd
  have he : unpair (pullTime b (T f)) =
      fun z => fderiv ℝ (unpair f) (j z) (1,0) :=
    funext fun z => coordinate_T (f := f) (t := (j z).1) (u := z.2)
      ((h _ (pin_mem hb _) _).differentiableAt (by norm_num))
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro z
  have hg : ContDiffAt ℝ 0 (fderiv ℝ (unpair f)) (j z) :=
    (h _ (pin_mem hb z.1) z.2).fderiv_right (by norm_num)
  exact (hg.continuousAt.comp hj.continuousAt).clm_apply continuousAt_const

theorem SliceSmooth.fixed (h : SliceSmooth b f) (hb : 0 ≤ b) (v : ℝ) :
    Continuous (fun s => pullTime b (T f) s v) :=
  (h.time hb).comp (continuous_id.prodMk continuous_const)

theorem SliceSmooth.derivative (h : SliceSmooth b f) (hb : 0 ≤ b) (v s : ℝ) :
    T (prolong b f) s v = pullTime b (T f) s v := by
  have hc := h.fixed hb v
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact (hd.const_add (f 0 v)).deriv

theorem SliceSmooth.value (h : SliceSmooth b f) (ht : t ∈ Icc 0 b) :
    prolong b f t = f t := by
  funext v
  unfold prolong
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun a => f a v) (pullTime b (T f) s v) s := by
    rw [uIcc_of_le ht.1] at hs
    have hs' : s ∈ Icc 0 b := ⟨hs.1,hs.2.trans ht.2⟩
    rw [pullTime,pin_identity hs']
    have hc : C1At f s v := (h s hs' v).differentiableAt (by norm_num)
    exact hc.first
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((h.fixed (ht.1.trans ht.2) v).intervalIntegrable _ _)]
  ring

theorem SliceSmooth.near (h : SliceSmooth b f) (ht : t ∈ Ioo 0 b) (v : ℝ) :
    unpair (prolong b f) =ᶠ[𝓝 (t,v)] unpair f := by
  have hm : Ioo 0 b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  filter_upwards [(continuous_fst.continuousAt (x := (t,v))).preimage_mem_nhds hm] with z hz
  exact congrFun (h.value (Ioo_subset_Icc_self hz)) z.2

theorem pin_constant (hb : 0 ≤ b) (s : ℝ) :
    ∀ z ∈ uIcc (pin b s) s, pin b z = pin b s := by
  rcases le_total s 0 with hs|hs
  · have he : pin b s = 0 := max_eq_left ((min_le_right _ _).trans hs)
    rw [he,uIcc_of_ge hs]
    intro z hz
    exact max_eq_left ((min_le_right _ _).trans hz.2)
  rcases le_total b s with hs'|hs'
  · have he : pin b s = b := by rw [pin,min_eq_left hs',max_eq_right hb]
    rw [he,uIcc_of_le hs']
    intro z hz
    rw [pin,min_eq_left hz.1,max_eq_right hb]
  rw [pin_identity (show s ∈ Icc 0 b from ⟨hs,hs'⟩),uIcc_self]
  rintro z rfl'
  exact (congrArg (pin b) (Set.mem_singleton_iff.mp rfl')).trans (pin_identity ⟨hs,hs'⟩)

theorem SliceSmooth.linear (h : SliceSmooth b f) (hb : 0 ≤ b) (s v : ℝ) :
    prolong b f s v = pullTime b f s v + (s-pin b s)*pullTime b (T f) s v := by
  have he : (∫ z in pin b s..s, pullTime b (T f) z v) =
      ∫ _z in pin b s..s, pullTime b (T f) s v := by
    apply intervalIntegral.integral_congr
    intro z hz
    simp only [pullTime,pin_constant hb s z hz]
  have hv : prolong b f (pin b s) v = pullTime b f s v :=
    congrFun (h.value (pin_mem hb s)) v
  rw [← hv]
  have hi := (h.fixed hb v).intervalIntegrable (μ := volume)
  unfold prolong
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (pin b s)) (hi (pin b s) s),
    he,intervalIntegral.integral_const,smul_eq_mul,add_assoc]

theorem SliceSmooth.cont (h : SliceSmooth b f) (hb : 0 ≤ b) :
    Continuous (unpair (prolong b f)) := by
  have he : unpair (prolong b f) = fun z : Axes => unpair (pullTime b f) z +
      (z.1 - pin b z.1)*unpair (pullTime b (T f)) z := funext fun z => h.linear hb z.1 z.2
  rw [he]
  exact (pull_cont hb (fun s hs v => (h s hs v).continuousAt)).add
    ((continuous_fst.sub ((pin_cont _).comp continuous_fst)).mul (h.time hb))

#print axioms pin_mem
#print axioms pin_identity
#print axioms pin_cont
#print axioms pull_cont
#print axioms SliceSmooth.time
#print axioms SliceSmooth.fixed
#print axioms SliceSmooth.derivative
#print axioms SliceSmooth.value
#print axioms SliceSmooth.near
#print axioms pin_constant
#print axioms SliceSmooth.linear
#print axioms SliceSmooth.cont

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
