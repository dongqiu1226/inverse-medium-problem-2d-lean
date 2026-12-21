import CnDyadicGrowth

/-!
Appendix A. A strict inequality at any point of the closed spacetime rectangle persists on a positive-area subrectangle, including the initial and final time faces.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

def box (T : ℝ) := Icc (0:ℝ) T ×ˢ Icc (0:ℝ) 1
def panel (w : ℝ → ℝ) (v : Scalar) (n : ℕ) (t u : ℝ) := w t*(v t u^n)^2
def sample (w : ℝ → ℝ) (v : Scalar) (n : ℕ) (t : ℝ) :=
  ∫ u in (0:ℝ)..1, panel w v n t u

variable {A T t u Q : ℝ} {w : ℝ → ℝ} {v : Scalar}

theorem inside_interval (hT : 0 < T) (ht : t ∈ Icc 0 T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧ ∀ s ∈ Icc a b, dist s t < δ := by
  refine ⟨max 0 (t-δ/2),min T (t+δ/2),le_max_left _ _,?_,min_le_left _ _,?_⟩
  · exact max_lt (lt_min hT (by linarith [ht.1]))
      (lt_min (by linarith [ht.2]) (by linarith))
  intro s hs
  have ha := (max_le_iff.mp hs.1).2
  have hb := (le_min_iff.mp hs.2).2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem rectangle (hT : 0 < T) (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 1)
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝[box T] (t,u)) :
    ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧ 0 ≤ c ∧ c < d ∧ d ≤ 1 ∧
      ∀ s ∈ Icc a b, ∀ y ∈ Icc c d, (s,y) ∈ U := by
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhdsWithin_iff.mp hU
  obtain ⟨a,b,ha,hab,hb,hh⟩ := inside_interval hT ht hδ
  obtain ⟨c,d,hc,hcd,hd,hi⟩ := inside_interval zero_lt_one hu hδ
  refine ⟨a,b,c,d,ha,hab,hb,hc,hcd,hd,?_⟩
  intro s hs y hy
  refine he ⟨?_,⟨⟨ha.trans hs.1,hs.2.trans hb⟩,⟨hc.trans hy.1,hy.2.trans hd⟩⟩⟩
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt (hh s hs) (hi y hy)

theorem strip_lower {f : ℝ → ℝ} {a b B : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (hn : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (hl : ∀ s ∈ Icc a b, B ≤ f s) :
    (b-a)*B ≤ ∫ s in (0:ℝ)..T, f s := by
  have hi {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ T) (hxy : x ≤ y) :
      IntervalIntegrable f volume x y := by
    have hh : ContinuousOn f (uIcc x y) := by
      rw [uIcc_of_le hxy]
      exact hc.mono (Icc_subset_Icc hx hy)
    exact hh.intervalIntegrable
  have h₁ := hi le_rfl (hab.trans hb) ha
  have h₂ := hi ha hb hab
  have h₃ := hi (ha.trans hab) le_rfl hb
  have he := intervalIntegral.integral_mono_on hab intervalIntegrable_const h₂ hl
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂) h₃,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have hleft := intervalIntegral.integral_nonneg (μ := volume) ha
    (fun s hs ↦ hn s ⟨hs.1,hs.2.trans (hab.trans hb)⟩)
  have hright := intervalIntegral.integral_nonneg (μ := volume) hb
    (fun s hs ↦ hn s ⟨(ha.trans hab).trans hs.1,hs.2⟩)
  linarith

theorem panel_slice (h : ContinuousOn (unpair v) (box T)) (ht : t ∈ Icc 0 T)
    (w : ℝ → ℝ) (n : ℕ) : ContinuousOn (panel w v n t) (Icc 0 1) := by
  have hc : ContinuousOn (v t) (Icc 0 1) :=
    h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hu ↦ ⟨ht,hu⟩)
  exact continuousOn_const.mul ((hc.pow n).pow 2)

theorem sample_nn (hw : 0 < w t) (v : Scalar) (n : ℕ) : 0 ≤ sample w v n t :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun u ↦ mul_nonneg hw.le (sq_nonneg _))

theorem panel_lower {a b c d η Y : ℝ}
    (hw : ∀ s ∈ Icc 0 T, 0 < w s) (hv : ContinuousOn (unpair v) (box T))
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (hc : 0 ≤ c) (hcd : c < d)
    (hd : d ≤ 1) (hη : 0 < η) (hY : 0 < Y)
    (hu : ∀ s ∈ Icc a b, ∀ y ∈ Icc c d, η < w s ∧ Y < (v s y)^2)
    {n : ℕ} (hi : ContinuousOn (sample w v n) (Icc 0 T)) :
    ((b-a)*(d-c)*η)*Y^n ≤ moment T (sample w v n) := by
  have h₁ (s : ℝ) (hs : s ∈ Icc a b) : (d-c)*(η*Y^n) ≤ sample w v n s := by
    have hh : s ∈ Icc 0 T := ⟨ha.trans hs.1,hs.2.trans hb⟩
    apply strip_lower hc hcd.le hd (panel_slice hv hh w n)
      (fun _ _ ↦ mul_nonneg (hw _ hh).le (sq_nonneg _))
    intro y hy
    obtain ⟨h₀,h₂⟩ := hu s hs y hy
    rw [panel,← pow_mul,Nat.mul_comm,pow_mul]
    exact mul_le_mul h₀.le (pow_le_pow_left₀ hY.le h₂.le n) (by positivity) (hw _ hh).le
  have ht := (ha.trans hab.le).trans hb
  have he := strip_lower ha hab.le hb hi (fun s hs ↦ sample_nn (hw s hs) v n) h₁
  rw [moment,mass_interval _ ht]
  linarith only [he]

theorem point_bound (hT : 0 < T) (hQ : 0 < Q)
    (hw : ContinuousOn w (Icc 0 T)) (hp : ∀ s ∈ Icc 0 T, 0 < w s)
    (hv : ContinuousOn (unpair v) (box T))
    (hi : ∀ n : ℕ, 1 ≤ n → ContinuousOn (sample w v n) (Icc 0 T))
    (hu : ∀ j : ℕ, moment T (sample w v (2^j)) ≤ Q^(2^j:ℕ))
    (ht : t ∈ Icc 0 T) (hy : u ∈ Icc 0 1) : (v t u)^2 ≤ Q := by
  by_contra! hh
  obtain ⟨Y,h₁,h₂⟩ := exists_between hh
  have ha : (t,u) ∈ box T := ⟨ht,hy⟩
  let η := w t/2
  have hη : 0 < η := half_pos (hp _ ht)
  have hc : ContinuousOn (fun z : ℝ × ℝ ↦ w z.1) (box T) :=
    hw.comp continuousOn_fst (fun _ h ↦ h.1)
  have hU : {z : ℝ × ℝ | η < w z.1 ∧ Y < (v z.1 z.2)^2} ∈ 𝓝[box T] (t,u) :=
    inter_mem ((hc _ ha).preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self (hp _ ht))))
      (((hv.pow 2) _ ha).preimage_mem_nhdsWithin (Ioi_mem_nhds h₂))
  obtain ⟨a,b,c,d,ha,hb,hb',hc,hd,hd',hr⟩ := rectangle hT ht hy hU
  have hB : 0 < (b-a)*(d-c)*η :=
    mul_pos (mul_pos (sub_pos.mpr hb) (sub_pos.mpr hd)) hη
  apply (not_le.mpr h₁)
  apply no_dyadic_gap hQ hB
  intro j
  exact (panel_lower hp hv ha hb hb' hc hd hd' hη (hQ.trans h₁) hr
    (hi (2^j) (one_le_pow₀ (by decide)))).trans (hu j)

#print axioms inside_interval
#print axioms rectangle
#print axioms strip_lower
#print axioms panel_slice
#print axioms sample_nn
#print axioms panel_lower
#print axioms point_bound

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
