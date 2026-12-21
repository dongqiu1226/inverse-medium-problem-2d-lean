import ScTimedMesh

/-!
Lemma 4.2, lines 884–889. From a normalized integral arc to
an actual solution on the real line. Pasting at both endpoints
uses matching derivatives. T can be positive, negative or zero.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {Y : V → V} {T a : ℝ} {x y : ℝ → V}

def splice (a : ℝ) (x y : ℝ → V) (s : ℝ) := if s ≤ a then x s else y s

theorem splice_right (he : x a = y a) {s : ℝ} (hs : a ≤ s) : splice a x y s = y s := by
  unfold splice
  split_ifs with h
  · rw [le_antisymm h hs,he]
  · rfl

theorem splice_derivative {v : V} (he : x a = y a)
    (hx : HasDerivAt x v a) (hy : HasDerivAt y v a) :
    HasDerivAt (splice a x y) v a := by
  have hl : HasDerivWithinAt (splice a x y) v (Iic a) a :=
    hx.hasDerivWithinAt.congr (fun u hu ↦ by simp [splice,show u ≤ a from hu])
      (by simp [splice])
  have hr : HasDerivWithinAt (splice a x y) v (Ici a) a :=
    hy.hasDerivWithinAt.congr (fun _ hu ↦ splice_right he hu) (splice_right he le_rfl)
  have h := hl.union hr
  rwa [Iic_union_Ici,hasDerivWithinAt_univ] at h

theorem splice_field (he : x a = y a) {s : ℝ}
    (hx : s ≤ a → HasDerivAt x (Y (x s)) s)
    (hy : a ≤ s → HasDerivAt y (Y (y s)) s) :
    HasDerivAt (splice a x y) (Y (splice a x y s)) s := by
  rcases lt_trichotomy s a with h | h | h
  · rw [show splice a x y s = x s by simp [splice,h.le]]
    apply (hx h.le).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with u hu
    exact if_pos (le_of_lt hu)
  · subst s
    rw [show splice a x y a = x a by simp [splice]]
    exact splice_derivative he (hx le_rfl) (by rw [he]; exact hy le_rfl)
  · rw [splice_right he h.le]
    apply (hy h.le).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with u hu
    exact splice_right he (le_of_lt hu)

def TotalField (Y : V → V) : Prop :=
  ∀ p : V, ∃ z : ℝ → V, z 0 = p ∧ ∀ t, HasDerivAt z (Y (z t)) t

theorem total_scaled (ht : TotalField Y) (k : ℝ) :
    TotalField (fun p ↦ k • Y p) := by
  intro p
  obtain ⟨z,h0,hz⟩ := ht p
  refine ⟨fun s ↦ z (k*s),by simpa using h0,?_⟩
  intro t
  simpa only [Function.comp_def,mul_one] using
    (hz (k*t)).scomp t ((hasDerivAt_id' t).const_mul k)


theorem paste_arc (ht : TotalField Y) (h : ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivAt x (Y (x t)) t) :
    ∃ z : ℝ → V, z 0 = x 0 ∧ z 1 = x 1 ∧ ∀ t, HasDerivAt z (Y (z t)) t := by
  obtain ⟨l,hl,hl'⟩ := ht (x 0)
  obtain ⟨r,hr,hr'⟩ := ht (x 1)
  let y := fun t ↦ r (t-1)
  have hy : x 1 = y 1 := by simpa [y] using hr.symm
  have hy' (s : ℝ) : HasDerivAt y (Y (y s)) s := by
    simpa only [y,Function.comp_def,one_smul] using
      (hr' (s-1)).scomp s ((hasDerivAt_id' s).sub_const 1)
  let w := splice 1 x y
  have hw : l 0 = w 0 := by simp [w,splice,hl]
  have hw' (s : ℝ) (hs : 0 ≤ s) : HasDerivAt w (Y (w s)) s :=
    splice_field hy (fun hu ↦ h s ⟨hs,hu⟩) (fun _ ↦ hy' s)
  refine ⟨splice 0 l w,by simp [splice,hl],?_,?_⟩
  · rw [splice_right hw zero_le_one]
    simp [w,splice]
  intro t
  exact splice_field hw (fun _ ↦ hl' t) (hw' t)

theorem extend_integral_arc (ht : TotalField Y) (hc : Continuous Y)
    (ha : IntegralArc Y T x) :
    ∃ z : ℝ → V, z 0 = x 0 ∧ z T = x 1 ∧ ∀ t, HasDerivAt z (Y (z t)) t := by
  by_cases h0 : T = 0
  · obtain ⟨z,hz,hz'⟩ := ht (x 0)
    refine ⟨z,hz,?_,hz'⟩
    simpa [h0,hz] using (ha.2 1 ⟨zero_le_one,le_rfl⟩).symm
  let f := fun s ↦ T • Y (x s)
  let g := fun t ↦ x 0 + ∫ s in (0:ℝ)..t, f s
  have hf : Continuous f := continuous_const.smul (hc.comp ha.1)
  have hg (t : ℝ) (hu : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt g (T • Y (g t)) t := by
    have he : g t = x t := (ha.2 _ hu).symm
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add _
  obtain ⟨z,hz,hz',hs⟩ := paste_arc (total_scaled ht T) hg
  refine ⟨fun u ↦ z (u/T),?_,?_,?_⟩
  · simpa [g] using hz
  · change z (T/T) = x 1
    rw [div_self h0,hz']
    exact (ha.2 1 ⟨zero_le_one,le_rfl⟩).symm
  intro t
  have hd := (hs (t/T)).scomp t ((hasDerivAt_id' t).div_const T)
  simpa only [Function.comp_def,one_div,inv_smul_smul₀ h0] using hd

#print axioms splice_right
#print axioms splice_derivative
#print axioms splice_field
#print axioms total_scaled
#print axioms paste_arc
#print axioms extend_integral_arc

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
