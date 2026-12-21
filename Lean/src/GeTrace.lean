import GeMomentum

/-!
Appendix B.2, lines 2974–2987. Classification C.
Coefficientwise calculus on a finite interval. The differentiation
parameter is the normalized ray time, distinct from the metric parameter.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev interiorTime := Ioo (0 : ℝ) 1

theorem inside {t : ℝ} (ht : t ∈ interiorTime) : t ∈ seg := Ioo_subset_Icc_self ht

def Trace (J : ℕ) (F R : ℝ → P) : Prop :=
  ∀ i ≤ J, ContinuousOn (fun t => (F t).coeff i) seg ∧
    ∀ t ∈ interiorTime, HasDerivAt (fun s => (F s).coeff i) ((R t).coeff i) t

theorem Trace.replace {J : ℕ} {F R S : ℝ → P}
    (h : Trace J F R) (he : ∀ t ∈ interiorTime, Match J (R t) (S t)) :
    Trace J F S := by
  intro i hi
  refine ⟨(h i hi).1,?_⟩
  intro t ht
  rw [← he t ht i hi]
  exact (h i hi).2 t ht

theorem trace_const (J : ℕ) (p : P) :
    Trace J (fun _ => p) (fun _ => 0) := by
  intro i _
  refine ⟨continuousOn_const,?_⟩
  intro t _
  simpa using hasDerivAt_const t (p.coeff i)

theorem Trace.add {J : ℕ} {F G R S : ℝ → P}
    (hf : Trace J F R) (hg : Trace J G S) :
    Trace J (fun t => F t + G t) (fun t => R t + S t) := by
  intro i hi
  simp only [coeff_add]
  exact ⟨(hf i hi).1.add (hg i hi).1,fun t ht =>
    ((hf i hi).2 t ht).add ((hg i hi).2 t ht)⟩

theorem Trace.sub {J : ℕ} {F G R S : ℝ → P}
    (hf : Trace J F R) (hg : Trace J G S) :
    Trace J (fun t => F t - G t) (fun t => R t - S t) := by
  intro i hi
  simp only [coeff_sub]
  exact ⟨(hf i hi).1.sub (hg i hi).1,fun t ht =>
    ((hf i hi).2 t ht).sub ((hg i hi).2 t ht)⟩

theorem trace_sum {J : ℕ} {ι : Type*} (s : Finset ι) (F R : ι → ℝ → P)
    (h : ∀ i ∈ s, Trace J (F i) (R i)) :
    Trace J (fun t => ∑ i ∈ s, F i t) (fun t => ∑ i ∈ s, R i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using trace_const J 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Trace.weight {J i : ℕ} {F R : ℝ → P} (h : Trace (J-i) F R)
    {q : P} (hq : Vanish i q) :
    Trace J (fun t => q * F t) (fun t => q * R t) := by
  intro j hj
  simp only [coeff_product]
  constructor
  · apply continuousOn_finsetSum
    intro k hk
    rcases lt_or_ge k i with hki|hki
    · simpa only [hq k hki,zero_mul] using
        (show ContinuousOn (fun _ : ℝ => (0:ℂ)) seg from continuousOn_const)
    exact continuousOn_const.mul (h (j-k) (by omega)).1
  · intro t ht
    apply HasDerivAt.fun_sum
    intro k _
    rcases lt_or_ge k i with hki|hki
    · rw [hq k hki]
      simpa only [zero_mul] using (hasDerivAt_const t (0:ℂ))
    exact ((h (j-k) (by omega)).2 t ht).const_mul _

theorem trace_tower {J : ℕ} {p : P} (hp : Vanish 1 p)
    (F R : ℕ → ℝ → P) (h : ∀ i ≤ J, Trace (J-i) (F i) (R i)) :
    Trace J (fun t => tower J p (fun i => F i t))
      (fun t => tower J p (fun i => R i t)) := by
  refine trace_sum (Finset.range (J+1)) (fun i t => p^i * F i t)
    (fun i t => p^i * R i t) ?_
  intro i hi
  exact (h i (by simpa using hi)).weight (hp.power i)

theorem constant_derivative {f : ℝ → ℂ} {c : ℂ}
    (hc : ContinuousOn f seg) (hd : ∀ t ∈ interiorTime, HasDerivAt f c t)
    {t : ℝ} (ht : t ∈ seg) :
    f t - f 0 = (t:ℂ) * c := by
  have hseg : Icc 0 t ⊆ seg := Icc_subset_Icc le_rfl ht.2
  have hder (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt f c s :=
    hd s ⟨hs.1,hs.2.trans_le ht.2⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hc.mono hseg) hder (show IntervalIntegrable (fun _ => c) volume 0 t from
      intervalIntegrable_const)
  simpa only [intervalIntegral.integral_const,sub_zero,Complex.real_smul] using he.symm

theorem Trace.increment {J : ℕ} {F R : ℝ → P} {d : P}
    (h : Trace J F R) (he : ∀ t ∈ interiorTime, Match J (R t) d) :
    Match J (F 1 - F 0) d := by
  intro i hi
  obtain ⟨hc,hd⟩ := h i hi
  have h₁ (t : ℝ) (ht : t ∈ interiorTime) :
      HasDerivAt (fun s => (F s).coeff i) (d.coeff i) t := by
    rw [← he t ht i hi]
    exact hd t ht
  rw [coeff_sub]
  simpa only [Complex.ofReal_one,one_mul] using
    constant_derivative hc h₁ (show (1:ℝ) ∈ seg from ⟨zero_le_one,le_rfl⟩)

#print axioms inside
#print axioms Trace.replace
#print axioms trace_const
#print axioms Trace.add
#print axioms Trace.sub
#print axioms trace_sum
#print axioms Trace.weight
#print axioms trace_tower
#print axioms constant_derivative
#print axioms Trace.increment
end Helmholtz.Concentration.BTwo.Ge
end
