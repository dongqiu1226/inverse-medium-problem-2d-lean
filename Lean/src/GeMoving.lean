import GeSeries

/-!
Appendix B.2, lines 2968–2987. Classification C.
Coefficientwise differentiation along a time dependent ray. The
real derivatives are taken before the angle substitution, so that
no function of a complex angle is evaluated.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev Flow := ℝ → Two
abbrev Family := ℝ → Rows

def ScalarTrace (f g : ℝ → ℂ) : Prop :=
  ContinuousOn f seg ∧ ∀ t ∈ interiorTime, HasDerivAt f (g t) t

def TableTrace (J : ℕ) (θ : ℝ) (F G : Flow) : Prop :=
  ∀ i n, i+n ≤ J → ScalarTrace (fun t => data θ (F t) i n)
    (fun t => data θ (G t) i n)

theorem trace_embed {f g : ℝ → ℂ} (h : ScalarTrace f g) (J : ℕ) :
    Trace J (fun t => C (f t)) (fun t => C (g t)) := by
  intro i _
  cases i with
  | zero => simpa [coeff_C,ScalarTrace] using h
  | succ i =>
    simp only [coeff_C,show i+1 ≠ 0 by omega,show 0 ≠ i+1 by omega,if_false]
    exact ⟨continuousOn_const,fun t _ => hasDerivAt_const _ _⟩

theorem trace_pull {J : ℕ} {p : P} {θ : ℝ} {F G : Flow} (hp : Vanish 1 p)
    (h : TableTrace J θ F G) :
    Trace J (fun t => pull J p θ (F t)) (fun t => pull J p θ (G t)) := by
  refine trace_tower X_vanish
    (fun i t => scalar (J-i) p (data θ (F t) i))
    (fun i t => scalar (J-i) p (data θ (G t) i)) ?_
  intro i hi
  refine trace_tower hp
    (fun n t => C (data θ (F t) i n))
    (fun n t => C (data θ (G t) i n)) ?_
  intro n hn
  exact trace_embed (h i n (by omega)) _

theorem Trace.lower {J i : ℕ} {F G : ℝ → P} (h : Trace J F G) (hi : i ≤ J) :
    Trace i F G := fun k hk => h k (hk.trans hi)

theorem trace_series {J : ℕ} {p : P} {θ : ℝ} {F G : Family}
    (hp : Vanish 1 p)
    (h : ∀ i ≤ J, TableTrace J θ (fun t => F t i) (fun t => G t i)) :
    Trace J (fun t => series J p θ (F t)) (fun t => series J p θ (G t)) := by
  refine trace_tower X_vanish
    (fun i t => pull J p θ (F t i))
    (fun i t => pull J p θ (G t i)) ?_
  intro i hi
  exact (trace_pull hp (h i hi)).lower (Nat.sub_le _ _)

theorem trace_full {J : ℕ} {p : P} {θ : ℝ} {F G : Flow} {R : ℝ → P}
    (hp : Vanish 1 p) (h : TableTrace J θ F G)
    (he : ∀ t ∈ interiorTime, Match J (pull J p θ (G t)) (R t)) :
    Trace J (fun t => pull J p θ (F t)) R :=
  (trace_pull hp h).replace he

def frozenRows (Φ : PhaseJet) (z : Plane) (d : ℕ) : Rows :=
  fun i => inAngle (iteratedDeriv d (Φ i z))

theorem derivative_sub {f g : ℝ → ℂ} {θ : ℝ} {J : ℕ}
    (hf : SmoothAt J f θ) (hg : SmoothAt J g θ) {i : ℕ} (hi : i ≤ J) :
    iteratedDeriv i (fun t => f t - g t) θ =
      iteratedDeriv i f θ - iteratedDeriv i g θ := by
  have h := nc_sub hf hg hi
  unfold nc at h
  rw [← sub_div] at h
  have he := congrArg (fun w : ℂ => w * (i.factorial:ℂ)) h
  simpa only [div_mul_cancel₀ _ (fact_ne i)] using he

theorem frozen_difference {J d : ℕ} {p : P} {θ : ℝ} {Φ : PhaseJet} {z z' : Plane}
    (hp : Vanish 1 p) (hd : d ≤ 1)
    (hz : ∀ i ≤ J, SmoothAt (J+1) (Φ i z) θ)
    (hz' : ∀ i ≤ J, SmoothAt (J+1) (Φ i z') θ) :
    Match J (series J p θ (frozenRows Φ z' d) - series J p θ (frozenRows Φ z d))
      (mixed J p (endpointTable Φ z z' θ d)) := by
  refine ((frozen J hp θ (fun i => iteratedDeriv d (Φ i z'))).sub
    (frozen J hp θ (fun i => iteratedDeriv d (Φ i z)))).trans ?_
  apply Match.of_eq
  rw [← mixed_sub]
  apply mixed_congr
  intro i n hi
  have hil : i ≤ J := by omega
  rw [endpointTable,derivative_sub (hz' i hil) (hz i hil) (by omega : n+d ≤ J+1)]
  rw [nc,nc,shifted_iterate,shifted_iterate,sub_div]

theorem actual_endpoint {J d : ℕ} {θ : ℝ} {Φ : PhaseJet} {z z' : Plane}
    (a : ℕ → ℂ) (hd : d ≤ 1)
    (hz : ∀ i ≤ J, SmoothAt (J+1) (Φ i z) θ)
    (hz' : ∀ i ≤ J, SmoothAt (J+1) (Φ i z') θ)
    {j : ℕ} (hj : j ≤ J) :
    substituted Φ J z z' θ a d j =
      (series J (correction J a) θ (frozenRows Φ z' d) -
       series J (correction J a) θ (frozenRows Φ z d)).coeff j := by
  rw [substituted_eq Φ J z z' θ a d hj]
  exact (frozen_difference (correction_zero J a) hd hz hz' j hj).symm

#print axioms trace_embed
#print axioms trace_pull
#print axioms Trace.lower
#print axioms trace_series
#print axioms trace_full
#print axioms derivative_sub
#print axioms frozen_difference
#print axioms actual_endpoint
end Helmholtz.Concentration.BTwo.Ge
end
