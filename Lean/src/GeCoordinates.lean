import GeRestriction

/-!
Appendix B.2, lines 2951–2988. Classification A/C.
The three coordinates are normalized ray time, the real metric
parameter and the real angular coordinate. All regularity orders
are finite.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev Space := ℝ × ℝ × ℝ

def ambient (F : Flow) (y : Space) := F y.1 y.2.1 y.2.2

def dt : Space := (1,0,0)
def du : Space := (0,1,0)
def da : Space := (0,0,1)

theorem line_time (u α : ℝ) : Straight (fun t => (t,u,α)) dt := by
  intro t
  exact (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)

theorem line_param (t α : ℝ) : Straight (fun u => (t,u,α)) du := by
  intro u
  exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' u).prodMk (hasDerivAt_const _ _))

theorem line_angle (t u : ℝ) : Straight (fun α => (t,u,α)) da := by
  intro α
  exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' α))

def mixedAxis (f : Space → ℂ) (i n : ℕ) := partialN (partialN f da n) du i

variable {F : Flow} {t θ : ℝ} {J i n : ℕ}

theorem row_formula (hf : NearC J (ambient F) (t,0,θ)) (hn : n ≤ J) :
    row θ (F t) n =ᶠ[𝓝 (0:ℝ)] fun s => partialN (ambient F) da n (t,s,θ) := by
  filter_upwards [((line_param t θ) 0).continuousAt.tendsto.eventually hf.around] with u hu
  exact normalized_line (line_angle t u) hu hn

theorem data_formula (hf : NearC J (ambient F) (t,0,θ)) (h : i+n ≤ J) :
    data θ (F t) i n = mixedAxis (ambient F) i n (t,0,θ) := by
  have h₁ : NearC i (partialN (ambient F) da n) (t,0,θ) := hf.normalized da h
  exact (nc_congr (row_formula hf (by omega : n ≤ J)) i).trans
    (normalized_line (line_param t θ) h₁ le_rfl)

theorem smooth_slice (hf : NearC J (ambient F) (t,0,θ)) :
    smoothTwo J θ (F t) := by
  constructor
  · filter_upwards [((line_param t θ) 0).continuousAt.tendsto.eventually hf.around] with u hu
    exact line_regular (f := ambient F) (c := fun α => (t,u,α)) (line_angle t u) hu
  · intro k hk
    have h : NearC (J-k) (partialN (ambient F) da k) (t,0,θ) :=
      hf.normalized da (by omega)
    have h₁ : SmoothAt (J-k) (fun s => partialN (ambient F) da k (t,s,θ)) 0 :=
      line_regular (line_param t θ) h
    exact h₁.congr (row_formula hf hk)

theorem mixed_axis_derivative {f : Space → ℂ} {y : Space} (hf : NearC (J+1) f y)
    (h : i+n ≤ J) :
    axis (mixedAxis f i n) dt y = mixedAxis (axis f dt) i n y := by
  have h₁ : NearC (i+1) (partialN f da n) y := hf.normalized da (by omega)
  have he : axis (partialN f da n) dt =ᶠ[𝓝 y] partialN (axis f dt) da n := by
    filter_upwards [hf.around] with z hz
    exact hz.commute_normalized (by omega) da dt
  unfold mixedAxis
  rw [h₁.commute_normalized le_rfl]
  exact (partial_congr he du i).eq_of_nhds

theorem data_derivative (hf : NearC (J+1) (ambient F) (t,0,θ)) (h : i+n ≤ J) :
    HasDerivAt (fun s => data θ (F s) i n)
      (mixedAxis (axis (ambient F) dt) i n (t,0,θ)) t := by
  have h₁ : NearC (i+1) (partialN (ambient F) da n) (t,0,θ) :=
    hf.normalized da (by omega)
  have h₂ : NearC 1 (mixedAxis (ambient F) i n) (t,0,θ) :=
    h₁.normalized du (by omega)
  rw [← mixed_axis_derivative hf h]
  apply (line_derivative (line_time 0 θ) (h₂.diff le_rfl)).congr_of_eventuallyEq
  filter_upwards [((line_time 0 θ) t).continuousAt.tendsto.eventually hf.around] with s hs
  exact data_formula hs (by omega)

theorem table_trace {G : Flow}
    (hf : ∀ s ∈ seg, NearC (J+1) (ambient F) (s,0,θ))
    (hg : ∀ s ∈ interiorTime, axis (ambient F) dt =ᶠ[𝓝 (s,0,θ)] ambient G) :
    TableTrace J θ F G := by
  intro i n hin
  constructor
  · intro s hs
    exact (data_derivative (hf s hs) hin).continuousAt.continuousWithinAt
  · intro s hs
    have h₀ := hf s (inside hs)
    have h₁ : NearC J (ambient G) (s,0,θ) :=
      (h₀.axis_at dt le_rfl).congr (hg s hs).symm
    have he := partial_congr (partial_congr (hg s hs) da n) du i
    have he' : mixedAxis (axis (ambient F) dt) i n (s,0,θ) =
        mixedAxis (ambient G) i n (s,0,θ) := he.eq_of_nhds
    dsimp only
    rw [data_formula h₁ hin,← he']
    exact data_derivative h₀ hin

def liftFlow (f : ℝ → ℝ → ℂ) : Flow := fun s u _ => f s u

theorem single_trace {f g : ℝ → ℝ → ℂ}
    (hf : ∀ s ∈ seg, NearC (J+1) (ambient (liftFlow f)) (s,0,0))
    (hg : ∀ s ∈ interiorTime,
      axis (ambient (liftFlow f)) dt =ᶠ[𝓝 (s,0,0)] ambient (liftFlow g)) :
    SingleTrace J f g := by
  intro i hi
  have h := table_trace hf hg i 0 (by omega)
  have aux (w : ℝ → ℝ → ℂ) (t : ℝ) : row 0 (liftFlow w t) 0 = w t :=
    funext fun u => nc_zero (liftFlow w t u) 0
  simpa only [data,aux] using h

#print axioms line_time
#print axioms line_param
#print axioms line_angle
#print axioms row_formula
#print axioms data_formula
#print axioms smooth_slice
#print axioms mixed_axis_derivative
#print axioms data_derivative
#print axioms table_trace
#print axioms single_trace
end Helmholtz.Concentration.BTwo.Ge
end
