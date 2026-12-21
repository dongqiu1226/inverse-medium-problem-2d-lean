import GePhaseSymmetry

/-!
Appendix B.2, lines 2953–2988. Real rays use optical time normalized
to [0,1]. The variable u multiplies the metric coefficients. Motion
below consists only of the real first order equations and ordinary
local regularity, independently of any complex generating function.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev Time := ℝ × ℝ
abbrev Multiplier := ℝ → ℝ → ℝ
def track {E : Type*} (x : ℝ → ℝ → E) (y : Time) := x y.1 y.2
def clock (y : Space) : Time := (y.1,y.2.1)
def scene (x : Trajectory) (y : Space) : Point := (track x (clock y),y.2.2)

def force (μ : MetricJet) (J : ℕ) (z : Plane) (l : Fin 2) (u : ℝ) :=
  ∑ i ∈ Finset.range (J+1), u^i * (fderiv ℝ (μ i) z (basisVec l) / 2)

def positionLaw (x p : Trajectory) (g : Multiplier) (y : Time) :=
  HasDerivAt (fun s => x s y.2) (track g y • track p y) y.1

def momentumLaw (J : ℕ) (μ : MetricJet) (x p : Trajectory) (g : Multiplier)
    (y : Time) := ∀ l : Fin 2, HasDerivAt (fun s => p s y.2 l)
      (track g y * force μ J (track x y) l y.2) y.1

def positionInside (x : Trajectory) :=
  ∀ t ∈ seg, x t 0 ∈ U

def localSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : ℕ) (x : ℝ → ℝ → E) :=
  ∀ t ∈ seg, NearC (J+1) (track x) (t,0)

def localLaws (J : ℕ) (μ : MetricJet) (x p : Trajectory) (g : Multiplier) : Prop :=
  ∀ t ∈ interiorTime, ∀ᶠ y in 𝓝 (t,(0:ℝ)),
    positionLaw x p g y ∧ momentumLaw J μ x p g y

def momentumC (p : Trajectory) (t : ℝ) : Momentum := fun l u => (p t u l : ℂ)
def factorC (g : Multiplier) (t u : ℝ) := (g t u : ℂ)

variable {J : ℕ} {x p : Trajectory} {g : Multiplier} {μ : MetricJet}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem NearC.pair {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : E → F} {r : E → D} {z : E} (hf : NearC J f z) (hr : NearC J r z) :
    NearC J (fun y => (f y,r y)) z := by
  filter_upwards [hf,hr] with y hy hz
  exact hy.prodMk hz

theorem clock_smooth : ContDiff ℝ J clock :=
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)

theorem localSmooth.sample_at {f : ℝ → ℝ → E} (hf : localSmooth J f)
    {t : ℝ} (ht : t ∈ seg) : NearC (J+1) (f t) 0 := by
  have he : ContDiff ℝ (J+1 : ℕ) (fun u : ℝ => (t,u)) := contDiff_const.prodMk contDiff_id
  exact (hf t ht).comp (NearC.of_contDiff he 0)

theorem localSmooth.lift {f : ℝ → ℝ → E} (hf : localSmooth J f)
    {t : ℝ} (ht : t ∈ seg) (θ : ℝ) :
    NearC (J+1) (fun y => track f (clock y)) (t,0,θ) :=
  (hf t ht).comp (f := clock) (NearC.of_contDiff clock_smooth (t,0,θ))

theorem localSmooth.scene_at (hf : localSmooth J x)
    {t : ℝ} (ht : t ∈ seg) (θ : ℝ) :
    NearC (J+1) (scene x) (t,0,θ) := by
  have ha : ContDiff ℝ (J+1 : ℕ) (fun y : Space => y.2.2) :=
    contDiff_snd.comp contDiff_snd
  exact (hf.lift ht θ).pair (NearC.of_contDiff ha _)

theorem localSmooth.inside_at (hf : localSmooth J x) (hi : positionInside x)
    {t : ℝ} (ht : t ∈ seg) : Inside (x t) :=
  (hf.sample_at ht).at_point.continuousAt.eventually (isOpen_ball.eventually_mem (hi t ht))

theorem localSmooth.nearby (hf : localSmooth J x) (hi : positionInside x)
    {t : ℝ} (ht : t ∈ seg) :
    ∀ᶠ y in 𝓝 (t,(0:ℝ)), track x y ∈ U :=
  (hf t ht).at_point.continuousAt.eventually (isOpen_ball.eventually_mem (hi t ht))

theorem localLaws.nearby (hl : localLaws J μ x p g) (hf : localSmooth J x)
    (hi : positionInside x) {t : ℝ} (ht : t ∈ interiorTime) (θ : ℝ) :
    ∀ᶠ y in 𝓝 (t,(0:ℝ),θ), positionLaw x p g (clock y) ∧
      momentumLaw J μ x p g (clock y) ∧ track x (clock y) ∈ U := by
  have h : ContinuousAt clock (t,0,θ) := (clock_smooth (J := 1)).continuous.continuousAt
  filter_upwards [h.eventually (hl t ht),h.eventually (hf.nearby hi (inside ht))] with y hy hu
  exact ⟨hy.1,hy.2,hu⟩

theorem time_axis_eq {F G : Flow} {t θ : ℝ} (hf : NearC (J+1) (ambient F) (t,0,θ))
    (h : ∀ᶠ y in 𝓝 (t,(0:ℝ),θ), HasDerivAt (fun s => F s y.2.1 y.2.2)
      (ambient G y) y.1) :
    axis (ambient F) dt =ᶠ[𝓝 (t,0,θ)] ambient G := by
  filter_upwards [hf.around,h] with y hy hd
  exact (line_derivative (f := ambient F) (t := y.1) (line_time y.2.1 y.2.2)
    (hy.diff (by omega))).unique hd

#print axioms NearC.pair
#print axioms clock_smooth
#print axioms localSmooth.sample_at
#print axioms localSmooth.lift
#print axioms localSmooth.scene_at
#print axioms localSmooth.inside_at
#print axioms localSmooth.nearby
#print axioms localLaws.nearby
#print axioms time_axis_eq
end Helmholtz.Concentration.BTwo.Ge
end
