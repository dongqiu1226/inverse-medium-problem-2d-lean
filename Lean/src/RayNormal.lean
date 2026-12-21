import RayPolar

/-!
Lemma 5.7 (lem:stationary) and the polarized identity in Lemma 5.5.
The Santaló input is for arbitrary supported planar functions and incoming
functions, with time normalized by optical arclength. The factor n from
the phase-space density cancels the 1/n in the first ray. Each of the two
orientations contributes 1/j in the second ray. Check the incoming measure
normalization against the source before using this as a paper theorem.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Real

abbrev Kernel := Plane → Plane → ℝ
def normal (j : Kernel) (x y : Plane) : ℝ := 2 / j x y

def pairing (K : Kernel) (v w : Contrast) : ℝ :=
  ∫ x, v x * (∫ y, K x y * w y ∂area) ∂area

def form (K : Kernel) (v : Contrast) := pairing K v v

/-- Explicit geometric input. Its application to this family of rays
remains open. No inverse estimate, data map, or normal kernel is assumed. -/
def Santalo (n : Medium) (b : ℝ) (u : Rays) (τ : ExitTimes) (Q : Entry) : Prop :=
  ∀ f : Plane → ℝ, Measurable f → MemLp f 2 volume →
    (∀ y, 1 ≤ ‖y‖ → f y = 0) → ∀ g : InData b,
    (∫ q, (∫ t in Icc 0 (τ n q), f (u n q t).1 / n.n (u n q t).1) * g q
      ∂incomingMeasure b) =
    ∫ x, f x * (∫ θ, g (Q x θ) ∂circle) ∂area

theorem adjoint_ray {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) {Q : Entry} (hs : Santalo n b u τ Q)
    {v : Contrast} (hv : Supported v) (g : InData b) :
    inner ℝ (J n v) g = ∫ x, v x * (∫ θ, g (Q x θ) ∂circle) ∂area := by
  have hmem : MemLp (source v) 2 volume := (Lp.memLp v).indicator measurableSet_ball
  have hoff (y : Plane) (hy : 1 ≤ ‖y‖) : source v y = 0 := by
    have hy' : y ∉ D := by simpa [D,mem_ball] using hy
    exact indicator_of_notMem hy' _
  have hr := hrep n hn v hv _ (source_meas v) (source_ae hv)
  rw [L2.inner_def]
  refine Eq.trans ?_ ((hs _ (source_meas v) hmem hoff g).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hr] with q hq
    change inner ℝ (J n v q) (g q) = _
    rw [Real.inner_apply,hq.2] <;> ring
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (source_ae hv)] with x hx
    rw [hx]

theorem normal_row (j : Kernel) (w : Contrast) (x : Plane) :
    (∫ y, normal j x y * w y ∂area) = 2 * radialRow j w x := by
  unfold area radialRow
  rw [← integral_indicator measurableSet_ball,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ D
  · rw [indicator_of_mem hy,source,indicator_of_mem hy,normal]
    ring
  · simp [hy,source]

theorem normal_pair {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) {Q : Entry} {P : Center}
    (hq : PullbackNull b Q) (hp : Through n τ Q P) (hs : Santalo n b u τ Q)
    {j : Kernel} (hl : PolarLaw n u τ Q P j)
    (hm : ∀ᵐ x ∂area, Measurable (j x)) {v w : Contrast}
    (hv : Supported v) (hw : Supported w)
    (hi : ∀ᵐ x ∂area, Integrable (fun y => source w y / j x y) volume) :
    inner ℝ (J n v) (J n w) = pairing (normal j) v w := by
  rw [adjoint_ray hn hrep hs hv,pairing]
  apply integral_congr_ae
  filter_upwards [split_ray hn hrep hq hp hw,polar_row hl hm hi] with x hsplit hrow
  rw [normal_row,integral_congr_ae hsplit,
    integral_add (hrow true).1 (hrow false).1,(hrow true).2,(hrow false).2,two_mul]

theorem normal_energy {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) {Q : Entry} {P : Center}
    (hq : PullbackNull b Q) (hp : Through n τ Q P) (hs : Santalo n b u τ Q)
    {j : Kernel} (hl : PolarLaw n u τ Q P j)
    (hm : ∀ᵐ x ∂area, Measurable (j x)) {v : Contrast}
    (hv : Supported v)
    (hi : ∀ᵐ x ∂area, Integrable (fun y => source v y / j x y) volume) :
    ‖J n v‖^2 = form (normal j) v := by
  rw [← real_inner_self_eq_norm_sq]
  exact normal_pair hn hrep hq hp hs hl hm hv hv hi

#print axioms adjoint_ray
#print axioms normal_row
#print axioms normal_pair
#print axioms normal_energy
end Helmholtz.Interfaces.RayForms
end
