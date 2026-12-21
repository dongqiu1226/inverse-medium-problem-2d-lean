import Helmholtz.Data
import Helmholtz.SimpleRigidity

/-!
Lemma 5.3, lines 1560–1584. The change of variables is isolated in
Santalo and the off-diagonal Jacobian in Incoming. Neither contains a
comparison of distances in two media. The same minimizing family is used
for the optical length, the change of variables and the endpoint trace.
The underlying Mukhometov estimate is recalled in the manuscript.
Classification C here refers to proof obligations for its application.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalComparison
open MeasureTheory Set Filter Helmholtz.Data
open scoped Real Topology

abbrev Point := Helmholtz.Data.Plane
abbrev Rays := ℝ → ℝ → ℝ → Point
abbrev Boundary := ℝ → ℝ → ℝ

def period (b : ℝ) := 2 * π * b
def point (b s : ℝ) : Point :=
  Real.cos (s/b) • (!₂[b,0] : Point) + Real.sin (s/b) • (!₂[0,b] : Point)
def speed (a : Medium) (x : Point) := Real.sqrt (a.n x)
def length (f : Point → ℝ) (c : ℝ → Point) :=
  ∫ u in (0 : ℝ)..1, f (c u) * ‖deriv c u‖
def travel (a : Medium) (γ : Rays) (s t : ℝ) := length (speed a) (γ s t)
def gap (a d : Medium) (γ η : Rays) (s t : ℝ) :=
  travel a γ s t - travel d η s t

def Allowed (b s t : ℝ) (c : ℝ → Point) : Prop :=
  ContDiff ℝ 1 c ∧ c 0 = point b s ∧ c 1 = point b t ∧
  ∀ u ∈ Icc (0 : ℝ) 1, c u ∈ Metric.closedBall (0 : Point) b

def Minimizing (b : ℝ) (a : Medium) (γ : Rays) : Prop :=
  ∀ s t, Allowed b s t (γ s t) ∧
    ∀ c, Allowed b s t c → travel a γ s t ≤ length (speed a) c

/-- Continuity in both endpoints with path parameter restricted to [0,1].
The clamping puts no joint regularity condition on the extrapolated rays. -/
def Joint (γ : Rays) : Prop :=
  Continuous (fun z : (ℝ × ℝ) × ℝ => γ z.1.1 z.1.2 (max 0 (min 1 z.2))) ∧
  Continuous (fun z : (ℝ × ℝ) × ℝ => deriv (γ z.1.1 z.1.2) (max 0 (min 1 z.2)))

/-- Pending external formula and change of incoming coordinates, lines 1571–1575.
The angular fiber has total mass 2π. The Riemannian area is a.n times dx.
The function f is arbitrary and may change sign. -/
def Santalo (b : ℝ) (a : Medium) (γ : Rays) (p : Boundary) : Prop :=
  ∀ f : Point → ℝ, Continuous f →
    box (period b) (fun s t =>
      length (fun x => f x * speed a x) (γ s t) * p s t) =
      2 * π * ∫ x in Metric.ball (0 : Point) b, f x * a.n x

/-- The individual travel time is differentiated only off the geometric
diagonal. The value of the density there is its continuous extension. -/
def Incoming (b : ℝ) (τ p : Boundary) : Prop :=
  Continuous (Function.uncurry p) ∧ (∀ s t, 0 ≤ p s t) ∧
  (∀ s t, point b s = point b t → p s t = 0) ∧
  ∀ s t, point b s ≠ point b t →
    DifferentiableAt ℝ (τ t) s ∧
    HasDerivAt (fun x => deriv (τ x) s) (p s t) t

abbrev area (b : ℝ) := (volume : Measure Point).restrict (Metric.ball 0 b)

/-- Paper 1565–1570. C. Compactness supplies the true L² representative. -/
theorem speed_mem (a : Medium) (b : ℝ) : MemLp (speed a) 2 (area b) := by
  letI : IsFiniteMeasure (area b) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h : Continuous (speed a) := a.cont.sqrt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Point) b).exists_bound_of_continuousOn
    h.continuousOn
  apply MemLp.of_bound h.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

def opticalL2 (a : Medium) (b : ℝ) : Lp ℝ 2 (area b) := (speed_mem a b).toLp _

/-- Paper 1574. C. Reversing the competitor preserves its optical length. -/
theorem reversal {b s t : ℝ} {c : ℝ → Point} (h : Allowed b s t c)
    (f : Point → ℝ) :
    Allowed b t s (fun u => c (1-u)) ∧ length f (fun u => c (1-u)) = length f c := by
  obtain ⟨hd, h₀, h₁, hc⟩ := h
  constructor
  · refine ⟨hd.comp (contDiff_const.sub contDiff_id), by simpa using h₁,
      by simpa using h₀, ?_⟩
    intro u hu
    exact hc _ ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  · have he (u : ℝ) : deriv (fun x => c (1-x)) u = -deriv c (1-u) := by
      have ha : HasDerivAt (fun x : ℝ => 1-x) (-1) u :=
        (hasDerivAt_id' u).const_sub 1
      have hb := ((hd.differentiable (by simp)) (1-u)).hasDerivAt.scomp u ha
      simpa [Function.comp_def] using hb.deriv
    unfold length
    simp_rw [he, norm_neg]
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun u => f (c u) * ‖deriv c u‖) 1)

/-- Paper 1583. C. Symmetry follows by minimizing over reversed curves. -/
theorem travel_symmetric {b : ℝ} {a : Medium} {γ : Rays}
    (h : Minimizing b a γ) (s t : ℝ) : travel a γ s t = travel a γ t s := by
  have hle (x y : ℝ) : travel a γ x y ≤ travel a γ y x := by
    obtain ⟨hok, he⟩ := reversal (h y x).1 (speed a)
    exact ((h x y).2 _ hok).trans_eq he
  exact le_antisymm (hle s t) (hle t s)

/-- Paper 1559 and 1582. C. The seam is identified at the level of endpoints. -/
theorem travel_seam {b : ℝ} {a : Medium} {γ : Rays} (hb : 0 < b)
    (h : Minimizing b a γ) (t : ℝ) : travel a γ (period b) t = travel a γ 0 t := by
  have hend : point b (period b) = point b 0 := by
    simp [point, period, mul_div_cancel_right₀ _ hb.ne', Real.cos_two_pi, Real.sin_two_pi]
  have he (c : ℝ → Point) : Allowed b (period b) t c ↔ Allowed b 0 t c := by
    unfold Allowed
    rw [hend]
  exact le_antisymm ((h _ _).2 _ ((he _).mpr (h 0 t).1))
    ((h _ _).2 _ ((he _).mp (h (period b) t).1))

/-- Paper 1574–1578. C. Continuity of the weighted line integral, including
coincident endpoints, follows from continuity of the parametrized paths. -/
theorem length_continuous {γ : Rays} (hj : Joint γ)
    {f : Point → ℝ} (hf : Continuous f) :
    Continuous (Function.uncurry fun s t => length f (γ s t)) := by
  let F := fun (z : ℝ × ℝ) (u : ℝ) =>
    f (γ z.1 z.2 (max 0 (min 1 u))) * ‖deriv (γ z.1 z.2) (max 0 (min 1 u))‖
  have hc : Continuous (Function.uncurry F) := (hf.comp hj.1).mul hj.2.norm
  have he : (Function.uncurry fun s t => length f (γ s t)) =
      (fun z : ℝ × ℝ => ∫ u in (0 : ℝ)..1, F z u) := by
    funext z
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
    simp only [F, min_eq_right hu.2, max_eq_right hu.1]
  rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 1

def probe (a d : Medium) (x : Point) := 1 - speed d x / speed a x

/-- Paper 1577–1580. C. Santaló is tested with 1−mℓ/mⱼ, giving a difference
of optical lengths on one and the same parameterized curve. -/
theorem length_sub (a d : Medium) {c : ℝ → Point} (hc : ContDiff ℝ 1 c) :
    length (fun x => probe a d x * speed a x) c =
      length (speed a) c - length (speed d) c := by
  have hi (n : Medium) : IntervalIntegrable
      (fun u => speed n (c u) * ‖deriv c u‖) volume 0 1 :=
    ((n.cont.sqrt.comp hc.continuous).mul (contDiff_one_iff_deriv.mp hc).2.norm).intervalIntegrable _ _
  unfold length
  rw [← intervalIntegral.integral_sub (hi a) (hi d)]
  apply intervalIntegral.integral_congr
  intro u _
  have h : 0 < speed a (c u) := Real.sqrt_pos.mpr (a.pos _)
  dsimp only
  rw [probe, sub_mul, one_mul, div_mul_cancel₀ _ h.ne', sub_mul]

/-- Paper 1580. C. The area factor nⱼ gives the real L² pairing on B_b. -/
theorem area_pairing (a d : Medium) (b : ℝ) :
    (∫ x in Metric.ball (0 : Point) b, probe a d x * a.n x) =
      inner ℝ (opticalL2 a b) (opticalL2 a b - opticalL2 d b) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(speed_mem a b).coeFn_toLp, (speed_mem d b).coeFn_toLp,
    Lp.coeFn_sub (opticalL2 a b) (opticalL2 d b)] with x ha hd hs
  have hm : 0 < speed a x := Real.sqrt_pos.mpr (a.pos _)
  have he : a.n x = speed a x ^ 2 := (Real.sq_sqrt (a.pos x).le).symm
  rw [Real.inner_apply, hs, Pi.sub_apply, opticalL2, opticalL2, ha, hd, probe, he]
  field_simp
  <;> ring

/-- Paper 1571–1581. C. One direction of the comparison is proved from
two independent minimum principles and a single-medium integral identity. -/
theorem one_way {b : ℝ} {a d : Medium} {γ η : Rays} {p : Boundary} (hb : 0 < b)
    (ha : Minimizing b a γ) (hd : Minimizing b d η)
    (hj : Joint γ) (hj' : Joint η)
    (hin : Incoming b (travel a γ) p) (hs : Santalo b a γ p) :
    2 * π * inner ℝ (opticalL2 a b) (opticalL2 a b - opticalL2 d b) ≤
      box (period b) (fun s t => gap a d γ η s t * p s t) := by
  have hp : Continuous (probe a d) :=
    continuous_const.sub (d.cont.sqrt.div a.cont.sqrt
      (fun x => (Real.sqrt_pos.mpr (a.pos x)).ne'))
  rw [← area_pairing, ← hs _ hp]
  have hc : Continuous (Function.uncurry (gap a d γ η)) :=
    (length_continuous hj a.cont.sqrt).sub (length_continuous hj' d.cont.sqrt)
  refine box_mono (L := period b) (by unfold period; positivity)
    ((length_continuous hj (hp.mul a.cont.sqrt)).mul hin.1) (hc.mul hin.1) ?_
  intro s _ t _
  rw [length_sub a d (ha s t).1.1]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left ((hd s t).2 _ (ha s t).1) _) (hin.2.1 s t)

/-- A consequence of a common Euclidean collar, including shifted copies
of the diagonal at the arc-length seam. -/
def FlatDiagonal (b : ℝ) (w : Boundary) : Prop :=
  ∀ s t, point b s = point b t → ∀ᶠ x in 𝓝 s, w x =ᶠ[𝓝 t] fun _ => 0

def tangent (w : Boundary) (s t : ℝ) := deriv (w s) t

/-- Paper 1571–1573 and 1582. C. Only the difference is differentiated
across the diagonal. No differentiability of a distance at the diagonal
is inferred from continuity. -/
theorem boundary_derivatives {b : ℝ} {τ σ p q : Boundary}
    (hp : Incoming b τ p) (hq : Incoming b σ q)
    (hz : FlatDiagonal b (fun s t => τ s t - σ s t)) :
    let w := fun s t => τ s t - σ s t
    (∀ s t, HasDerivAt (w s) (tangent w s t) t) ∧
      ∀ s t, HasDerivAt (fun x => tangent w x s) (p s t - q s t) t := by
  let w : Boundary := fun s t => τ s t - σ s t
  have hdiff (s t : ℝ) (hne : point b s ≠ point b t) :
      HasDerivAt (w t) (deriv (τ t) s - deriv (σ t) s) s :=
    (hp.2.2.2 s t hne).1.hasDerivAt.sub (hq.2.2.2 s t hne).1.hasDerivAt
  have hzero (s t : ℝ) (he : w s =ᶠ[𝓝 t] fun _ => 0) : HasDerivAt (w s) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he
  constructor
  · intro s t
    by_cases h : point b s = point b t
    · exact (hzero s t (hz s t h).self_of_nhds).differentiableAt.hasDerivAt
    · exact (hdiff t s (Ne.symm h)).differentiableAt.hasDerivAt
  · intro s t
    by_cases h : point b s = point b t
    · rw [hp.2.2.1 s t h, hq.2.2.1 s t h, sub_zero]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hz t s h.symm] with x hx
      exact (hzero x s hx).deriv
    · have hc : Continuous (point b) := by unfold point; fun_prop
      have he : ∀ᶠ x in 𝓝 t, point b s ≠ point b x :=
        (isOpen_ne_fun (f := fun _ : ℝ => point b s) continuous_const hc).mem_nhds h
      refine ((hp.2.2.2 s t h).2.sub (hq.2.2.2 s t h).2).congr_of_eventuallyEq ?_
      filter_upwards [he] with x hx
      exact (hdiff s x hx).deriv

/-- Paper 1561–1584. C application of the recalled rigidity estimate.
The two lengths, the signed incoming weights and the two L² factors
refer to exactly the same media. The coefficient is 2π, with no factor
from normalized arc length on the spatial boundary. -/
theorem optical_rigidity {b : ℝ} {a d : Medium} {γ η : Rays} {p q : Boundary}
    (hb : 1 < b)
    (ha : Minimizing b a γ) (hd : Minimizing b d η)
    (hj : Joint γ) (hj' : Joint η)
    (hp : Incoming b (travel a γ) p) (hq : Incoming b (travel d η) q)
    (hsa : Santalo b a γ p) (hsd : Santalo b d η q)
    (hz : FlatDiagonal b (gap a d γ η))
    (hcont : Continuous (Function.uncurry (tangent (gap a d γ η)))) :
    2 * π * ‖opticalL2 a b - opticalL2 d b‖ ^ 2 ≤
      periodSq (period b) (fun s t => deriv (fun x => gap a d γ η x t) s) := by
  have hb₀ := zero_lt_one.trans hb
  have hsym (s t : ℝ) : gap a d γ η s t = gap a d γ η t s := by
    unfold gap
    rw [travel_symmetric ha s t, travel_symmetric hd s t]
  have hseam : gap a d γ η (period b) = gap a d γ η 0 := by
    funext t
    unfold gap
    rw [travel_seam hb₀ ha, travel_seam hb₀ hd]
  have hw : Continuous (Function.uncurry (gap a d γ η)) :=
    (length_continuous hj a.cont.sqrt).sub (length_continuous hj' d.cont.sqrt)
  obtain ⟨hder, hmix⟩ := boundary_derivatives hp hq hz
  refine rigidity_from_lengths (opticalL2 a b) (opticalL2 d b)
    (L := period b) (by unfold period; positivity) hw hcont hp.1 hq.1 hsym hder hmix ?_
    (one_way hb₀ ha hd hj hj' hp hsa) ?_
  · intro s
    have he : gap a d γ η s (period b) = gap a d γ η s 0 := by
      rw [hsym s (period b), hseam, hsym 0 s]
    rw [he]
    unfold tangent
    rw [hseam]
  · have he : (fun s t => -gap a d γ η s t * q s t) =
        (fun s t => gap d a η γ s t * q s t) := by
      funext s t
      simp only [gap, neg_sub]
    rw [he]
    exact one_way hb₀ hd ha hj' hj hq hsd

#print axioms speed_mem
#print axioms reversal
#print axioms travel_symmetric
#print axioms travel_seam
#print axioms length_continuous
#print axioms length_sub
#print axioms area_pairing
#print axioms one_way
#print axioms boundary_derivatives
#print axioms optical_rigidity
end Helmholtz.Simple.OpticalComparison
end
