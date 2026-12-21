import HourEIncoming

/-! main.tex 1940–1948. Compare the optical density and the two
endpoint derivatives on the same parameter interval. The displacement
of a ray costs a C¹ difference, that of an endpoint derivative costs a
C² difference. A scalar parameter mean value estimate avoids any need
to differentiate an L² equivalence class. -/

noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open MeasureTheory Set Filter
open scoped Real
set_option maxHeartbeats 1800000

variable {s : Survey} {A C B U V L M X : ℝ} {S : Set Medium} {a b : Medium}

def perturbE (a b : Medium) (x : Plane) := a.n x - b.n x

structure InterpolatedE (f : Plane → ℝ) (U V : ℝ) : Prop where
  pos : 0 ≤ U
  pos' : 0 ≤ V
  zero : ∀ x, |f x| ≤ U
  first : ∀ x, ‖fderiv ℝ f x‖ ≤ U
  change : ∀ x y, |f x-f y| ≤ V*‖x-y‖
  change' : ∀ x y, ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ V*‖x-y‖

/-- The three entries are a point, the coefficient of f, and the
coefficient of df. For the undifferentiated integral the last entry
is zero. For endpoint derivatives it is the density times the
derivative of the point. -/
structure JetRowE where
  x : Plane
  w : ℝ
  z : Plane

def JetRowE.apply (p : JetRowE) (f : Plane → ℝ) := p.w*f p.x + fderiv ℝ f p.x p.z

structure RowDriftE (C U V : ℝ) (p q : JetRowE) : Prop where
  w : |q.w| ≤ C
  z : ‖q.z‖ ≤ C
  dx : ‖p.x-q.x‖ ≤ C*U
  dw : |p.w-q.w| ≤ C*V
  dz : ‖p.z-q.z‖ ≤ C*V

def driftCostE (C : ℝ) := 2*(C+C^2)

theorem jetRowE_change {p q : JetRowE} {f : Plane → ℝ} (hc : 0 ≤ C)
    (hf : InterpolatedE f U V) (h : RowDriftE C U V p q) :
    |p.apply f - q.apply f| ≤ driftCostE C*(U*V) := by
  have hu := hf.pos
  have hv := hf.pos'
  have hw : |(p.w-q.w)*f p.x| ≤ (C*V)*U := by
    rw [abs_mul]
    exact mul_le_mul h.dw (hf.zero _) (abs_nonneg _) (by positivity)
  have hd : |q.w*(f p.x-f q.x)| ≤ C*(V*(C*U)) := by
    rw [abs_mul]
    exact mul_le_mul h.w ((hf.change _ _).trans
      (mul_le_mul_of_nonneg_left h.dx hv)) (abs_nonneg _) hc
  have hz : |fderiv ℝ f p.x (p.z-q.z)| ≤ U*(C*V) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f p.x).le_opNorm _).trans
      (mul_le_mul (hf.first _) h.dz (norm_nonneg _) hu)
  have hx : |(fderiv ℝ f p.x-fderiv ℝ f q.x) q.z| ≤ V*(C*U)*C := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f p.x-fderiv ℝ f q.x).le_opNorm _).trans
      (mul_le_mul ((hf.change' _ _).trans (mul_le_mul_of_nonneg_left h.dx hv))
        h.z (norm_nonneg _) (by positivity))
  rw [map_sub] at hz
  rw [ContinuousLinearMap.sub_apply] at hx
  unfold JetRowE.apply driftCostE
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hw).1,(abs_le.mp hw).2,
    (abs_le.mp hd).1,(abs_le.mp hd).2,(abs_le.mp hz).1,(abs_le.mp hz).2,
    (abs_le.mp hx).1,(abs_le.mp hx).2]

inductive PartE | value | left | right

def PartE.op : PartE → Phase → Phase
  | .value => id
  | .left => tangent
  | .right => second

theorem firstE_sub {w v : Phase} (hw : firstRegular w) (hv : firstRegular v) :
    firstRegular (w-v) ∧ ∀ j : PartE, j.op (w-v) = j.op w - j.op v := by
  have h₁ : tangent (w-v) = tangent w - tangent v := by
    funext x y
    exact deriv_sub (hw.2.2.2.1 x y) (hv.2.2.2.1 x y)
  have h₂ : second (w-v) = second w - second v := by
    funext x y
    exact deriv_sub (hw.2.2.2.2 x y) (hv.2.2.2.2 x y)
  constructor
  · exact ⟨hw.1.sub hv.1, h₁.symm ▸ (show Joint (tangent w - tangent v)
      from hw.2.1.sub hv.2.1), h₂.symm ▸ (show Joint (second w - second v)
      from hw.2.2.1.sub hv.2.2.1), fun x y => (hw.2.2.2.1 x y).sub (hv.2.2.2.1 x y),
      fun x y => (hw.2.2.2.2 x y).sub (hv.2.2.2.2 x y)⟩
  intro j
  cases j
  · rfl
  · exact h₁
  · exact h₂

theorem squareE_of_bound {w : Phase} (hl : 0 ≤ L) (hw : Joint w)
    (h : ∀ x y, |w x y| ≤ M) : energy L w ≤ L^2*M^2 := by
  rw [← box_const]
  refine Helmholtz.Simple.PhaseLift.box_mono (joint_sq hw) continuous_const hl ?_
  intro x _ y _
  simpa [sqP] using pow_le_pow_left₀ (abs_nonneg _) (h x y) 2

theorem sobE_of_bound {w : Phase} (hl : 0 ≤ L) (hm : 0 ≤ M) (hw : firstRegular w)
    (h : ∀ j : PartE, ∀ x y, |j.op w x y| ≤ M) :
    sobOne L w ≤ 2*L*M := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [squareE_of_bound hl hw.1 (h .value),
    squareE_of_bound hl hw.2.1 (h .left),squareE_of_bound hl hw.2.2.1 (h .right),
    mul_nonneg (sq_nonneg L) (sq_nonneg M)]

/-- For the homotopy n(u)=a+u(b-a), W(u) is twice the drop in travel
time. The geometric first variation identifies its parameter derivative
with the weighted ray integral J(u), including its two endpoint jets. -/
structure RayPathE (s : Survey) (a b : Medium) (A C U V : ℝ) (e : EndpointE s A) where
  W : ℝ → Phase
  J : ℝ → Phase
  row : ℝ → PartE → EndsE → ℝ → JetRowE
  start : W 0 = 0
  finish : W 1 = timeGap s a b + timeGap s a b
  regularW : firstRegular (W 1)
  regularJ : firstRegular (J 0)
  periodic : periodic2 (J 0) (period s.b)
  actual : ∀ᵐ q ∂incomingMeasure s.b, travelRowE s a b q = J 0 (e.pt q).1 (e.pt q).2
  variation : ∀ u ∈ Icc (0:ℝ) 1, ∀ j : PartE, ∀ x y,
    HasDerivWithinAt (fun t => j.op (W t) x y) (j.op (J u) x y) (Icc 0 1) u
  continuous : ∀ u ∈ Icc (0:ℝ) 1, ∀ j z,
    ContinuousOn (fun t => (row u j z t).apply (perturbE a b)) (Icc 0 1)
  density : ∀ u ∈ Icc (0:ℝ) 1, ∀ j : PartE, ∀ z : EndsE,
    j.op (J u) z.1 z.2 = ∫ t in (0:ℝ)..1, (row u j z t).apply (perturbE a b)
  drift : ∀ u ∈ Icc (0:ℝ) 1, ∀ j z, ∀ t ∈ Icc (0:ℝ) 1,
    RowDriftE C U V (row 0 j z t) (row u j z t)

variable {e : EndpointE s A}

theorem RayPathE.integrated (p : RayPathE s a b A C U V e)
    (hc : 0 ≤ C) (hf : InterpolatedE (perturbE a b) U V)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (j : PartE) (x y : ℝ) :
    |j.op (p.J 0) x y - j.op (p.J u) x y| ≤ driftCostE C*(U*V) := by
  have h₀ := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have hi (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (fun t => (p.row r j (x,y) t).apply (perturbE a b)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact p.continuous r hr j (x,y))
  have hstart := p.density 0 h₀ j (x,y)
  have hend := p.density u hu j (x,y)
  dsimp only at hstart hend
  rw [hstart,hend,
    ← intervalIntegral.integral_sub (hi 0 h₀) (hi u hu)]
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=driftCostE C*(U*V)) ?_).trans (by simp)
  intro t ht
  rw [Real.norm_eq_abs]
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  exact jetRowE_change hc hf (p.drift u hu j (x,y) t (Ioc_subset_Icc_self ht))

theorem RayPathE.remainder (p : RayPathE s a b A C U V e)
    (hc : 0 ≤ C) (hf : InterpolatedE (perturbE a b) U V)
    (j : PartE) (x y : ℝ) :
    |j.op (p.J 0) x y - j.op (p.W 1) x y| ≤ driftCostE C*(U*V) := by
  let F := fun t => t*j.op (p.J 0) x y - j.op (p.W t) x y
  have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt F (j.op (p.J 0) x y-j.op (p.J u) x y) (Icc 0 1) u := by
    have ht := ((hasDerivAt_id' u).mul_const (j.op (p.J 0) x y)).hasDerivWithinAt
      (s:=Icc (0:ℝ) 1)
    rw [one_mul] at ht
    exact ht.sub (p.variation u hu j x y)
  have h₀ : j.op (p.W 0) x y = 0 := by
    rw [p.start]
    cases j <;> simp [PartE.op,tangent,second]
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun u hu => by rw [Real.norm_eq_abs]; exact p.integrated hc hf hu j x y)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [F,h₀,Real.norm_eq_abs] using hh

def variationCostE (s : Survey) (C B : ℝ) := 2*period s.b*driftCostE C*B

theorem RayPathE.recover (p : RayPathE s a b A C U V e)
    (hs : s.Valid S) (ha : a ∈ S) (hc : 0 ≤ C)
    (hf : InterpolatedE (perturbE a b) U V)
    (hprod : U*V ≤ B*energyError a b^((7:ℝ)/6)) :
    ∃ g : Phase, firstRegular g ∧ periodic2 g (period s.b) ∧
      datum s a b = e.read (phaseMix (timeGap s a b) g) ∧
      sobOne (period s.b) g ≤ variationCostE s C B*energyError a b^((7:ℝ)/6) := by
  have hL := survey_periodE s
  have hC : 0 ≤ driftCostE C := by unfold driftCostE; positivity
  obtain ⟨hsub,hj⟩ := firstE_sub p.regularJ p.regularW
  refine ⟨p.J 0-p.W 1,hsub,?_,?_,?_⟩
  · have ht := time_period s a b
    rw [p.finish]
    constructor
    · intro y x
      simp only [Pi.sub_apply,Pi.add_apply,p.periodic.1 y x,ht.1 y x]
    · intro x y
      simp only [Pi.sub_apply,Pi.add_apply,p.periodic.2 x y,ht.2 x y]
  · rw [phaseMix,← p.finish,show p.W 1 + (p.J 0-p.W 1) = p.J 0 by abel]
    exact e.identify hs ha p.regularJ.1 p.actual
  · have hu := hf.pos
    have hv := hf.pos'
    refine (sobE_of_bound hL.le (show 0 ≤ driftCostE C*(U*V) by positivity) hsub ?_).trans ?_
    · intro j x y
      rw [hj,Pi.sub_apply,Pi.sub_apply]
      exact p.remainder hc hf j x y
    · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hC)
        (show 0 ≤ 2*period s.b by positivity)).trans_eq ?_
      unfold variationCostE
      ring

end Helmholtz.Simple.Upper
end
