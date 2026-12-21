import NextB2Far

/-! Assemble the geometric perturbation into a ray path. The input
estimates refer to changes in the position, scalar density and
their first derivatives, before multiplying by the contrast. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Upper.Incoming.Boundary
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 3300000

variable {s : Survey} {a b : Medium} {M C U V R A H D : ℝ}

def firstJet (f : Plane → ℝ) := max (Scales.jetNorm f 0) (Scales.jetNorm f 1)
def secondJet (f : Plane → ℝ) := max (firstJet f) (Scales.jetNorm f 2)

theorem jet_sizes (p : Scales.Prior (perturbE a b) D) (hx : energyError a b ≤ 1)
    (hc : Scales.cost D ≤ C) :
    firstJet (perturbE a b) ≤ firstPriceE C (energyError a b) ∧
    secondJet (perturbE a b) ≤ secondPriceE C (energyError a b) := by
  let f := perturbE a b
  have hf := Scales.at_error p hx hc
  have h₁ : firstJet f ≤ firstPriceE C (energyError a b) := by
    refine max_le (Scales.jetNorm_le ?_) (Scales.jetNorm_le ?_)
    · intro x
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      exact hf.zero x
    intro x
    rw [norm_iteratedFDeriv_one]
    exact hf.first x
  have h₂ : firstPriceE C (energyError a b) ≤ secondPriceE C (energyError a b) := by
    have hp : 0 ≤ energyError a b := norm_nonneg _
    apply mul_le_mul_of_nonneg_left _ ((Scales.cost_pos p.nonneg).le.trans hc)
    rcases hp.eq_or_lt with hz|hz
    · rw [← hz,Real.zero_rpow (by norm_num : (2:ℝ)/3 ≠ 0),
        Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_ge hz hx (by norm_num)
  refine ⟨h₁,max_le (h₁.trans h₂) ?_⟩
  let t := energyError a b^((1:ℝ)/6)
  have hp : 0 ≤ energyError a b := norm_nonneg _
  have ht : 0 ≤ t := Real.rpow_nonneg hp _
  have he : energyError a b = t^6 := by
    unfold t
    rw [← Real.rpow_mul_natCast hp]
    norm_num
  refine (Scales.close_scale p ht he).2.2.trans ?_
  unfold secondPriceE t
  rw [← Real.rpow_mul_natCast hp]
  norm_num
  exact mul_le_mul_of_nonneg_right hc (by positivity)

def Stable (p : Segment s a b R) (M : ℝ) :=
  ∀ u ∈ Icc (0:ℝ) 1, Shift (p.track 0) (p.track u) M
    (firstJet (perturbE a b)) (secondJet (perturbE a b))

theorem Segment.track_zero (p : Segment s a b R) (da : SmoothDisk a R) (hr : s.b < R) :
    p.track 0 = actual da hr := by
  have hh (n : Medium) (hn : n = a) (d : SmoothDisk n R) :
      actual d hr = actual da hr := by subst n; rfl
  exact hh _ p.start _

def close (da : SmoothDisk a R) (hr : s.b < R)
    (e : EndpointE s A) (he : ∀ᵐ q ∂incomingMeasure s.b, Hits s.b a q (e.pt q))
    (p : Segment s a b R) (hp : Stable p M) (hf : ContDiff ℝ 1 (perturbE a b))
    (hu : firstJet (perturbE a b) ≤ U) (hv : secondJet (perturbE a b) ≤ V)
    (h₁ : 0 ≤ U) (h₂ : 0 ≤ V) (hc : 2*M^2 ≤ C) :
    RayPathE s a b A C U V e where
  W := primitive p.field
  J := slice p.field
  row u j z t := leg (p.track u) j (z,t)
  start := by
    funext x y
    simp [primitive,timeRow,integral_Icc_eq_integral_Ioc]
  finish := p.finish hf
  regularW := smooth_first (time_regular (p.regular hf) 1)
  regularJ := sample_reg (p.track 0) hf
  periodic := by rw [p.read,p.track_zero da hr]; exact actual_period da hr b
  actual := by
    rw [p.read,p.track_zero da hr]
    exact ((ae_window s.b).and he).mono fun q hq => actual_row da hr b hq.1 hq.2
  variation u ht := primitive_derivative (p.regular hf) ht
  continuous u _ j z := (leg_cont (p.track u) hf j z).continuousOn
  density u _ j z := sample_shape (p.track u) hf j z
  drift u ht j z t ht' := by
    have h := hp u ht
    have hm := zero_le_one.trans h.left.one
    have hh : Shift (p.track 0) (p.track u) M U V :=
      ⟨h.left,h.right,
       fun _ _ h' => (h.move _ _ h').trans (mul_le_mul_of_nonneg_left hu hm),
       fun _ _ h' i => (h.weight _ _ h' i).trans (mul_le_mul_of_nonneg_left hv hm),
       fun _ _ h' i hi => (h.position _ _ h' i hi).trans (mul_le_mul_of_nonneg_left hv hm)⟩
    exact hh.rows h₁ h₂ hc j z t ht'

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
