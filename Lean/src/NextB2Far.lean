import NextB2MetricLine
import GeRigidBoundaryPair

/-! The large-error range needs no interpolation of metrics.
Use the uniform launch momentum at each noncoincident pair.
At coincidences both media are Euclidean on the same collar. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Rigidity (entryRate exitRate difference time)
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 2700000

variable {s : Survey} {a b : Medium} {R H M C A D : ℝ} {X : Cylinder}

theorem momentum_gap (da : SmoothDisk a R) (db : SmoothDisk b R) (hr : s.b < R)
    (x y : ℝ) : |entryRate (Rigidity.difference s.b a.n b.n) x y| ≤ 2 := by
  have hb := s.hd.trans s.hb
  by_cases he : boundaryPoint s.b x = boundaryPoint s.b y
  · have h := (Rigidity.collar_near hb (collar a _) he).trans
      (Rigidity.collar_near hb (collar b _) he).symm
    have h₀ : (fun r => Rigidity.difference s.b a.n b.n r y) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [((continuous_id.prodMk continuous_const :
        Continuous (fun r : ℝ => (r,y))).tendsto x).eventually h] with r hu
      exact sub_eq_zero.mpr hu
    rw [entryRate,h₀.deriv_eq]
    simp
  rw [Rigidity.entry_difference (da.away hb hr) (db.away hb hr) he]
  have ha : -1 < -entryRate (time s.b a.n) x y ∧ -entryRate (time s.b a.n) x y < 1 :=
    (da.incident hb hr he).1
  have hd : -1 < -entryRate (time s.b b.n) x y ∧ -entryRate (time s.b b.n) x y < 1 :=
    (db.incident hb hr he).1
  rw [abs_le]
  constructor <;> linarith

def farPrice (s : Survey) (H : ℝ) := 2*max (Real.sqrt H*(2*s.b)) 2

theorem far_gap (da : SmoothDisk a R) (db : SmoothDisk b R) (hr : s.b < R)
    (ha : ∀ x, a.n x ≤ H) (hb : ∀ x, b.n x ≤ H) :
    firstRegular (timeGap s a b + timeGap s a b) ∧
    ∀ j : PartE, ∀ x y, |j.op (timeGap s a b + timeGap s a b) x y| ≤ farPrice s H := by
  have h := s.hd.trans s.hb
  have hd : ContDiff ℝ 1 (Function.uncurry (timeGap s a b)) :=
    (Rigidity.difference_regular h (collar a _) (collar b _) (da.away h hr)
      (db.away h hr)).of_le (by norm_num)
  have hf : firstRegular (timeGap s a b) := smooth_first hd
  have hu (j : PartE) (x y : ℝ) :
      |j.op (timeGap s a b) x y| ≤ max (Real.sqrt H*(2*s.b)) 2 := by
    cases j
    · exact (Rigidity.gap_bound h (collar a _) (collar b _) (fun z _ => ha z)
        (fun z _ => hb z) x y).trans (le_max_left _ _)
    · exact (momentum_gap da db hr x y).trans (le_max_right _ _)
    change |exitRate (Rigidity.difference s.b a.n b.n) x y| ≤ _
    rw [Rigidity.exit_entry]
    exact (momentum_gap da db hr y x).trans (le_max_right _ _)
  refine ⟨smooth_first (hd.add hd),?_⟩
  intro j x y
  have he : j.op (timeGap s a b + timeGap s a b) x y =
      j.op (timeGap s a b) x y + j.op (timeGap s a b) x y := by
    cases j
    · rfl
    · exact deriv_add (hf.2.2.2.1 x y) (hf.2.2.2.1 x y)
    exact deriv_add (hf.2.2.2.2 x y) (hf.2.2.2.2 x y)
  rw [he,farPrice,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hu _ _ _) (hu _ _ _))

theorem sample_bound (hx : Bounded X M) (p : Scales.Prior (perturbE a b) D)
    (j : PartE) (x y : ℝ) :
    |j.op (sample X (perturbE a b)) x y| ≤ M*D+D*M^2 := by
  have hf : ContDiff ℝ 1 (perturbE a b) := p.smooth.of_le (by norm_num)
  have hm := zero_le_one.trans hx.one
  rw [sample_shape X hf j (x,y),← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=M*D+D*M^2) ?_).trans (by simp)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  have ht : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
  let r := leg X j ((x,y),t)
  have h₀ : ‖perturbE a b r.x‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero] using p.bounded 0 (by decide) r.x
  have h₁ : ‖fderiv ℝ (perturbE a b) r.x‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_one] using p.bounded 1 (by decide) r.x
  have hw : ‖r.w‖ ≤ M := by rw [Real.norm_eq_abs]; exact hx.weight _ _ ht j
  refine (norm_add_le (r.w*perturbE a b r.x) (fderiv ℝ (perturbE a b) r.x r.z)).trans ?_
  rw [norm_mul]
  exact add_le_add (mul_le_mul hw h₀ (norm_nonneg _) hm)
    (((fderiv ℝ (perturbE a b) r.x).le_opNorm r.z).trans
      (mul_le_mul h₁ (hx.size j _ ht) (norm_nonneg _) p.nonneg))

def distant (da : SmoothDisk a R) (db : SmoothDisk b R) (hr : s.b < R)
    (ha : ∀ x, a.n x ≤ H) (hb : ∀ x, b.n x ≤ H)
    (e : EndpointE s A) (he : ∀ᵐ q ∂incomingMeasure s.b, Hits s.b a q (e.pt q))
    (hx : Bounded (actual da hr) M) (p : Scales.Prior (perturbE a b) D)
    (hc : M*D+D*M^2 ≤ C) (ht : farPrice s H ≤ C) : DistantE s a b A C e where
  J := sample (actual da hr) (perturbE a b)
  regular := sample_reg _ (p.smooth.of_le (by norm_num))
  periodic := actual_period da hr b
  row := ((ae_window s.b).and he).mono fun q hq => actual_row da hr b hq.1 hq.2
  smooth := (far_gap da db hr ha hb).1
  control j x y := ⟨(sample_bound hx p j x y).trans hc,
    ((far_gap da db hr ha hb).2 j x y).trans ht⟩

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
