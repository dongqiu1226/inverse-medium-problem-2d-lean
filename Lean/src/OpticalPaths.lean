import RayAutomatic
import TravelPaths

/-!
Lemmas 5.3 and 5.5, optical paths and the metric variation.
Paper locations 1560–1584 and 1678–1684. Classification C.
The endpoint domain can have arbitrary radius. At radius 1/3 the infimum
is equal to the one used in Appendix B.2. No derivative of the
minimizing path is taken with respect to the medium parameter.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalVariation
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

abbrev Arc := ℝ → Plane
abbrev seg := Icc (0:ℝ) 1
abbrev disk (b : ℝ) := closedBall (0:Plane) b
abbrev spd (γ : Arc) (s : ℝ) := ‖derivWithin γ seg s‖

def Admissible (b : ℝ) (z z' : Plane) (γ : Arc) : Prop :=
  ContDiffOn ℝ 1 γ seg ∧ γ 0 = z ∧ γ 1 = z' ∧ MapsTo γ seg (disk b)

def length (m : Plane → ℝ) (γ : Arc) : ℝ :=
  ∫ s in (0:ℝ)..1, Real.sqrt (m (γ s)) * spd γ s

def distance (b : ℝ) (z z' : Plane) (m : Plane → ℝ) :=
  sInf {L : ℝ | ∃ γ : Arc, Admissible b z z' γ ∧ L = length m γ}

def pert (n f : Plane → ℝ) (t : ℝ) (x : Plane) := n x + t * f x

def gapRate (n f : Plane → ℝ) (usePert : Bool) (t : ℝ) (x : Plane) : ℝ :=
  f x / ((Real.sqrt (pert n f t x) + Real.sqrt (n x)) *
    Real.sqrt (if usePert then pert n f t x else n x))

def rate (n f : Plane → ℝ) (usePert : Bool) (γ : Arc) (t : ℝ) :=
  ∫ s in (0:ℝ)..1, gapRate n f usePert t (γ s)

def constantSpeed (m : Plane → ℝ) (γ : Arc) : Prop :=
  ∀ s ∈ seg, Real.sqrt (m (γ s)) * spd γ s = length m γ

theorem distance_disk (μ : Helmholtz.Concentration.MetricJet)
    (J : ℕ) (z z' : Plane) (t : ℝ) :
    distance (1/3) z z' (fun x => Helmholtz.Concentration.metricValue μ J x t) =
      Helmholtz.Concentration.diskDistance μ J z z' t := by
  unfold distance Helmholtz.Concentration.diskDistance
  congr 1
  ext L
  constructor
  · rintro ⟨γ,⟨h,h₀,h₁,hK⟩,he⟩
    exact ⟨γ,h,h₀,h₁,hK,he⟩
  · rintro ⟨γ,h,h₀,h₁,hK,he⟩
    exact ⟨γ,⟨h,h₀,h₁,hK⟩,he⟩

theorem competitor {b : ℝ} {z z' : Plane} {γ : Arc} (hg : Admissible b z z' γ)
    (m : Plane → ℝ) : distance b z z' m ≤ length m γ := by
  unfold distance
  refine csInf_le ⟨0,?_⟩ ⟨γ,hg,rfl⟩
  rintro L ⟨η,_,rfl⟩
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ =>
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

theorem length_integrable {b : ℝ} {z z' : Plane} {γ : Arc}
    (hg : Admissible b z z' γ) {m : Plane → ℝ} (hm : ContinuousOn m (disk b)) :
    IntervalIntegrable (fun s => Real.sqrt (m (γ s)) * spd γ s) volume 0 1 := by
  have hv : ContinuousOn (fun s => spd γ s) seg :=
    (hg.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (hm.comp hg.1.continuousOn hg.2.2.2).sqrt.mul hv

theorem gap_identity {n f : Plane → ℝ} {t : ℝ} {x : Plane}
    (hn : 0 < n x) (ht : 0 < pert n f t x) (v : ℝ) (σ : Bool) :
    Real.sqrt (pert n f t x) * v - Real.sqrt (n x) * v =
      t * (Real.sqrt (if σ then pert n f t x else n x) * v) * gapRate n f σ t x := by
  have h := Real.sqrt_pos.mpr hn
  have h' := Real.sqrt_pos.mpr ht
  have hsum := add_pos h' h
  have hd : Real.sqrt (pert n f t x)^2 - Real.sqrt (n x)^2 = t * f x := by
    rw [Real.sq_sqrt ht.le,Real.sq_sqrt hn.le,pert]
    ring
  have hp : 0 < Real.sqrt (if σ then pert n f t x else n x) := by
    split <;> assumption
  unfold gapRate
  field_simp [hsum.ne',hp.ne']
  linear_combination v * hd

theorem length_change {b : ℝ} {z z' : Plane} {γ : Arc}
    (hg : Admissible b z z' γ) {n f : Plane → ℝ}
    (hc : ContinuousOn n (disk b)) (hf : ContinuousOn f (disk b)) {t : ℝ}
    (hn : ∀ x ∈ disk b, 0 < n x) (ht : ∀ x ∈ disk b, 0 < pert n f t x)
    (σ : Bool) (hs : constantSpeed (if σ then pert n f t else n) γ) :
    length (pert n f t) γ - length n γ =
      t * length (if σ then pert n f t else n) γ * rate n f σ γ t := by
  have hc' : ContinuousOn (pert n f t) (disk b) := hc.add (continuousOn_const.mul hf)
  unfold rate
  rw [← intervalIntegral.integral_const_mul]
  change (∫ s in (0:ℝ)..1, Real.sqrt (pert n f t (γ s)) * spd γ s) -
    (∫ s in (0:ℝ)..1, Real.sqrt (n (γ s)) * spd γ s) = _
  rw [← intervalIntegral.integral_sub (length_integrable hg hc') (length_integrable hg hc)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro s hs'
  have hx := hg.2.2.2 hs'
  have hs'' : Real.sqrt (if σ then pert n f t (γ s) else n (γ s)) * spd γ s =
      length (if σ then pert n f t else n) γ := by
    cases σ <;> exact hs s hs'
  exact (gap_identity (hn _ hx) (ht _ hx) (spd γ s) σ).trans (by rw [hs''])

#print axioms distance_disk
#print axioms competitor
#print axioms length_integrable
#print axioms gap_identity
#print axioms length_change
end Helmholtz.Simple.OpticalVariation
end
