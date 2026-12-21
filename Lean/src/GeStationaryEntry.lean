import GeStationaryDatum

/-!
Lemma 5.7, lines 1739–1743 and 1905–1909. Classification C.
Start with the entry direction in the physical plane. The two
orientations are indexed by the position of the second point on
the forward or the backward part of the same oriented ray.
The incoming normal is not replaced by its tangential coordinate.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Paper.WKB (quarter frame_squares)
open Helmholtz.Concentration (direction)

def entryVector (n : Medium) (u : Rays) (q : PairY) :=
  derivWithin (fun t ↦ (u n q t).1) (Ici (0:ℝ)) 0

def radial (b : ℝ) (q : PairY) := direction (q.1/b)

def EntranceLaw (n : Medium) (b : ℝ) (u : Rays) : Prop :=
  ∀ᵐ q ∂incomingMeasure b, ‖entryVector n u q‖ = 1 ∧
    inner ℝ (entryVector n u q) (quarter (radial b q)) = q.2

def Oriented (F : Optics) (n : Medium) (b : ℝ) (u : Rays) (τ : ExitTimes)
    (Q : Entry) (P : Center) : Prop :=
  (∀ᵐ x ∂area, ∀ᵐ θ ∂circle, F.cosine x (Q x θ).1 =
    |inner ℝ (entryVector n u (Q x θ)) (radial b (Q x θ))|) ∧
  ∀ᵐ x ∂area, ∀ e : Bool, ∀ᵐ θ ∂circle,
    ∀ᵐ t ∂(volume.restrict (Ioc 0 (duration n τ Q P x θ e))),
      let y := point n u Q P x θ e t
      y ∈ D → F.endpoint (x,y) e = (Q x θ).1

theorem radial_unit (b : ℝ) (q : PairY) : ‖radial b q‖ = 1 := by
  have hh : ‖radial b q‖^2 = 1 := by
    rw [WKB.coord_norm]
    simpa [radial,direction,add_comm] using Real.sin_sq_add_cos_sq (q.1/b)
  nlinarith [norm_nonneg (radial b q)]

variable {F : Optics} {n : Medium} {u : Rays} {τ : ExitTimes}
  {Q : Entry} {P : Center} {b c : ℝ}

def Matches (F : Optics) (c : ℝ) (n : Medium) (u : Rays) (τ : ExitTimes)
    (Q : Entry) (P : Center) :=
  ∀ᵐ x ∂area, ∀ e : Bool, ∀ᵐ θ ∂circle,
    ∀ᵐ t ∂(volume.restrict (Ioc 0 (duration n τ Q P x θ e))),
      let y := point n u Q P x θ e t
      y ∈ D → density F c e (x,y) = weight c (Q x θ)

theorem entry_weight (h : EntranceLaw n b u) (hq : PullbackNull b Q)
    (ho : Oriented F n b u τ Q P) (c : ℝ) : Matches F c n u τ Q P := by
  filter_upwards [hq _ h,ho.1,ho.2] with x hx hμ hx'
  intro e
  filter_upwards [hx,hμ,hx' e] with θ hθ he hθ'
  filter_upwards [hθ'] with t ht
  dsimp only
  intro hy
  have hh := frame_squares (entryVector n u (Q x θ)) (radial b (Q x θ))
  rw [radial_unit,hθ.1,hθ.2] at hh
  unfold density weight Optics.mu
  rw [ht hy,he,sq_abs]
  exact congrArg (capWeight c) (by linarith)

#print axioms radial_unit
#print axioms entry_weight
end Helmholtz.Paper.Stationary.Polar
end
