import GeCriticalTouch

/-!
Lemma 5.6, lines 1735–1742. Classification C.
A heading is the initial unit vector of the interior ray.
The two directions are compared before using the geometric
uniqueness of the extended ray through the two interior points.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Critical
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Rigidity Helmholtz.Paper.WKB
open scoped Topology ContDiff Real

abbrev Directions := Plane → ℝ → Plane

def Heading (F : Optics) (b R : ℝ) (n : Index) (V : Directions) :=
  CollarMedium b n ∧ ∀ x ∈ ball (0:Plane) R,
    F.travel x = flight b n x ∧ Differentiable ℝ (F.travel x) ∧
    Differentiable ℝ (V x) ∧ ∀ s, Reaches b R s (V x s) ∧
      Segment b n x s (V x s) ∧ F.cosine x s = |normalPart b s (V x s)|

def scaled (F : Optics) (q : PairX) (s : ℝ) := F.phase q s/gapRadius q

variable {F : Optics} {b R s : ℝ} {n : Index} {V : Directions} {q : PairX} {x : Plane}

theorem Heading.time (h : Heading F b R n V)
    (hr : 1 < R) (hb : R < b) (hx : x ∈ ball (0:Plane) R) (s : ℝ) :
    HasDerivAt (F.travel x) (-inner ℝ (V x s) (arcTangent b s)) s := by
  obtain ⟨he,hf,_,hv⟩ := h.2 x hx
  rw [he] at hf ⊢
  have hx' : x ∈ disk b := by
    rw [mem_ball_zero_iff] at hx
    exact mem_closedBall_zero_iff.mpr (hx.trans hb).le
  exact touch (hr.trans hb) h.1 hx' (hv s).1.1 (hv s).2.1 (hf s)

theorem Heading.rate (h : Heading F b R n V)
    (hr : 1 < R) (hb : R < b) (hq : Distinct R q) (s : ℝ) :
    HasDerivAt (scaled F q)
      ((inner ℝ (V q.2 s) (arcTangent b s) -
        inner ℝ (V q.1 s) (arcTangent b s))/gapRadius q) s := by
  rw [show inner ℝ (V q.2 s) (arcTangent b s) - inner ℝ (V q.1 s) (arcTangent b s) =
    -inner ℝ (V q.1 s) (arcTangent b s) - -inner ℝ (V q.2 s) (arcTangent b s) by ring]
  exact ((h.time hr hb hq.1 s).sub (h.time hr hb hq.2.1 s)).div_const _

theorem Heading.critical (h : Heading F b R n V)
    (hr : 1 < R) (hb : R < b) (hq : Distinct R q) (s : ℝ) :
    deriv (scaled F q) s = 0 ↔ V q.1 s = V q.2 s := by
  rw [(h.rate hr hb hq s).deriv,div_eq_zero_iff,or_iff_left hq.gap.ne',sub_eq_zero]
  exact ⟨fun he ↦ ((h.2 q.1 hq.1).2.2.2 s).1.rigid
    ((h.2 q.2 hq.2.1).2.2.2 s).1 hr hb he.symm,fun he ↦ by rw [he]⟩

theorem Heading.cosine (h : Heading F b R n V)
    (hr : 1 < R) (hb : R < b) (hx : x ∈ ball (0:Plane) R) (s : ℝ) :
    F.cosine x s = normalPart b s (V x s) ∧ F.cosine x s ∈ Icc (angleFloor b R) 1 := by
  obtain ⟨hv,_,hc⟩ := (h.2 x hx).2.2.2 s
  have he := hv.bound hr hb
  rw [hc,abs_of_pos ((angleFloor_pos hr hb).trans_le he.1)]
  exact ⟨rfl,he⟩

#print axioms Heading.time
#print axioms Heading.rate
#print axioms Heading.critical
#print axioms Heading.cosine
end Helmholtz.Paper.Stationary.Critical
end
