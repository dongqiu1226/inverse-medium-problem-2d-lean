import NextA3Localization
import NextA1Duration
import ScNoLoop

/-! The input Gram estimate needs its own no-return interval. Choose
it at the reference coefficient before any smoothing trajectories are
selected. A witness in the true support gives a nonzero momentum even
if the centre of a phase partition cell was initially arbitrary. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.P1S4Actual (near Pure)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Regular (Cutoffs)
open Helmholtz.ShortSymbol (Symbol)

def inputTime (l u J d : ℝ) :=
  Early.duration l u J (lower d/2) (2*d⁻¹) (d/(d⁻¹)^2/2) / (2*π)

def zone (ρ d : ℝ) : Set Phase :=
  Metric.closedBall 0 ρ ×ˢ (Metric.closedBall 0 d⁻¹ ∩ {ξ : Plane | lower d ≤ ‖ξ‖})

structure Ready (ρ T l u J : ℝ) (w : Fn) (d s ε : ℝ) : Prop where
  floor : 0 < l
  cap : 0 < u
  grad : 0 < J
  avoids : ∀ x ∈ zone ρ d, ∀ m, C1Close m w ε → ContDiff ℝ 1 m →
    ∀ z : Ray, actual m z → dist (z 0) x ≤ 4*s →
    ∀ t : ℝ, π*inputTime l u J d ≤ |t| → |t| ≤ T → 4*s < dist (z t) x

variable {w f : Fn} {Z : Set Phase} {ρ τ T d γ s ε c C l u J : ℝ}
    {b e e' : Symbol} {p q : Phase} {χ : ℝ → ℝ}

theorem input_positive (hl : 0 < l) (hu : 0 < u) (hJ : 0 < J) (hd : 0 < d) :
    0 < inputTime l u J d := by
  exact div_pos (Early.duration_pos hl hu hJ (half_pos (lower_pos hd)) (by positivity)
    (by positivity)) (by positivity)

theorem ready (hf : CompleteFlow w) (hd : ContDiff ℝ 1 w) (hb : Bounds w C)
    (hflat : flatOutside w ρ) (hc : 0 < c)
    (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive w f c x)
    (H : Window w f Z ρ τ T d γ s) (hl : 0 < l) (hu : 0 < u) (hJ : 0 < J) :
    ∃ q ε : ℝ, 0 < q ∧ q ≤ s ∧ 0 < ε ∧ ε ≤ d ∧ ε ≤ 1 ∧ Ready ρ T l u J w d q ε := by
  have hk : IsCompact (zone ρ d) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm))
  have hx (z : Phase) (hz : z ∈ zone ρ d) : ‖z.1‖ ≤ ρ := by
    simpa [Metric.mem_closedBall] using hz.1
  have he (z : Phase) (hz : z ∈ zone ρ d) : 0 < sampledEnergy w z := by
    have hp : 0 < ‖z.2‖ := (lower_pos H.radius).trans_le hz.2.2
    exact div_pos (pow_pos hp _) (hb.pos _)
  obtain ⟨r,hr,hm⟩ := uniform_no_loop hf (hd.differentiable one_ne_zero) hb hflat hk hx he
    hc hv (mul_pos Real.pi_pos (input_positive hl hu hJ H.radius)) T
  let q := min s (r/5)
  let ε := min (min d 1) r
  have hq : 0 < q := lt_min H.small (by positivity)
  have hq' : 4*q < r := by linarith [show q ≤ r/5 from min_le_right _ _]
  have hε : ε ≤ r := min_le_right _ _
  refine ⟨q,ε,hq,min_le_left _ _,lt_min (lt_min H.radius zero_lt_one) hr,
    (min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
    hl,hu,hJ,?_⟩
  intro x hx m hclose hm' z hz h₁ t h₂ h₃
  have hnear : C1Close m w r :=
    fun y => ⟨(hclose y).1.trans hε,(hclose y).2.trans hε⟩
  exact hq'.trans_le (hm x hx m hnear hm' z hz (h₁.trans hq'.le) t h₂ h₃)

theorem Ready.shrink (R : Ready ρ T l u J w d s ε) {q δ : ℝ} (hq : q ≤ s)
    (hδ : δ ≤ ε) : Ready ρ T l u J w d q δ := by
  refine ⟨R.floor,R.cap,R.grad,?_⟩
  intro x hx m hm hcd z hz hstart t ht ht'
  have hnear : C1Close m w ε :=
    fun y => ⟨(hm y).1.trans hδ,(hm y).2.trans hδ⟩
  have hle : 4*q ≤ 4*s := by linarith
  exact hle.trans_lt (R.avoids x hx m hnear hcd z hz (hstart.trans hle) t ht ht')

theorem near_end (hp : near e p s) {x y : Phase}
    (hx : x ∈ tsupport (Function.uncurry e)) (hy : y ∈ tsupport (Function.uncurry e)) :
    dist x y ≤ 2*s := by
  refine (dist_triangle x p y).trans ?_
  rw [dist_comm p y]
  linarith [hp x hx,hp y hy]

theorem Ready.miss (R : Ready ρ T l u J w d s ε)
    (ha : Active f d γ b e e') (he : Inside ρ e) (hp : near e p s)
    {m : Fn} (hm : C1Close m w ε) (hd : ContDiff ℝ 1 m)
    {t : ℝ} (ht : π*inputTime l u J d ≤ |t|) (hT : |t| ≤ T) :
    ¬ FlowNear m (2*s) t (tsupport (Function.uncurry e)) (tsupport (Function.uncurry e)) := by
  rintro ⟨z,hz,x,hx,y,hy,h₁,h₂⟩
  obtain ⟨L,hL,_,_,hsize,_⟩ := ha.witnesses
  have hzone : L ∈ zone ρ d := by
    refine ⟨?_,?_,hsize.1⟩
    · simpa [Metric.mem_closedBall] using he _ ⟨L,hL,rfl⟩
    simpa [Metric.mem_closedBall] using hsize.2
  have hstart : dist (z 0) L ≤ 4*s :=
    (dist_triangle _ x _).trans (by linarith [near_end hp hx hL])
  exact (R.avoids L hzone m hm hd z hz hstart t ht hT).not_ge
    ((dist_triangle _ y _).trans (by linarith [near_end hp hy hL]))

theorem Active.cutoffs (A : Active f d γ b e e')
    (H : Window w f Z ρ τ T d γ s) (he : Pure e) (he' : Pure e')
    (hp : near e p s) (hq : near e' q s) (hχ : Profile χ) :
    Cutoffs e e' χ (lower d/2) (2*d⁻¹) (d/(d⁻¹)^2/2) ∧
      ∀ x η, e' x η ≠ 0 → ‖η‖ ≤ 2*d⁻¹ := by
  obtain ⟨L,hL,K,hK,h₁,h₂,_,h₃⟩ := A.witnesses
  have hd := H.radius
  have hbox : 2*s ≤ boxMargin (lower d) d⁻¹ d := by linarith [H.box,H.small]
  have hleft : Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.centers (tsupport (Function.uncurry e)) L.2 (boxMargin (lower d) d⁻¹ d) := by
    intro x hx
    have h := near_end hp hL hx
    rw [Prod.dist_eq] at h
    exact (le_of_max_le_right h).trans hbox
  have hright : Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.centers (tsupport (Function.uncurry e')) K.2 (boxMargin (lower d) d⁻¹ d) := by
    intro x hx
    have h := near_end hq hK hx
    rw [Prod.dist_eq] at h
    exact (le_of_max_le_right h).trans hbox
  refine ⟨⟨half_pos (lower_pos hd),by positivity,by positivity,he.smooth,he'.smooth,
    hχ.smooth,he.compact,he'.compact,hχ.compact,?_⟩,?_⟩
  · intro x ξ η hξ hη
    have hz := retained_angle (lower_pos hd) hd h₁ h₂ h₃ hleft hright x ξ η
      (subset_tsupport _ hξ) (subset_tsupport _ hη)
    exact ⟨hz.1.1,hz.1.2,hz.2.1.1,hz.2.2⟩
  intro x η hη
  have hη' := hright (x,η) (subset_tsupport _ hη)
  have hL' := hleft L hL
  exact (aperture_from_gap (lower_pos hd) hd h₁ h₂ h₃ hL' hη').2.1.2

end Helmholtz.Nontrapping.ShellGain.Late
end
