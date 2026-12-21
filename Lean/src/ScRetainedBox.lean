import ScInsertedRows
import ScAngleChoice

/-!
Paper Lemma 4.8, lines 1226–1244. A single momentum
margin controls the angular aperture in Lemma 4.6 and
the Fourier sums after both enlarged cutoff insertions.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


def boxMargin (r B d : ℝ) := min (d/4) (aperture r (d/B^2))

def centers (L : Set Phase) (p : Plane) (δ : ℝ) : Prop :=
  ∀ l ∈ L, dist p l.2 ≤ δ

def targets (L : Set Phase) (β : Plane → ℝ) (δ : ℝ) : Prop :=
  ∀ l ∈ L, ∀ η ∈ tsupport β, dist l.2 η ≤ δ

variable {r B d : ℝ} {p q : Plane}

theorem margin_positive (hr : 0 < r) (hb : 0 < B) (hd : 0 < d) :
    0 < boxMargin r B d := by
  unfold boxMargin aperture
  positivity

theorem direction_from_gap (hp : 0 < ‖p‖) (hq : 0 < ‖q‖) :
    angularDistance p q = ‖p‖ * ‖q‖ * ‖unitDir p + unitDir q‖ := by
  have he : (‖p‖*‖q‖) • (unitDir p + unitDir q) = ‖q‖ • p + ‖p‖ • q := by
    rw [smul_add,← smul_smul,← smul_smul,smul_comm ‖p‖ ‖q‖ (unitDir p),
      scaled_dir (norm_pos_iff.mp hp),scaled_dir (norm_pos_iff.mp hq)]
  rw [angularDistance,← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem aperture_from_gap (hr : 0 < r) (hd : 0 < d) (hp : ‖p‖ ∈ Icc r B)
    (hq : ‖q‖ ∈ Icc r B) (hk : d ≤ angularDistance p q)
    {p' q' : Plane} (hp' : dist p p' ≤ boxMargin r B d)
    (hq' : dist q q' ≤ boxMargin r B d) :
    ‖p'‖ ∈ Icc (r/2) (2*B) ∧ ‖q'‖ ∈ Icc (r/2) (2*B) ∧
      d/B^2/2 ≤ ‖unitDir p' + unitDir q'‖ := by
  have hb := (hr.trans_le hp.1).trans_le hp.2
  have hk' : d/B^2 ≤ ‖unitDir p + unitDir q‖ := by
    rw [direction_from_gap (hr.trans_le hp.1) (hr.trans_le hq.1)] at hk
    rw [div_le_iff₀ (by positivity),mul_comm _ (B^2),sq]
    exact hk.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hp.2 hq.2 (norm_nonneg _) hb.le) (norm_nonneg _))
  exact angular_enlargement hr (by positivity) hp hq hk'
    (hp'.trans (min_le_right _ _)) (hq'.trans (min_le_right _ _))

theorem shifted_sums (hd : 0 < d) (hp : ‖p‖ ≤ B) (hq : ‖q‖ ≤ B)
    (hs : d ≤ ‖p+q‖) {p' q' : Plane}
    (hp' : dist p p' ≤ boxMargin r B d) (hq' : dist q q' ≤ boxMargin r B d) :
    d/2 ≤ ‖p'+q'‖ ∧ ‖p'+q'‖ ≤ 4*B+d := by
  have hx := hp'.trans (min_le_left _ _)
  have hy := hq'.trans (min_le_left _ _)
  rw [dist_eq_norm] at hx hy
  have hu := norm_add_le (p-p') (q-q')
  rw [show p-p'+(q-q') = p+q-(p'+q') by abel] at hu
  obtain ⟨hl,hh⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hu)
  constructor
  · linarith only [hx,hy,hh,hs]
  linarith only [hx,hy,hl,hp,hq,norm_add_le p q,hd,norm_nonneg p]


theorem retained_sum (hd : 0 < d) (hp : ‖p‖ ≤ B) (hq : ‖q‖ ≤ B)
    (hs : d ≤ ‖p+q‖) {β κ : Plane → ℝ}
    (hp' : ∀ ξ ∈ tsupport β, dist p ξ ≤ boxMargin r B d)
    (hq' : ∀ η ∈ tsupport κ, dist q η ≤ boxMargin r B d)
    (u v : Signal) (h : ℝ) :
    sumSupported h (d/2) (4*B+d) (inserted h β u) (inserted h κ v) := by
  intro ξ η hx hy
  rw [show scaled h (ξ+η) = scaled h ξ + scaled h η by unfold scaled; rw [smul_add]]
  exact shifted_sums hd hp hq hs (hp' _ (symbol_location u β h hx))
    (hq' _ (symbol_location v κ h hy))

theorem retained_angle (hr : 0 < r) (hd : 0 < d) (hp : ‖p‖ ∈ Icc r B)
    (hq : ‖q‖ ∈ Icc r B) (hk : d ≤ angularDistance p q)
    {a b : Phase → ℝ}
    (ha : centers (tsupport a) p (boxMargin r B d))
    (hb : centers (tsupport b) q (boxMargin r B d)) :
    commonAngle (r/2) (2*B) (d/B^2/2) a b := by
  intro x u v hu hv
  exact aperture_from_gap (p' := u) (q' := v) hr hd hp hq hk (ha (x,u) hu) (hb (x,v) hv)

#print axioms margin_positive
#print axioms direction_from_gap
#print axioms aperture_from_gap
#print axioms shifted_sums
#print axioms retained_sum
#print axioms retained_angle

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
