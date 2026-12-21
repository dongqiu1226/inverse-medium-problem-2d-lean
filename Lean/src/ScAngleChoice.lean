import ScFamilyRadius
import ScShortPair

/-!
Lemmas 4.4 and 4.6. Choose the short time from the
unshrunk angular gap. Perturbing both output momenta by
r k/8 retains the gap k/2 on a common enlarged annulus.
The subsequent support radius only decreases this aperture.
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


def aperture (r k : ℝ) := r*k/8
def shortSlope (r k C : ℝ) := (2*(r/2)/C)*(k/2)
def angleTime (r B k C : ℝ) := shortTime (accelCap (2*B) C) (shortSlope r k C)

variable {p q p' q' : Plane} {r B k C : ℝ}

theorem angle_time_pos (hr : 0 < r) (hk : 0 < k) (hC : 0 < C) (B : ℝ) :
    0 < angleTime r B k C := by
  unfold angleTime shortTime shortSlope accelCap
  positivity

theorem angular_drift (hr : 0 < r) (hk : 0 < k) (hu : k ≤ 2)
    (hp : ‖p‖ ∈ Icc r B) (hp' : dist p p' ≤ aperture r k) :
    ‖p'‖ ∈ Icc (r/2) (2*B) ∧ ‖unitDir p - unitDir p'‖ ≤ k/4 := by
  rw [dist_eq_norm] at hp'
  have hb : aperture r k ≤ r/4 := by
    unfold aperture
    linarith only [mul_le_mul_of_nonneg_left hu hr.le]
  have ht := abs_le.mp ((abs_norm_sub_norm_le p p').trans (hp'.trans hb))
  have hlow : r/2 ≤ ‖p'‖ := by linarith only [ht.2,hp.1,hr]
  refine ⟨⟨hlow,by linarith only [ht.1,hp.1,hp.2,hr]⟩,?_⟩
  have hne := norm_pos_iff.mp (hr.trans_le hp.1)
  have hne' := norm_pos_iff.mp ((half_pos hr).trans_le hlow)
  have he : ‖p‖ • (unitDir p - unitDir p') =
      p-p' + (‖p'‖-‖p‖) • unitDir p' := by
    rw [smul_sub,scaled_dir hne,sub_smul,scaled_dir hne']
    abel
  apply le_of_mul_le_mul_left _ (hr.trans_le hp.1)
  calc
    _ = ‖‖p‖ • (unitDir p - unitDir p')‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    _ ≤ ‖p-p'‖ + ‖(‖p'‖-‖p‖) • unitDir p'‖ := by rw [he]; exact norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul,Real.norm_eq_abs,unit_dir hne',mul_one,abs_sub_comm]
      unfold aperture at hp'
      linarith only [abs_norm_sub_norm_le p p',hp',mul_le_mul_of_nonneg_right hp.1 hk.le]

theorem angular_enlargement (hr : 0 < r) (hk : 0 < k)
    (hp : ‖p‖ ∈ Icc r B) (hq : ‖q‖ ∈ Icc r B)
    (hang : k ≤ ‖unitDir p + unitDir q‖)
    (hp' : dist p p' ≤ aperture r k) (hq' : dist q q' ≤ aperture r k) :
    ‖p'‖ ∈ Icc (r/2) (2*B) ∧ ‖q'‖ ∈ Icc (r/2) (2*B) ∧
      k/2 ≤ ‖unitDir p' + unitDir q'‖ := by
  have hu : k ≤ 2 := by
    have h := hang.trans (norm_add_le _ _)
    rw [unit_dir (norm_pos_iff.mp (hr.trans_le hp.1)),
      unit_dir (norm_pos_iff.mp (hr.trans_le hq.1))] at h
    linarith
  obtain ⟨h1,h2⟩ := angular_drift hr hk hu hp hp'
  obtain ⟨h3,h4⟩ := angular_drift hr hk hu hq hq'
  have h5 := norm_add_le (unitDir p-unitDir p') (unitDir q-unitDir q')
  rw [show unitDir p-unitDir p'+(unitDir q-unitDir q') =
    unitDir p+unitDir q-(unitDir p'+unitDir q') by abel] at h5
  have h6 := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans h5)).2
  exact ⟨h1,h3,by linarith only [h6,h2,h4,hang]⟩


theorem enlarged_short_pair {m n : Fn} {X Y P Q : ℝ → Plane}
    (hd : Differentiable ℝ m) (hd' : Differentiable ℝ n)
    (hb : Bounds m C) (hb' : Bounds n C)
    (hx : solves m X P) (hy : solves n Y Q)
    (hr : 0 < r) (hk : 0 < k)
    (hp : ‖p‖ ∈ Icc r B) (hq : ‖q‖ ∈ Icc r B)
    (hang : k ≤ ‖unitDir p + unitDir q‖)
    (hp' : dist p (P 0) ≤ aperture r k) (hq' : dist q (Q 0) ≤ aperture r k)
    (x y : Plane) (t : ℝ) :
    let d := shortMargin (speedCap (2*B) C) (shortSlope r k C)
    let L := |t|+dist x y
    0 < d ∧ (0 < L → |t| ≤ 2*angleTime r B k C →
      dist x (X 0) ≤ d*L → dist x (Y 0) ≤ d*L →
      d*L < dist y (X (-t)) ∨ d*L < dist y (Y t)) := by
  obtain ⟨h1,h2,h3⟩ := angular_enlargement hr hk hp hq hang hp' hq'
  have h := short_pair hd hd' hb hb' hx hy (half_pos hr) h1 h2 (half_pos hk) h3 x y t
  exact ⟨h.1,h.2.2⟩

#print axioms angle_time_pos
#print axioms angular_drift
#print axioms angular_enlargement
#print axioms enlarged_short_pair

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
