import HourDFree

/-!
Weak physical realization of the Fredholm inverse in Lemma 2.2.
A null vector of I−k²(n−1)G would generate a radiating homogeneous
solution. The shifted free solution for general right hand side has
precisely the original datum, up to its Lebesgue representative.
-/
noncomputable section
open Set MeasureTheory
open Helmholtz.Radial Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball)
open Helmholtz.Concentration.Virial (flatOutside)
open Helmholtz.Paper.SmoothRows (rawForced)
namespace Helmholtz.HourD

variable {n : Medium} {k S a : ℝ} {P G R : Resolvent} {H : Profile}

theorem eligible_floor (hd : ContDiff ℝ 1 n) (hp : ∀ x, 0 < n x)
    (hf : flatOutside n (3/2)) : ∃ a : ℝ, 0 < a ∧ Eligible a n := by
  obtain ⟨x,_,hmin⟩ := (isCompact_closedBall (0:Plane) (3/2)).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self (by norm_num)⟩ hd.continuous.continuousOn
  refine ⟨min (n x) 1,lt_min (hp _) zero_lt_one,hd,?_,hf⟩
  intro y
  rcases le_or_gt ‖y‖ (3/2) with hy|hy
  · exact (min_le_left _ _).trans (hmin (show y ∈ Metric.closedBall (0:Plane) (3/2) by
      simpa [Metric.mem_closedBall] using hy))
  rw [hf y hy]
  exact min_le_right _ _

theorem shifted_solution (ha : 0 < a) (hn : Eligible a n)
    (hp : Contrast n 1 P) (hg : Canonical G 1 k S) (x f : Space)
    (he : x - strength k P (G x) = f) :
    ∃ u F : Field, OutgoingDisk n u F k S ∧
      (∀ᵐ y : Plane, F y = (ball S).indicator (fun z => f z) y) ∧
      (∀ᵐ y : Plane, G x y = (ball S).indicator u y) := by
  obtain ⟨u,F,hu,hf,hx⟩ := hg x
  have hs := shift_data (R := G) hp.flip k hx hf hu.flat hn.2.2 hu.radius
  have hflip : strength k (-P) = -strength k P := by rw [strength,strength,smul_neg]
  rw [hflip,ContinuousLinearMap.neg_apply,← sub_eq_add_neg,he] at hs
  exact ⟨u,_,shift_outgoing hu ha hn hs,hs,hx⟩

theorem null_source (hd : HomogeneousUnique) (ha : 0 < a) (hn : Eligible a n)
    (hp : Contrast n 1 P) (hg : Canonical G 1 k S) (x : Space)
    (he : strength k P (G x) = x) : x = 0 := by
  obtain ⟨u,F,hu,hf,hx⟩ := shifted_solution ha hn hp hg x 0 (sub_eq_zero.mpr he.symm)
  have hz : F =ᵐ[volume] 0 := by
    filter_upwards [hf,Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with y hy ht
    by_cases h : y ∈ ball S <;> simp [hy,h,ht]
  have hw : rawForced k n u 0 := by
    intro φ hφ hs
    apply zeroTest.change (hu.weak φ hφ hs)
    filter_upwards [hz] with y hy
    rw [hy]
  have hv := hd n hu.smooth hu.lower hu.flat k hu.positive u hu.continuousU hw hu.outgoing
  have hG : G x = 0 := by
    apply Lp.ext
    filter_upwards [hx,Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with y hy ht
    rw [hy,hv,ht]
    simp
  rw [← he,hG,map_zero]

theorem inverse_to_canonical (ha : 0 < a) (hn : Eligible a n)
    (hp : Contrast n 1 P) (hg : Canonical G 1 k S)
    (hr : R = G + G * strength k P * R) :
    Canonical R n k S := by
  intro f
  let x := f + strength k P (R f)
  have hx : G x = R f := by
    have h : R f = G f + G (strength k P (R f)) := DFunLike.congr_fun hr f
    exact (map_add G f _).trans h.symm
  have he : x - strength k P (G x) = f := by rw [hx]; exact add_sub_cancel_right _ _
  obtain ⟨u,F,hu,hf,hx'⟩ := shifted_solution ha hn hp hg x f he
  rw [hx] at hx'
  exact ⟨u,F,hu,hf,hx'⟩

theorem canonical_exists (h : Nicholson H) (d : Relations H) (hg : FreeGreen H)
    (hd : HomogeneousUnique) (hn : ContDiff ℝ 1 n) (hp : ∀ x, 0 < n x)
    (hf : flatOutside n (3/2)) (hk : 0 < k) (hS : 3/2 < S) :
    ∃ R : Resolvent, Canonical R n k S ∧ IsCompactOperator R := by
  obtain ⟨a,ha,he⟩ := eligible_floor hn hp hf
  obtain ⟨P,hP⟩ := WFA2.contrast_exists hn.continuous hf (by norm_num)
  obtain ⟨G,hG⟩ := canonical_free h d hg hk hS
  have hc : IsCompactOperator G := by
    apply WFA2.compact_cut (show 0 < S by linarith)
    intro f
    obtain ⟨u,F,hu,_,hx⟩ := hG f
    exact ⟨u,hu.continuousU,hx⟩
  obtain ⟨R,hl,_,hc'⟩ := WFA2.build_volume hc (null_source hd ha he hP hG)
  exact ⟨R,inverse_to_canonical ha he hP hG hl,hc'⟩

#print axioms null_source
#print axioms canonical_exists
end Helmholtz.HourD
end
