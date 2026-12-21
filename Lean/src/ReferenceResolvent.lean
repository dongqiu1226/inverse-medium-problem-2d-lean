import DiskMass

/- The only a priori estimate is at the original medium. Its proof for
the nontrapping class is an open part of Lemma 2.2. No bound on the
perturbed solution or difference is included in the input. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.LocalResolvent
open Virial

def referenceBound (m : Density) (h R A : ℝ) : Prop :=
  ∀ d F : Wave, squareOn R d → squareOn R F →
    tsupport F ⊆ closedBall (0:Plane) R → forced h m d F → radiates h d →
    mass R d ≤ (A/h)^2 * mass R F

theorem absorb_squared {X Y Z a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hy : 0 ≤ Y) (hx : X ≤ a^2*Y) (hz : Y ≤ 2*(Z+X)) :
    Y ≤ 4*Z ∧ X ≤ 4*a^2*Z := by
  have hs : a^2 ≤ 1/4 := by nlinarith
  have hb : Y ≤ 4*Z := by linarith [mul_le_mul_of_nonneg_right hs hy]
  exact ⟨hb,hx.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by ring))⟩

variable {h A R δ : ℝ} {m n : Density} {z u v : Wave} {L : Wave → ℂ}

theorem local_difference (hh : 0 < h) (ha : 0 ≤ A) (hd : 0 ≤ δ)
    (hs : A*δ/h ≤ 1/2) (hr : referenceBound m h R A)
    (hm : Continuous m) (hn : Continuous n)
    (hm' : flatOutside m R) (hn' : flatOutside n R)
    (hc : ∀ x, |n x-m x| ≤ δ) (hu : squareOn R u) (hv : squareOn R v)
    (he : equation h m u L) (he' : equation h n v L)
    (ho : radiates h (u-z)) (ho' : radiates h (v-z)) :
    mass R v ≤ 4*mass R u ∧ mass R (v-u) ≤ 4*(A*δ/h)^2*mass R u := by
  obtain ⟨hf,hb⟩ := error_mass hm hn hc hv
  have hi := hr (v-u) (errorSource m n v) (hv.sub hu) hf (errorSource_supported hm' hn' v)
    (equation_difference he he') (common_incident ho' ho)
  have hx : mass R (v-u) ≤ (A*δ/h)^2 * mass R v :=
    (hi.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))).trans_eq (by ring)
  exact absorb_squared (by positivity) hs (mass_nonneg _ _) hx (transfer_mass hu hv)

theorem Green_difference {p : Plane} (hh : 0 < h) (ha : 0 ≤ A) (hd : 0 ≤ δ)
    (hs : A*δ/h ≤ 1/2) (hr : referenceBound m h R A)
    (hm : Continuous m) (hn : Continuous n)
    (hm' : flatOutside m R) (hn' : flatOutside n R)
    (hc : ∀ x, |n x-m x| ≤ δ) (hu : squareOn R u) (hv : squareOn R v)
    (he : equation h m u (fun φ => φ p)) (he' : equation h n v (fun φ => φ p))
    (ho : radiates h u) (ho' : radiates h v) :
    mass R (v-u) ≤ 4*(A*δ/h)^2*mass R u :=
  (local_difference (z := 0) hh ha hd hs hr hm hn hm' hn' hc hu hv he he'
    (by simpa using ho) (by simpa using ho')).2

theorem zero_source_total {incident : Wave} (hh : 0 < h) (ha : 0 ≤ A) (hd : 0 ≤ δ)
    (hs : A*δ/h ≤ 1/2) (hr : referenceBound m h R A)
    (hm : Continuous m) (hn : Continuous n)
    (hm' : flatOutside m R) (hn' : flatOutside n R)
    (hc : ∀ x, |n x-m x| ≤ δ) (hu : squareOn R u) (hv : squareOn R v)
    (he : equation h m u 0) (he' : equation h n v 0)
    (ho : radiates h (u-incident)) (ho' : radiates h (v-incident)) :
    mass R (v-u) ≤ 4*(A*δ/h)^2*mass R u :=
  (local_difference hh ha hd hs hr hm hn hm' hn' hc hu hv he he' ho ho').2

#print axioms absorb_squared
#print axioms local_difference
#print axioms Green_difference
#print axioms zero_source_total
end Helmholtz.Concentration.LocalResolvent
end
