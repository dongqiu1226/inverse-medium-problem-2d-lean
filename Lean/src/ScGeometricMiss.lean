import ScFittedChain

/-!
Paper lines 1037–1038, 1094–1095, 1189–1195 and 1228–1238.
Turn the three geometry tests into misses at fixed positive
distance for actual phase-space boxes. The boxes need not be
rectangles and the middle one can change momentum.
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


variable {m f : Fn} {Z : Set Phase} {C ρ E c τ T t d : ℝ}

theorem reflexive_close (m : Fn) {d : ℝ} (hd : 0 ≤ d) : C1Close m m d := by
  intro x
  simpa using hd

theorem diagonal_miss (hf : CompleteFlow m) (hd : ContDiff ℝ 1 m)
    (hb : Bounds m C) (hflat : flatOutside m ρ) (hk : IsCompact Z)
    (hx : ∀ z ∈ Z, ‖z.1‖ ≤ ρ) (he : ∀ z ∈ Z, 0 < sampledEnergy m z)
    (hc : 0 < c) (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x)
    (hτ : 0 < τ) (T : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Z, ∀ t : ℝ, τ ≤ |t| → |t| ≤ T →
      ∀ A B : Set Phase, A ⊆ Metric.closedBall x d → B ⊆ Metric.closedBall x d →
      ¬FlowNear m d t A B := by
  obtain ⟨d,hp,hu⟩ := uniform_no_loop hf (hd.differentiable one_ne_zero)
    hb hflat hk hx he hc hv hτ T
  refine ⟨d/3,by positivity,?_⟩
  rintro x hX t ht ht' A B ha hB ⟨z,hz,u,hu',v,hv',h1,h2⟩
  have h3 := (dist_triangle _ _ x).trans (add_le_add h1 (Metric.mem_closedBall.mp (ha hu')))
  have h4 := (dist_triangle _ _ x).trans (add_le_add h2 (Metric.mem_closedBall.mp (hB hv')))
  have hn := hu x hX m (reflexive_close m hp.le) hd z hz (by linarith only [h3,hp]) t ht ht'
  linarith only [hn,h4,hp]

theorem long_miss_or_order (hf : CompleteFlow m) (hd : ContDiff ℝ 1 m)
    (hb : Bounds m C) (hflat : flatOutside m ρ) (hk : IsCompact Z)
    (he : ∀ z ∈ Z, E ≤ sampledEnergy m z) (hp : 0 < E) (hc : 0 < c)
    (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x) (hcf : Continuous f)
    (hτ : 0 < τ) (T : ℝ) :
    let γ := orderGap c C E τ
    0 < γ ∧ ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Z, ∀ t : ℝ, τ ≤ |t| → |t| ≤ T →
      ∀ A B L R : Set Phase, A ⊆ Metric.closedBall x d → B ⊆ Metric.closedBall x d →
      FlowNear m d (-t) A L → FlowNear m d t B R →
      ∃ l ∈ L, ∃ r ∈ R, dist l.1 r.1 < d → ‖r.1‖ ≤ ρ →
        f x.1 + 3*γ ≤ f l.1 ∧ f x.1 + 3*γ ≤ f r.1 ∧
        d ≤ ‖l.2+r.2‖ ∧ d ≤ angularDistance l.2 r.2 := by
  obtain ⟨hg,d,hp',hu⟩ := robust_long_pair hf (hd.differentiable one_ne_zero)
    hb hflat hk he hp hc hv hcf hτ T
  refine ⟨hg,d/2,half_pos hp',?_⟩
  rintro x hX t ht ht' A B L R ha hB ⟨u,hu',a,ha',l,hl,hi,hj⟩
    ⟨v,hv',b,hb',r,hr,hi',hj'⟩
  have h1 := (dist_triangle _ _ x).trans (add_le_add hi (Metric.mem_closedBall.mp (ha ha')))
  have h2 := (dist_triangle _ _ x).trans (add_le_add hi' (Metric.mem_closedBall.mp (hB hb')))
  have hle := half_le_self hp'.le
  have hq : paired m d x t l r :=
    ⟨m,m,u,v,reflexive_close _ hp'.le,reflexive_close _ hp'.le,hd,hd,hu',hv',
      h1.trans_eq (add_halves _),h2.trans_eq (add_halves _),
      (dist_comm _ _).le.trans (hj.trans hle),(dist_comm _ _).le.trans (hj'.trans hle)⟩
  refine ⟨l,hl,r,hr,?_⟩
  intro hlr hρ
  obtain ⟨h3,h4,h5,h6⟩ := hu _ hX _ ht ht' l r hq (hlr.trans_le hle) hρ
  exact ⟨h3,h4,hle.trans h5,hle.trans h6⟩


theorem triple_miss (hf : CompleteFlow m) (hd : ContDiff ℝ 1 m)
    (hm : ∀ x, 0 < m x) (hZ : IsCompact Z) (he : ∀ z ∈ Z, 0 < sampledEnergy m z)
    (T : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ Q ∈ tests Z T, ∀ A B U V L R : Set Phase,
      A ⊆ Metric.closedBall Q.1 d → B ⊆ Metric.closedBall Q.1 d →
      (∀ u ∈ U, ∀ v ∈ V, dist u v ≤ d) →
      (∀ l ∈ L, ∀ r ∈ R, dist l.1 r.1 ≤ d ∧ ‖l.2+r.2‖ ≤ d) →
      ¬FlowNear m d Q.2.1 A U ∨ ¬FlowNear m d Q.2.2.1 V L ∨ ¬FlowNear m d Q.2.2.2 B R := by
  obtain ⟨d,hp,h⟩ := test_gap hf (hd.differentiable one_ne_zero) hm hZ he T
  refine ⟨d/4,by positivity,?_⟩
  intro Q hq A B U V L R ha hb hmid hend
  by_contra! hbad
  obtain ⟨⟨x,hx,a,ha',u,hu,hix,hxu⟩,
    ⟨w,hw,v,hv,l,hl,hwv,hwl⟩,⟨y,hy,b,hb',r,hr,hiy,hyr⟩⟩ := hbad
  have hi := (dist_triangle _ _ _).trans (add_le_add hix (Metric.mem_closedBall.mp (ha ha')))
  have hj := (dist_triangle _ _ _).trans (add_le_add hiy (Metric.mem_closedBall.mp (hb hb')))
  have h1 := (dist_triangle _ _ _).trans (add_le_add (hmid _ hu _ hv)
    ((dist_comm _ _).le.trans hwv))
  have h2 := (dist_triangle _ _ _).trans (add_le_add hxu h1)
  have hle : d/4 ≤ d := by linarith
  have hc := reflexive_close m hp.le
  have hbq : broken m d Q l r :=
    ⟨m,m,m,x,y,w,hc,hc,hc,hd,hd,hd,hx,hy,hw,by linarith only [hi,hp],
      by linarith only [hj,hp],(dist_comm _ _).le.trans (by linarith only [h2,hp]),
      (dist_comm _ _).le.trans (hwl.trans hle),(dist_comm _ _).le.trans (hyr.trans hle)⟩
  obtain ⟨h3,h4⟩ := hend _ hl _ hr
  rcases h Q hq l r hbq with h5 | h6
  · linarith only [h3,h5,hp]
  · linarith only [h4,h6,hp]

#print axioms reflexive_close
#print axioms diagonal_miss
#print axioms long_miss_or_order
#print axioms triple_miss

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
