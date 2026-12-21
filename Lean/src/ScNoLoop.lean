import ScLongPair

/-!
Lines 1037–1038, 1094–1096. A return to the same phase
point would give a two-ended return with zero potential gain.
Quantify over compact initial sets before shrinking the symbols.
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


variable {m f : Fn} {Z : Set Phase} {C ρ c τ T t : ℝ}

theorem no_period (hf : CompleteFlow m) (hd : Differentiable ℝ m)
    (hb : Bounds m C) (hflat : flatOutside m ρ)
    (hc : 0 < c) (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x)
    {z : Ray} (hz : actual m z) (hx : ‖(z 0).1‖ ≤ ρ)
    (he : 0 < sampledEnergy m (z 0)) (ht : t ≠ 0) : z t ≠ z 0 := by
  intro hp
  have hshift : actual m (fun s ↦ z (t+s)) := shift_solution hz _
  have hi : z (t+0) = z 0 := by simpa using hp
  have heq := (hf.2.1 _ _ _ _ hshift hz
    (congrArg Prod.fst hi) (congrArg Prod.snd hi) (-t)).1
  change (z (t + -t)).1 = (z (-t)).1 at heq
  rw [add_neg_cancel] at heq
  have hc' : 0 < C := zero_lt_one.trans_le hb.one
  have h := (exact_meeting hf.2.1 hd hb hflat hz
    (E := sampledEnergy m (z 0)) rfl he hc hv (t := t)
    (by simpa only [hp] using hx) (heq.symm.trans (congrArg Prod.fst hp.symm))).1
  change 2*(c/C)*sampledEnergy m (z 0)*t^2 ≤ f (z t).1 - f (z 0).1 at h
  rw [hp,sub_self] at h
  exact (not_lt_of_ge h) (by positivity)

theorem uniform_no_loop (hf : CompleteFlow m) (hd : Differentiable ℝ m)
    (hb : Bounds m C) (hflat : flatOutside m ρ) (hk : IsCompact Z)
    (hx : ∀ z ∈ Z, ‖z.1‖ ≤ ρ) (he : ∀ z ∈ Z, 0 < sampledEnergy m z)
    (hc : 0 < c) (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x)
    (hτ : 0 < τ) (T : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Z, ∀ a : Fn, C1Close a m d → ContDiff ℝ 1 a →
      ∀ z : Ray, actual a z → dist (z 0) x ≤ d →
      ∀ t : ℝ, τ ≤ |t| → |t| ≤ T → d ≤ dist (z t) x := by
  have hs : IsCompact (longEvents Z τ T) :=
    (hk.prod (isCompact_Icc.union isCompact_Icc)).image (by fun_prop)
  let F := fun b : Flight × Phase × Phase ↦ dist b.2.1 b.1.1
  have hp (q : Flight) (hq : q ∈ longEvents Z τ T) (z : Ray) (hz : actual m z)
      (hi : z 0 = q.1) : 0 < F (q,z (q.2.1+q.2.2.1),z q.2.2.2) := by
    obtain ⟨⟨x,t⟩,⟨hX,ht⟩,rfl⟩ := hq
    change z 0 = x at hi
    have ht' : -t ≠ 0 := by
      rcases ht with h | h <;> intro heq <;> linarith [h.1,h.2]
    have hZ : z 0 ∈ Z := by rwa [hi]
    change 0 < dist (z (-t+0)) x
    rw [add_zero,← hi]
    exact dist_pos.mpr (no_period hf hd hb hflat hc hv hz (hx _ hZ) (he _ hZ) ht')
  obtain ⟨d,hp',hu⟩ := robust_test hf hs F (by unfold F; fun_prop) hp
  refine ⟨d,hp',?_⟩
  intro x hX a ha hda z hz hi t ht hT
  have hm : (x,t,0,-t) ∈ longEvents Z τ T := by
    refine ⟨(x,-t),⟨hX,?_⟩,by simp⟩
    obtain ⟨hl,hr⟩ := abs_le.mp hT
    rcases le_total t 0 with hn | hn
    · rw [abs_of_nonpos hn] at ht
      exact Or.inr ⟨ht,by linarith⟩
    · rw [abs_of_nonneg hn] at ht
      exact Or.inl ⟨by linarith,by linarith⟩
  have hw : actual a (fun u ↦ z (t+u)) := shift_solution hz _
  apply hu _ hm (z t) (z (-t))
  exact ⟨a,a,a,z,z,fun u ↦ z (t+u),ha,ha,ha,hda,hda,hda,hz,hz,hw,hi,hi,
    by simpa using hp'.le,by simpa using hp'.le,by simpa using hp'.le⟩

#print axioms no_period
#print axioms uniform_no_loop

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
