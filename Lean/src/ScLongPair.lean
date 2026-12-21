import ScThreeLegs

/-!
Lemma 4.8, lines 1225–1230. Strict separation includes
the angular condition, a nonvanishing sum, and the ordering
of both endpoints, even for different nearby coefficients.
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


def paired (m : Fn) (d : ℝ) (z : Phase) (t : ℝ) (L R : Phase) : Prop :=
  ∃ (a b : Fn) (x y : Ray), C1Close a m d ∧ C1Close b m d ∧
    ContDiff ℝ 1 a ∧ ContDiff ℝ 1 b ∧ actual a x ∧ actual b y ∧
    dist (x 0) z ≤ d ∧ dist (y 0) z ≤ d ∧
    dist L (x (-t)) ≤ d ∧ dist R (y t) ≤ d

def angularDistance (p q : Plane) : ℝ := ‖‖q‖ • p + ‖p‖ • q‖

def longEvents (Z : Set Phase) (τ T : ℝ) : Set Flight :=
  (fun u : Phase × ℝ ↦ (u.1,-u.2,0,u.2)) ''
    (Z ×ˢ (Icc (-T) (-τ) ∪ Icc τ T))

def longTest (f : Fn) (ρ γ : ℝ) (b : Flight × Phase × Phase) : ℝ :=
  let z := b.1.1
  let L := b.2.1
  let R := b.2.2
  max (max (dist L.1 R.1) (‖R.1‖ - ρ))
    (min (min (f L.1 - f z.1 - 3*γ) (f R.1 - f z.1 - 3*γ))
      (min ‖L.2 + R.2‖ (angularDistance L.2 R.2)))

variable {m f : Fn} {Z : Set Phase} {C ρ E c τ T : ℝ}

theorem pair_angular {p q : Plane} (he : ‖p‖ = ‖q‖) (hn : 0 < ‖p+q‖) :
    0 < angularDistance p q := by
  have hp : p ≠ 0 := by
    intro h
    have hq : ‖q‖ = 0 := he.symm.trans (by rw [h,norm_zero])
    simpa [h,hq] using hn
  have hpn := norm_pos_iff.mpr hp
  unfold angularDistance
  rw [← he,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos hpn]
  exact mul_pos hpn hn

theorem long_positive (hf : CompleteFlow m) (hd : Differentiable ℝ m)
    (hb : Bounds m C) (hflat : flatOutside m ρ)
    (he : ∀ z ∈ Z, E ≤ sampledEnergy m z) (hp : 0 < E) (hc : 0 < c)
    (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x)
    (hτ : 0 < τ) {q : Flight} (hq : q ∈ longEvents Z τ T)
    {z : Ray} (hz : actual m z) (hi : z 0 = q.1) :
    0 < longTest f ρ (orderGap c C E τ) (q,z (q.2.1+q.2.2.1),z q.2.2.2) := by
  obtain ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩ := hq
  have ht' : τ ≤ |t| := by
    rcases ht with h | h
    · exact (show τ ≤ -t by linarith [h.2]).trans (neg_le_abs _)
    · exact h.1.trans (le_abs_self _)
  have hpos : E ≤ sampledEnergy m (z 0) := by rw [hi]; exact he x hx
  change z 0 = x at hi
  simp only [longTest,add_zero]
  by_cases hy : (z (-t)).1 = (z t).1
  · by_cases hρ : ‖(z t).1‖ ≤ ρ
    · obtain ⟨hg,hu,hm,hn⟩ :=
        reference_order hf.2.1 hd hb hflat hz hpos hp hc hv hρ hy hτ ht'
      apply lt_max_of_lt_right
      apply lt_min
      · rw [hy,← hi]
        apply lt_min <;> linarith
      · exact lt_min hn (pair_angular hm hn)
    · exact lt_max_of_lt_left (lt_max_of_lt_right (sub_pos.mpr (lt_of_not_ge hρ)))
  exact lt_max_of_lt_left (lt_max_of_lt_left (dist_pos.mpr hy))


theorem robust_long_pair (hf : CompleteFlow m) (hd : Differentiable ℝ m)
    (hb : Bounds m C) (hflat : flatOutside m ρ) (hk : IsCompact Z)
    (he : ∀ z ∈ Z, E ≤ sampledEnergy m z) (hp : 0 < E) (hc : 0 < c)
    (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x) (hcf : Continuous f)
    (hτ : 0 < τ) (T : ℝ) :
    let γ := orderGap c C E τ
    0 < γ ∧ ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Z, ∀ t : ℝ, τ ≤ |t| → |t| ≤ T →
      ∀ L R, paired m d x t L R → dist L.1 R.1 < d → ‖R.1‖ ≤ ρ →
      f x.1 + 3*γ ≤ f L.1 ∧ f x.1 + 3*γ ≤ f R.1 ∧
      d ≤ ‖L.2 + R.2‖ ∧ d ≤ angularDistance L.2 R.2 := by
  let γ := orderGap c C E τ
  have hC := zero_lt_one.trans_le hb.one
  have hg : 0 < γ := by unfold γ orderGap; positivity
  have hs : IsCompact (longEvents Z τ T) :=
    (hk.prod (isCompact_Icc.union isCompact_Icc)).image (by fun_prop)
  have hF : Continuous (longTest f ρ γ) := by
    unfold Fn at f
    unfold longTest angularDistance
    fun_prop
  obtain ⟨d,hp',hu⟩ := robust_test hf hs _ hF
    (fun q hq z hz hi ↦ long_positive hf hd hb hflat he hp hc hv hτ hq hz hi)
  change 0 < γ ∧ _
  refine ⟨hg,d,hp',?_⟩
  intro x hx t ht hT L R h hLR hR
  have hm : (x,-t,0,t) ∈ longEvents Z τ T := by
    refine ⟨(x,t),⟨hx,?_⟩,rfl⟩
    rcases abs_le.mp hT with ⟨hl,hr⟩
    rcases le_total t 0 with hn | hn
    · rw [abs_of_nonpos hn] at ht
      exact Or.inl ⟨hl,by linarith⟩
    · rw [abs_of_nonneg hn] at ht
      exact Or.inr ⟨ht,hr⟩
  obtain ⟨a,b,u,v,ha,hb',hda,hdb,hu',hv',hi,hj,hl,hr⟩ := h
  have hshift : actual a (fun s ↦ u (-t+s)) := shift_solution hu' (-t)
  have hbq : broken m d (x,-t,0,t) L R :=
    ⟨a,b,a,u,v,fun s ↦ u (-t+s),ha,hb',ha,hda,hdb,hda,hu',hv',hshift,
      hi,hj,by simpa using hp'.le,by simpa using hl,hr⟩
  have hh := hu _ hm L R hbq
  simp only [longTest] at hh
  have hsmall : max (dist L.1 R.1) (‖R.1‖-ρ) < d :=
    max_lt hLR ((sub_nonpos.mpr hR).trans_lt hp')
  have hgood := (le_max_iff.mp hh).resolve_left hsmall.not_ge
  obtain ⟨h1,h2⟩ := le_min_iff.mp hgood
  obtain ⟨h3,h4⟩ := le_min_iff.mp h1
  exact ⟨by linarith,by linarith,le_min_iff.mp h2⟩

#print axioms pair_angular
#print axioms long_positive
#print axioms robust_long_pair

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
