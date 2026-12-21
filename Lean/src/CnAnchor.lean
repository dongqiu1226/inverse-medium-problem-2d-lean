import CnHalfLength

/-!
Appendix A, lines 2765–2768. Choose a point on every evolving curve where the rescaled inverse curvature is at most one, with the same scale for an entire first-derivative neighborhood.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace

open Frenet

def anchorScale (C R d : ℝ) := 1+R+4*(C+1)*(π*R)/d

variable {m : Fn} {C D R d t L : ℝ} {P : ℝ → ℝ} {X p : Family} {a k K : Scalar}

theorem strip_before (g : AngleStrip m R P X L a k K) (ht : t ≤ L) :
    AngleStrip m R P X t a k K := by
  have hi : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc le_rfl ht
  have hj : Ioc 0 t ⊆ Ioc 0 L := fun s hs ↦ ⟨hs.1,hs.2.trans ht⟩
  exact ⟨g.joint,g.ambient,fun s hs ↦ g.periodic s (hi hs),g.timeCont,
    fun s hs ↦ g.spaceCont s (hi hs),fun s hs ↦ g.differentiable s (hj hs),
    fun s hs ↦ g.twice s (hj hs),fun s hs ↦ g.charts s (hj hs),g.initial⟩

theorem strip_positive (g : AngleStrip m R P X L a k K) (hc : Coefficient m D)
    (hf : flatOutside m R) (hR : 0 < R) (ht : t ∈ Icc 0 L) (u : ℝ) :
    0 < k t u := by
  rcases ht.1.eq_or_lt with he|hp
  · subst t
    apply lt_of_lt_of_le (by positivity : 0 < 1/R)
    exact periodic_lower (g.periodic _ ht) (g.to_slab hc hf hR).2 u
  exact ((strip_before g ht.2).to_slab hc hf hR).1.positive hp u

theorem force_le_curvature {F V U : ℝ → Plane} (h : Motion m R P X p t F V U)
    (g : AngleStrip m R P X L a k K) (hm : Bounds m C) (hc : Coefficient m D)
    (hf : flatOutside m R) (hR : 0 < R) (ht : t ∈ Ioc 0 L) (u : ℝ) :
    ‖F (P t*u)‖ ≤ 2*(C+1)*k t u := by
  obtain ⟨θ,ha,_⟩ := g.charts t ht u
  have he := curvature_force h ha.here hc
  have hp := hm.pos (X t (P t*u))
  rw [bend,div_eq_iff (by positivity)] at he
  have hk := strip_positive g hc hf hR ⟨ht.1.le,ht.2⟩ u
  have hC := hm.cp
  apply le_of_sq_le_sq _ (by positivity)
  have hb : m (X t (P t*u)) ≤ (C+1)^2 :=
    (hm.upper _).trans (by nlinarith)
  nlinarith only [he,mul_le_mul_of_nonneg_right hb (sq_nonneg (k t u))]

theorem anchor {E : ℝ} {A : Domains} {z : Plane}
    (h : ShrinkingCircle m R A z E P X p) (hm : Bounds m C) (hc : Coefficient m D)
    (hf : flatOutside m R) (hR : 0 < R) (hg : Loss m R d) (hd : 0 < d)
    (g : AngleStrip m R P X L a k K) (hL : L < E) (ht : t ∈ Icc 0 L) :
    ∃ u ∈ Icc (0:ℝ) 1, 1 ≤ anchorScale C R d*k t u := by
  have hC := hm.cp
  have hπ : 0 < π*R := by positivity
  have hV : 0 < anchorScale C R d := by unfold anchorScale; positivity
  rcases ht.1.eq_or_lt with he|hp
  · subst t
    refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    rw [g.initial _ ⟨le_rfl,zero_le_one⟩,curvature_initial hc hf hR,
      ← mul_div_assoc,mul_one,le_div_iff₀ hR,one_mul]
    unfold anchorScale
    linarith [show 0 < 4*(C+1)*(π*R)/d by positivity]
  have ht' : t ∈ Ioo 0 E := ⟨hp,ht.2.trans_lt hL⟩
  obtain ⟨_,hP,hl⟩ := regular_length h hm hc hf hR hg hd ht'
  obtain ⟨F,V,U,hf₀⟩ := h.motion _ ht'
  have hgap := hg _ _ _ _ hf₀.loop
  by_contra! hh
  have he (s : ℝ) (hs : s ∈ Icc 0 (P t)) :
      ‖F s‖ ≤ 2*(C+1)/anchorScale C R d := by
    have hu : s/P t ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hs.1 hP.le,(div_le_iff₀ hP).mpr (by simpa using hs.2)⟩
    have hq := force_le_curvature hf₀ g hm hc hf hR ⟨hp,ht.2⟩ (s/P t)
    rw [mul_div_cancel₀ _ hP.ne'] at hq
    apply hq.trans
    rw [le_div_iff₀ hV]
    nlinarith only [mul_le_mul_of_nonneg_left (hh _ hu).le
      (show 0 ≤ 2*(C+1) by positivity)]
  have hv := intervalIntegral.integral_mono_on hP.le
    (hf₀.loop.cont.norm.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const he
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,← mul_div_assoc] at hv
  have h₁ := (le_div_iff₀ hV).mp (hgap.trans hv)
  have h₂ : d*anchorScale C R d=d*(1+R)+4*(C+1)*(π*R) := by
    unfold anchorScale
    field_simp
    <;> ring
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*(C+1) by positivity),
    show 0 < d*(1+R) by positivity,show 0 < 2*(C+1)*(π*R) by positivity]

#print axioms strip_before
#print axioms strip_positive
#print axioms force_le_curvature
#print axioms anchor

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
