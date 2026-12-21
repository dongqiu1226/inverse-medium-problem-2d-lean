import Helmholtz.P1S4Range

/-! Lemma 4.4, C. Substitute the smoothed medium only after taking
the full momentum derivative. The estimate uses just the j=1
coefficient budget and the compact range for the two values. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.ShortSymbol
open Helmholtz.P1S4Momentum Helmholtz.Interfaces
open scoped ContDiff
namespace Helmholtz.P1S4Joint

def point (m n : Plane → ℝ) (ζ x : Plane) : Space := (((m x,n x),x),ζ)

theorem point_bound {m n : Plane → ℝ} {B : ℝ} (ζ x : Plane) (hb : 1 ≤ B)
    (hm : DifferentiableAt ℝ m x) (hn : DifferentiableAt ℝ n x)
    (hu : ‖fderiv ℝ m x‖ ≤ B) (hv : ‖fderiv ℝ n x‖ ≤ B) :
    DifferentiableAt ℝ (point m n ζ) x ∧ ‖fderiv ℝ (point m n ζ) x‖ ≤ B := by
  have hd := ((hm.hasFDerivAt.prodMk hn.hasFDerivAt).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) x)).prodMk (hasFDerivAt_const (𝕜 := ℝ) ζ x)
  refine ⟨hd.differentiableAt,?_⟩
  rw [show fderiv ℝ (point m n ζ) x = _ from hd.fderiv]
  simp only [ContinuousLinearMap.opNorm_prod,Prod.norm_def,norm_zero,
    ContinuousLinearMap.norm_id]
  exact max_le (max_le (max_le hu hv) hb) (zero_le_one.trans hb)

theorem substitute {m n : Plane → ℝ} {F : Space → ℝ} {C B : ℝ}
    (j : ℕ) (ζ x : Plane) (hb : 1 ≤ B)
    (hm : DifferentiableAt ℝ m x) (hn : DifferentiableAt ℝ n x)
    (hu : ‖fderiv ℝ m x‖ ≤ B) (hv : ‖fderiv ℝ n x‖ ≤ B)
    (hd : ContDiffAt ℝ ∞ F (point m n ζ x))
    (hh : ‖fderiv ℝ (moment j F) (point m n ζ x)‖ ≤ C) :
    DifferentiableAt ℝ (fun y => moment j F (point m n ζ y)) x ∧
    ‖fderiv ℝ (fun y => moment j F (point m n ζ y)) x‖ ≤ C*B := by
  obtain ⟨hq,hb'⟩ := point_bound ζ x hb hm hn hu hv
  have h := (smooth_moment hd j).differentiableAt (by simp)
  refine ⟨h.comp x hq,?_⟩
  change ‖fderiv ℝ (moment j F ∘ point m n ζ) x‖ ≤ C*B
  rw [fderiv_comp x h hq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hh hb' (norm_nonneg (fderiv ℝ (point m n ζ) x))
      ((norm_nonneg (fderiv ℝ (moment j F) (point m n ζ x))).trans hh))

theorem derivatives {m n : ℝ → Plane → ℝ} {F : Space → ℝ}
    (hm : Smoothing m) (hn : Smoothing n)
    {K : Set (Plane × Plane)} (hK : IsCompact K)
    (hF : ∀ q : Space, (q.1.2,q.2) ∉ K → F q = 0)
    (h : ∀ q ∈ positive, ContDiffAt ℝ ∞ F q) :
    UniformDerivatives (fun h x ζ => F (point (m h) (n h) ζ x)) := by
  obtain ⟨c,M,hc,_,h₁⟩ := hm.1
  obtain ⟨d,N,hd,_,h₂⟩ := hn.1
  obtain ⟨P,_,h₃⟩ := hm.2.2 1 le_rfl
  obtain ⟨Q,_,h₄⟩ := hn.2.2 1 le_rfl
  let B := max (max P Q) 1
  have hb : 1 ≤ B := le_max_right _ _
  let S := Icc c M ×ˢ Icc d N
  have hpos : ∀ u ∈ S, 0 < u.1 ∧ 0 < u.2 :=
    fun _ hu => ⟨hc.trans_le hu.1.1,hd.trans_le hu.2.1⟩
  intro j
  obtain ⟨C,hC,hU⟩ := uniform (isCompact_Icc.prod isCompact_Icc) hpos hK hF h j
  refine ⟨C*B,mul_pos hC (zero_lt_one.trans_le hb),?_⟩
  filter_upwards [h₁,h₂,h₃,h₄] with t ht₁ ht₂ ht₃ ht₄ x ζ
  let p := point (m t) (n t) ζ x
  have hp : p.1.1 ∈ S := ⟨ht₁.2 x,ht₂.2 x⟩
  have hp' := h p (hpos _ hp)
  have hP : ‖fderiv ℝ (m t) x‖ ≤ P := by simpa using ht₃ x
  have hQ : ‖fderiv ℝ (n t) x‖ ≤ Q := by simpa using ht₄ x
  have hu := hP.trans ((le_max_left P Q).trans (le_max_left _ (1:ℝ)))
  have hv := hQ.trans ((le_max_right P Q).trans (le_max_left _ (1:ℝ)))
  obtain ⟨ha,hb'⟩ := hU p hp
  obtain ⟨hdiff,hbound⟩ := substitute j ζ x hb (ht₁.1.differentiable (by simp) x)
    (ht₂.1.differentiable (by simp) x) hu hv hp' hb'
  refine ⟨?_,hdiff,ha.trans (le_mul_of_one_le_right hC.le hb),hbound⟩
  exact hp'.comp ζ (show ContDiffAt ℝ ∞ (fun ξ => (p.1,ξ)) ζ by fun_prop)

#print axioms point_bound
#print axioms substitute
#print axioms derivatives
end Helmholtz.P1S4Joint
end
