import CnClassical
import BentLine
import ExteriorMotion

/-! Appendix A. Convexity at infinity for the conformal metric.
Grayson, Shortening embedded curves, Ann. of Math. 129 (1989), Theorem 0.1.
We allow arbitrary affine speed and only impose the geodesic equation on
the interior of a single segment. Constant segments are included. -/
noncomputable section
open Set Filter Metric
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding (Fn)
open Helmholtz.Concentration.Shortening.Rounding.Mollify (acceleration)
namespace Helmholtz.Main.FlatEnd

def ConvexRegion (m : Fn) (D : Set Plane) : Prop :=
  ∀ (X V : ℝ → Plane) (a b : ℝ), ContinuousOn X (Icc a b) →
    (∀ t ∈ Ioo a b, HasDerivAt X (V t) t ∧ HasDerivAt V (acceleration m (X t) (V t)) t) →
    X a ∈ D → X b ∈ D → ∀ t ∈ Icc a b, X t ∈ D

def hull (m : Fn) (S : Set Plane) :=
  ⋂₀ {D : Set Plane | IsClosed D ∧ ConvexRegion m D ∧ S ⊆ D}

variable {m : Fn} {X V : ℝ → Plane} {R r a b t : ℝ}

theorem straight (hf : flatOutside m R) (hr : 0 < r)
    (h : ∀ s ∈ ball t r, R < ‖X s‖ ∧ HasDerivAt X (V s) s ∧
      HasDerivAt V (acceleration m (X s) (V s)) s)
    {u : ℝ} (hu : u ∈ ball t r) : X u = X t + (u-t) • V t := by
  have hv (s : ℝ) (hs : s ∈ ball t r) : HasDerivAt V 0 s := by
    obtain ⟨hx,_,hw⟩ := h s hs
    have he := force_inner m (X s) (force m (X s))
    rw [real_inner_self_eq_norm_sq,hf.deriv hx,ContinuousLinearMap.zero_apply,mul_zero] at he
    have hz : force m (X s) = 0 := norm_eq_zero.mp (by nlinarith)
    simpa [acceleration,hz] using hw
  let g := fun s : ℝ => X s - (s-t) • V t
  have hg (s : ℝ) (hs : s ∈ ball t r) : HasDerivAt g 0 s := by
    have hx := (h s hs).2.1
    rw [flat_on_ball hr hv hs] at hx
    have hl : HasDerivAt (fun y => (y-t) • V t) (V t) s := by
      simpa using (((hasDerivAt_id' s).sub_const t).smul_const (V t))
    have hd := hx.sub hl
    rw [sub_self] at hd
    exact hd
  have he := flat_on_ball hr hg hu
  simp only [g,sub_self,zero_smul,sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

/-- The first maximizer cannot have an exterior neighborhood on which the
geodesic is a straight line, even if the velocity at the maximizer vanishes. -/
theorem convex_ball_end (hf : flatOutside m R) :
    ConvexRegion m (closedBall 0 R) := by
  intro X V a b hX h ha hb u hu
  simp only [mem_closedBall,dist_zero_right] at ha hb ⊢
  by_contra! hbad
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨u,hu⟩ hX.norm
  let S := {x ∈ Icc a b | ‖X x‖ = ‖X v‖}
  have hc : IsCompact S := by
    exact isCompact_Icc.of_isClosed_subset
      (hX.norm.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x:=‖X v‖)))
      inter_subset_left
  obtain ⟨t,ht,hfirst⟩ := hc.exists_isMinOn ⟨v,hv,rfl⟩ continuousOn_id
  change t ∈ Icc a b ∧ ‖X t‖ = ‖X v‖ at ht
  have hhi : R < ‖X t‖ := (hbad.trans_le (hm hu)).trans_eq ht.2.symm
  have hl : a < t := ht.1.1.lt_of_ne (by intro e; rw [← e] at hhi; linarith)
  have hr : t < b := ht.1.2.lt_of_ne (by intro e; rw [e] at hhi; linarith)
  have ht' : t ∈ Ioo a b := ⟨hl,hr⟩
  have hn : ContinuousAt (fun s => ‖X s‖) t := (h t ht').1.continuousAt.norm
  obtain ⟨r,hp,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Ioo_mem_nhds hl hr) (hn (Ioi_mem_nhds hhi)))
  have loc (s) (hs : s ∈ ball t r) :
      R < ‖X s‖ ∧ HasDerivAt X (V s) s ∧ HasDerivAt V (acceleration m (X s) (V s)) s :=
    ⟨(hsub hs).2,h s (hsub hs).1⟩
  have hx : t+r/2 ∈ ball t r := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hy : t-r/2 ∈ ball t r := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have h₁ : ‖X (t+r/2)‖ ≤ ‖X t‖ := (hm (Ioo_subset_Icc_self (hsub hx).1)).trans_eq ht.2.symm
  have h₂ : ‖X (t-r/2)‖ < ‖X t‖ := by
    have hh := Ioo_subset_Icc_self (hsub hy).1
    refine ((hm hh).trans_eq ht.2.symm).lt_of_ne ?_
    intro he
    have hh' : t ≤ t-r/2 := hfirst (show t-r/2 ∈ S from ⟨hh,he.trans ht.2⟩)
    linarith
  rw [straight hf hp loc hx,show t+r/2-t = r/2 by ring] at h₁
  rw [straight hf hp loc hy,show t-r/2-t = -(r/2) by ring,neg_smul,← sub_eq_add_neg] at h₂
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₄ := pow_lt_pow_left₀ h₂ (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  linarith only [h₃,h₄,norm_parallelogram (X t) ((r/2) • V t),sq_nonneg ‖(r/2) • V t‖]

theorem compact_hull (hf : flatOutside m R) (S : Set Plane) (hs : IsCompact S) :
    IsCompact (hull m S) := by
  obtain ⟨L,hL⟩ := hs.isBounded.subset_closedBall (0:Plane)
  have hd : IsClosed (hull m S) := isClosed_sInter (fun _ h => h.1)
  have he : flatOutside m (max R L) := fun x hx => hf x ((le_max_left _ _).trans_lt hx)
  exact (isCompact_closedBall (0:Plane) (max R L)).of_isClosed_subset hd
    (sInter_subset_of_mem (show closedBall (0:Plane) (max R L) ∈
      {D : Set Plane | IsClosed D ∧ ConvexRegion m D ∧ S ⊆ D} from
      ⟨isClosed_closedBall,convex_ball_end he,hL.trans (closedBall_subset_closedBall (le_max_right _ _))⟩))

open Helmholtz.Concentration.Shortening (Family)
open Helmholtz.Concentration.Shortening.Rounding.Evolution
open scoped ContDiff

/-- The endpoint in Grayson's finite-time alternative gives the (weaker)
diameter conclusion used in the paper. -/
theorem diameter_of_contraction {E : ℝ} {Y : Family} {p : Plane} (hE : 0 < E)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] E, ∀ u, ‖Y t u - p‖ < ε) :
    smallDiameter Y E := by
  intro ε hε
  have ht : ∀ᶠ t in 𝓝[<] E, t ∈ Ioo 0 E := Ioo_mem_nhdsLT hE
  obtain ⟨t,ht',hr⟩ := (ht.and (h (ε/2) (half_pos hε))).exists
  refine ⟨t,⟨ht'.1.le,ht'.2⟩,?_⟩
  intro u v
  have hb := norm_sub_le (Y t u-p) (Y t v-p)
  rw [sub_sub_sub_cancel_right] at hb
  linarith [hr u,hr v]

/-- Grayson (1989), Theorem 0.1, in smooth angular coordinates of constant
metric speed. The normal evolution plus tangential reparametrization is
an external classical input. No Euclidean end is assumed by that input.
The compact-hull test is proved above for every Euclidean end. -/
theorem surface_of_grayson
    (flow : ∀ m : Fn, ContDiff ℝ ∞ m → (∀ x, 0 < m x) →
      (∀ K : Set Plane, IsCompact K → IsCompact (hull m K)) →
      ∀ γ : ℝ → Plane, Embedded γ → ∀ L : ℝ, 0 < L →
      (∀ u, m (γ u)*‖deriv γ u‖^2 = (2*L)^2) →
      ∃ (I : Set ℝ) (Y : Family) (P : ℝ → ℝ), Running I ∧ Y 0 = γ ∧
        Classical I Y ∧ ShorteningLaw m I Y P ∧
        (I = Ici 0 ∨ ∃ (E : ℝ) (p : Plane), 0 < E ∧ I = Ico 0 E ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] E, ∀ u, ‖Y t u - p‖ < ε)) :
    SurfaceTheorem := by
  rintro m hm hp ⟨R,hf⟩ γ hγ L hL hs
  obtain ⟨I,Y,P,hI,hy,hc,hl,he⟩ := flow m hm hp (compact_hull hf) γ hγ L hL hs
  refine ⟨I,Y,P,hI,hy,hc,hl,?_⟩
  rcases he with immortal | ⟨E,p,he,hi,contract⟩
  · exact Or.inl immortal
  exact Or.inr ⟨E,he,hi,fun _ => diameter_of_contraction he contract⟩

#print axioms surface_of_grayson

#print axioms convex_ball_end
#print axioms compact_hull
end Helmholtz.Main.FlatEnd
end
