import HourAInterpolation

/-!
Lemma 4.7, Sobolev branch. Replace the two rows in order. The
physical input to the Gram measurement is exactly W v. The norm of v
is the weighted norm used later in Proposition 4.1.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Filter Set
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Paper.SmoothRows (RowFamily)
open Helmholtz.Nontrapping.AngularRows (ColumnBound)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (band)

variable {v : Signal} {a b h C A K L D Q S k : ℝ}
    {r s w t : RowFamily} {e : ℕ → CircleL2}

theorem realTest.disk (hv : realTest v) (hl : 5/4 ≤ L) : onDisk L v := by
  filter_upwards [hv.2.2] with x hx
  exact fun h => hx (hl.trans h.le)

theorem realTest.plateau (hv : realTest v) {l : Plane → ℝ}
    (hl : ∀ x, ‖x‖ ≤ 5/4 → l x = 1) : ∀ᵐ x : Plane, v x ≠ 0 → l x = 1 := by
  filter_upwards [hv.2.2] with x hx
  exact fun h => hl x (le_of_not_gt (fun h' => h (hx h'.le)))

theorem waveBand_window (e : ℝ → ℝ) (a b : ℝ) (hh : 0 < h) :
    waveBand e a b h = window e a b h := by
  rw [waveBand,window,Real.sqrt_mul hh.le]
  rfl

def replCost (A K b C Q : ℝ) :=
  (2*Real.pi)⁻¹ * colCost A C * (K*b*C*Q)

theorem one_replacement (hA : SplitCost A) (ha : 0 ≤ A)
    (he : circleBasis e) (hh : 0 < h) (hu : h ≤ 1) (hk : 0 < k) (hb : h*k ≤ b)
    (hK : 0 ≤ K) (hc : 0 ≤ C) (hq : 0 ≤ Q)
    (hr : SobolevInput h k L K C Q r s)
    (ht : rowControl t C) (hcol : ColumnBound t (C*h^(1/2:ℝ)))
    (hv : realTest v) (rev : Bool) :
    ‖orderedInteraction rev (diskRow L s-diskRow L r) t v‖ ≤
       replCost A K b C Q*h^(3/2:ℝ)*qNorm v := by
  obtain ⟨m,n,u,w,d,R,q,hR,hn,ho,hs,hw,hu',hq',hsize,heq,hsup,hf⟩ := hr.data
  have hd := row_sub hr.smooth.1 hr.original.1
  have ht' := physical_transfer hk hR hn ho hs hw hu' hd hq' heq hsup hf
  have hm := sobolev_mass he hh hk hb hK hc hr.smooth.1.1
    (Eventually.of_forall hr.smooth.2) hd ht' hsize
  have hg := tested_quarter hA ha hh hu hc ht hcol hv
  have hb' := (mul_pos hh hk).trans_le hb
  have hv' := (norm_nonneg _).trans (qMass_norm v hv.1)
  have hj : 0 ≤ colCost A C := by unfold colCost; positivity
  refine (ordered_hs he (by positivity : 0 ≤ colCost A C*h^(1/16:ℝ)*qNorm v)
    (by positivity : 0 ≤ K*b*C*Q*h^(23/16:ℝ)) hd
    (multiply_size ht.1.1 hc (Eventually.of_forall ht.2) v).1 hg hm rev).trans_eq ?_
  rw [show (3/2:ℝ) = 1/16+23/16 by norm_num,Real.rpow_add hh]
  unfold replCost
  ring

theorem both_replacements (hA : SplitCost A) (ha : 0 ≤ A)
    (he : circleBasis e) (hh : 0 < h) (hu : h ≤ 1) (hk : 0 < k) (hb : h*k ≤ b)
    (hK : 0 ≤ K) (hc : 0 ≤ C) (hq : 0 ≤ Q)
    (hr : SobolevInput h k L K C Q r s) (hw : SobolevInput h k L K C Q w t)
    (hcol : ColumnBound (diskRow L r) (C*h^(1/2:ℝ)))
    (hcol' : ColumnBound (diskRow L t) (C*h^(1/2:ℝ)))
    (hl : 5/4 ≤ L) (hv : realTest v) :
    ‖interaction s t v - interaction r w v‖ ≤
      2*replCost A K b C Q*h^(3/2:ℝ)*qNorm v := by
  rw [disk_interaction (hv.disk hl) s t,disk_interaction (hv.disk hl) r w,
    interaction_change hr.smooth hr.original hw.smooth.1 hw.original.1]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add
    (one_replacement hA ha he hh hu hk hb hK hc hq hr hw.smooth hcol' hv false)
    (one_replacement hA ha he hh hu hk hb hK hc hq hw hr.original hcol hv true)).trans_eq
      (by ring)

/-- Each pair of measured rows has its own angular test, but all
patches in the same family use a common scale and bound. -/
structure GramBranch (F W : LongChain.Op) (a b h : ℝ) where
  M : Signal →L[ℂ] BandData a b
  N : Signal →L[ℂ] BandData a b
  m : Plane → ℝ
  n : Plane → ℝ
  l : Plane → ℝ
  κ : SpatialKernel
  χ : ℝ → ℝ
  s : ResolvingRows
  t : ResolvingRows
  H : ℝ
  hm : ∀ x, 0 < m x
  hn : ∀ x, 0 < n x
  hw : ActsBy W (fun x => ((Real.sqrt (m x*n x):ℝ):ℂ)⁻¹)
  hl : ∀ x, ‖x‖ ≤ 5/4 → l x = 1
  hχ : Continuous χ
  hN : measuresRows χ (inputRows h κ l m n s t) N
  hc : Continuous (bandProfile χ (inputRows h κ l m n s t))
  hb : ∀ z, ‖bandProfile χ (inputRows h κ l m n s t) z‖ ≤ H
  gram : F = gramOperator h M N

namespace GramBranch
variable {F W : LongChain.Op} (G : GramBranch F W a b h)
  {u w : ResolvingRows}

theorem input (hv : realTest v) : ∀ᵐ E ∂bandMeasure a b,
    G.N (W v) E = (G.χ E:ℂ) • fieldData G.s G.t v (Real.sqrt E/h) := by
  have hf : contrastInput G.m G.n (W v) v := by
    filter_upwards [G.hw v] with x hx
    rw [hx,div_eq_inv_mul]
  exact physical_input G.hm G.hn hf (hv.plateau G.hl) (hv.disk le_rfl) G.hN G.hc G.hb

theorem measured {J B : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hd : 0 ≤ D)
    (hj : 0 ≤ J) (hk : 0 ≤ K) (hM : ‖G.M‖ ≤ 4*Real.pi*h*K)
    (hχ : ∀ E ∈ Icc (a^2) (b^2), |G.χ E| ≤ D)
    (hg : ContinuousOn (fieldData u w v) (Ioi 0))
    (hB : measuredCost K a b D J ≤ B)
    (hv : realTest v)
    (hrep : ∀ k ∈ Icc (a/h) (b/h),
      ‖fieldData G.s G.t v k-fieldData u w v k‖ ≤ J*h^(3/2:ℝ)*qNorm v) :
    ‖F (W v)‖ ≤ B*Real.sqrt h*(window (dataError u w v) a b h + qNorm v) := by
  have hs := (norm_nonneg _).trans (qMass_norm v hv.1)
  have hy : ∀ᵐ E ∂bandMeasure a b, ‖G.N (W v) E -
      (G.χ E:ℂ) • fieldData u w v (Real.sqrt E/h)‖ ≤ D*(J*h^(3/2:ℝ)*qNorm v) := by
    have he : ∀ᵐ E ∂bandMeasure a b, E ∈ Icc (a^2) (b^2) := ae_restrict_mem measurableSet_Icc
    filter_upwards [G.input hv,he] with E heq hE
    rw [heq,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hχ _ hE) (hrep _ (wave_range ha hh hab hE)) (norm_nonneg _) hd
  have he := measured_residual ha hab hh hd hj hs hk hM G.hχ hχ hg
    (data_integrable ha hh hg b) (fun k _ => le_abs_self _) hy
  rw [waveBand_window _ _ _ hh,← Real.sqrt_eq_rpow] at he
  rw [G.gram,project_gram]
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
    (Real.sqrt_nonneg _)) (add_nonneg (window_nonneg _ _ _ _) hs))

theorem sobolev {B P : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hu : h ≤ 1)
    (hA : SplitCost A) (ha' : 0 ≤ A) (hd : 0 ≤ D) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (he : circleBasis e) (hl : 5/4 ≤ L)
    (hM : ‖G.M‖ ≤ 4*Real.pi*h*K)
    (hχ : ∀ E ∈ Icc (a^2) (b^2), |G.χ E| ≤ D)
    (hg : ContinuousOn (fieldData u w v) (Ioi 0))
    (hB : measuredCost K a b D (2*replCost A P b C Q) ≤ B)
    (hv : realTest v)
    (hrows : ∀ k ∈ Icc (a/h) (b/h),
      SobolevInput h k L P C Q (u k) (G.s k) ∧ SobolevInput h k L P C Q (w k) (G.t k) ∧
      ColumnBound (diskRow L (u k)) (C*h^(1/2:ℝ)) ∧
      ColumnBound (diskRow L (G.t k)) (C*h^(1/2:ℝ))) :
    ‖F (W v)‖ ≤ B*Real.sqrt h*(window (dataError u w v) a b h + qNorm v) := by
  have hb := ha.trans_le hab
  refine G.measured ha hab hh hd (by unfold replCost colCost; positivity :
    0 ≤ 2*replCost A P b C Q) hk hM hχ hg hB hv ?_
  intro k hk'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hrows k hk'
  have hk'' := (div_pos ha hh).trans_le hk'.1
  exact both_replacements hA ha' he hh hu hk''
    (by rw [mul_comm]; exact (le_div_iff₀ hh).mp hk'.2) hp hc hq h₁ h₂ h₃ h₄ hl hv

end GramBranch
end Helmholtz.Nontrapping.ShellGain
end
