import HourDCircle
import CoFieldGain

/-!
§4.5 for the two measured factors. The fixed support radius is 3/2.
Use interior regularity on B_{L+1}, so that the embedding is evaluated
on B_L. Work with the original and smoothed columns simultaneously.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Nontrapping.AngularRows (ColumnBound)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
namespace Helmholtz.HourD

structure RowGains (h L C : ℝ) (r s : RowFamily) : Prop where
  original : rowControl (diskRow L r) C
  smooth : rowControl (diskRow L s) C
  oldColumn : ColumnBound (diskRow L r) (C*h^(1/2:ℝ))
  newColumn : ColumnBound (diskRow L s) (C*h^(1/2:ℝ))
  deltaColumn : ColumnBound (diskRow L s - diskRow L r) (C*h^(23/16:ℝ))
  deltaRow : rowControl (diskRow L s - diskRow L r) (C*h^(7/16:ℝ))

variable {G : Set Medium} {D : Operators} {a b L h S k k₀ A B C Q M P d : ℝ}
  {n m : Medium} {u v : Total} {r s : RowFamily}

theorem enlarge_column {C C' : ℝ} (hc : 0 ≤ C) (he : C ≤ C')
    (hr : ColumnBound r C) : ColumnBound r C' := by
  intro g
  exact ⟨(hr g).1,(hr g).2.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hc he 2) (sq_nonneg _))⟩

theorem enlarge_control {C C' : ℝ} (he : C ≤ C') (hr : rowControl r C) : rowControl r C' :=
  ⟨hr.1,fun x => (hr.2 x).trans he⟩

theorem RowGains.mono {C' : ℝ} (hg : RowGains h L C r s) (hh : 0 < h)
    (hc : 0 ≤ C) (he : C ≤ C') : RowGains h L C' r s := by
  have hu (α : ℝ) := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hh.le α)
  exact ⟨enlarge_control he hg.original,enlarge_control he hg.smooth,
    enlarge_column (by positivity) (hu _) hg.oldColumn,
    enlarge_column (by positivity) (hu _) hg.newColumn,
    enlarge_column (by positivity) (hu _) hg.deltaColumn,enlarge_control (hu _) hg.deltaRow⟩

theorem column_at_scale (hc : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ C)
    (ha : 0 < a) (hh : 0 < h) (hk : 0 < k) (hk₀ : k₀ ≤ k) (hl : a ≤ h*k)
    (hn : n ∈ G) (hL : L < S) (hr : boundedRow (diskRow L (D.r n k))) :
    ColumnBound (diskRow L (D.r n k)) (2*π*(C/Real.sqrt a)*h^(1/2:ℝ)) := by
  have hC := hb.nonneg
  have he : C/Real.sqrt k ≤ (C/Real.sqrt a)*h^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
      mul_assoc,← Real.sqrt_mul hh.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) hC
  rw [mul_assoc (2*π)]
  apply disk_columns (fun x _ => hc.angular n hn k hk x) hr (by positivity)
  intro g
  exact ⟨D.V n k g,cut_agrees (hc.cut n hn k hk) hL g,((D.V n k).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right ((hb.synthesis n hn k hk₀).trans he) (norm_nonneg g))⟩

theorem difference_columns (hh : 0 < h)
    (hs : ∀ x, anglesOf v s x) (hr : ∀ x, anglesOf u r x)
    (hs' : boundedRow (diskRow L s)) (hr' : boundedRow (diskRow L r))
    (hb : ∀ g, scaledH2 (L+1) h (differenceWave u v g) (B*h^(23/16:ℝ)*‖g‖)) :
    ColumnBound (diskRow L s-diskRow L r) (2*π*B*h^(23/16:ℝ)) := by
  intro g
  obtain ⟨f,Y,Z,hf,_,_,_,hz⟩ := hb g
  have hf' : ‖f‖ ≤ B*h^(23/16:ℝ)*‖g‖ := by
    refine le_trans ?_ hz
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  have ha : agreesOn (differenceWave u v g) f L := by
    filter_upwards [hf] with x hx hy
    exact hx (by linarith)
  have hd := row_sub hs' hr'
  refine ⟨column_integrable hd g,(disk_difference (fun x _ => hs x) (fun x _ => hr x)
    hd ha).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hf' 2) (sq_nonneg _)).trans_eq ?_
  ring

def rowCost (a B C H P : ℝ) :=
  B + 2*π*P*H + 2*π*(C/Real.sqrt a) + 2*π*H

theorem row_gains (hc : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ C)
    (he : ∀ n ∈ G, Eligible d n) (hn : n ∈ G) (hm : m ∈ G)
    (ha : 0 < a) (hh : 0 < h) (hu : h ≤ 1) (hk : 0 < k) (hk₀ : k₀ ≤ k)
    (hl : a ≤ h*k) (ht : h*k ≤ b) (hL : 3/2 ≤ L) (hS : L+1+1 < S)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hM : ∀ x, |n x| ≤ M) (hp : sourcePrior n m h Q)
    (hi : flatInterior (L+1) A) (he' : scaledEmbedding (L+1) P)
    (hs : ∀ x, ‖x‖ ≤ L → ‖D.r m k x‖ ≤ B) :
    let H := gainH2 A M b C (sourceCost Q C B a)
    RowGains h L (rowCost a B C H P) (D.r n k) (D.r m k) := by
  let H := gainH2 A M b C (sourceCost Q C B a)
  have hC := hb.nonneg
  have hJ : 0 ≤ sourceCost Q C B a := sourceCost_nonneg hQ hC hB
  have hM' := (abs_nonneg _).trans (hM 0)
  have hb' := (mul_pos hh hk).trans_le ht
  have hH : 0 ≤ H := by unfold H gainH2; positivity
  have hL' : L < S := by linarith
  have hS' : 3/2 < S := hL.trans_lt hL'
  have hn' := he n hn
  have hm' := he m hm
  have htu := hc.total n hn k hk
  have htv := hc.total m hm k hk
  have hr := hc.angular n hn k hk
  have hw := hc.angular m hm k hk
  have hf := field_gain hh hu hk ha hl ht hC hB hQ hA hP
    hn'.1.continuous hm'.1.continuous hM hn'.2.2 hm'.2.2 htu htv
    (hb.restriction n hn k hk₀ _ _ hS' hS) (hb.resolvent n hn k hk₀)
    (cut_agrees (hc.cut m hm k hk) hS') (hb.synthesis m hm k hk₀)
    (fun x hx => ⟨hw x,hs x (hx.trans hL)⟩) hp hi he'
  have hd (x) (hx : ‖x‖ ≤ L) (g) :
      ‖synthesisValue (D.U m k) g x-synthesisValue (D.U n k) g x‖ ≤
        P*H*h^(7/16:ℝ)*‖g‖ :=
    (hf g).2 x (by linarith)
  have hrough (x) (hx : ‖x‖ ≤ L) : ‖D.r n k x‖ ≤ B+2*π*P*H := by
    have hu' := row_dual_difference (hw x) (hr x)
      (by positivity : 0 ≤ P*H*h^(7/16:ℝ)) (hd x hx)
    rw [norm_sub_rev] at hu'
    have hz := mul_le_of_le_one_right (by positivity : 0 ≤ P*H)
      (Real.rpow_le_one hh.le hu (by norm_num : (0:ℝ) ≤ 7/16))
    have hz' := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*π)
    linarith [norm_sub_norm_le (D.r n k x) (D.r m k x),hs x hx]
  have ho : rowControl (diskRow L (D.r n k)) (B+2*π*P*H) :=
    disk_bounded (row_measurable htu hr) (by positivity) hrough
  have hs' : rowControl (diskRow L (D.r m k)) B :=
    disk_bounded (row_measurable htv hw) hB hs
  have hcol := column_at_scale hc hb ha hh hk hk₀ hl hn hL' ho.1
  have hcol' := column_at_scale hc hb ha hh hk hk₀ hl hm hL' hs'.1
  have hδ := difference_columns (B := H) hh hw hr hs'.1 ho.1 (fun g => by
    simpa only [mu,show (1:ℝ)+7/16 = 23/16 by norm_num] using (hf g).1)
  have hδ' := difference_row hh (mul_nonneg hP hH) (fun x _ => hw x)
    (fun x _ => hr x) hs'.1 ho.1 hd
  have h₀ : 0 ≤ 2*π*(C/Real.sqrt a) := by positivity
  have h₁ : 0 ≤ 2*π*P*H := by positivity
  have h₂ : 0 ≤ 2*π*H := by positivity
  change RowGains h L (rowCost a B C H P) _ _
  unfold rowCost
  exact ⟨enlarge_control (by linarith) ho,enlarge_control (by linarith) hs',
    enlarge_column (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hcol,
    enlarge_column (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hcol',
    enlarge_column (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hδ,
    enlarge_control (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hδ'⟩

#print axioms column_at_scale
#print axioms row_gains
end Helmholtz.HourD
end
