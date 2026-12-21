import HourComplementGain

/- Transfer the estimate on the dual jump to a local L² estimate
for all Herglotz superpositions. The projection onto the disk can
be removed from the second slot because the synthesis already
takes its values in this disk. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Real InnerProduct ComplexConjugate Topology ContDiff
open Helmholtz.HourD (Operators PhysicalCuts)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball)
open Helmholtz.P1S4Actual (Pure fixedOp)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.Radial.Circle (CircleL2)
variable {Y : Radial.Profile} {D : Operators} {G : Set (Plane → ℝ)}
    {a b S T k₀ d A h E k C : ℝ} {B : Symbol}
    {χ «ω» : ℝ → ℝ} {m : ℝ → Plane → ℝ} {u : Plane → ℝ}

theorem test_identity (hc : PhysicalCuts D G S) (hg : u ∈ G) (hk : 0 < k)
    (w : Weights u) (B : Symbol) (h : ℝ) (g : Signal) (hi : Inside 3 g) (v : CircleL2) :
    inner ℂ (traceRow (D.V u k) (w.T (defectTest S h B g))) v =
      ((2*π:ℝ):ℂ) * inner ℂ g (restrictDisk 3
        (w.T (D.V u k v) - fixedOp B h (w.T (D.V u k v)))) := by
  have hm : Inside S (D.V u k v) := by
    filter_upwards [hc.cut u hg k hk v] with x hx hn
    exact hx.trans (indicator_of_notMem hn _)
  have he : restrictDisk S (w.T (D.V u k v)) = w.T (D.V u k v) := by
    apply Lp.ext
    filter_upwards [restrictDisk_ae S (w.T (D.V u k v)),hm.root w] with x hx hv
    by_cases hp : x ∈ ball S
    · exact hx.trans (indicator_of_mem hp _)
    exact hx.trans ((indicator_of_notMem hp _).trans (hv hp).symm)
  rw [traceRow,inner_smul_left,Complex.conj_ofReal,adjoint_inner_left,
    spatial_symmetric w.root,defect_pair,he,hi.test]

theorem test_transfer (hc : PhysicalCuts D G S) (hg : u ∈ G) (hk : 0 < k)
    (w : Weights u) (hC : 0 ≤ C)
    (ht : ∀ g : Signal, Inside 3 g →
      ‖traceRow (D.V u k) (w.T (defectTest S h B g))‖ ≤ C*‖g‖) (v : CircleL2) :
    ‖restrictDisk 3 (w.T (D.V u k v) - fixedOp B h (w.T (D.V u k v)))‖ ≤ C*‖v‖ := by
  let g := restrictDisk 3 (w.T (D.V u k v) - fixedOp B h (w.T (D.V u k v)))
  have hi : Inside 3 g := disk_restrict _ _
  by_cases hz : g = 0
  · change ‖g‖ ≤ _
    rw [hz,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    _ = ‖inner ℂ g g‖ := by
      change ‖g‖*‖g‖ = ‖inner ℂ g g‖
      rw [inner_self_eq_norm_sq_to_K,← sq] <;> simp
    _ ≤ (2*π)*‖inner ℂ g g‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
    _ = ‖inner ℂ (traceRow (D.V u k) (w.T (defectTest S h B g))) v‖ := by
      rw [test_identity hc hg hk w B h g hi v,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
    _ ≤ C*‖g‖*‖v‖ := (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (ht _ hi) (norm_nonneg _))
    _ = _ := by ring

theorem complement_gain (P : Physics Y G D S k₀ A d) (H : Band χ «ω» a b T)
    (X : Exit m χ «ω» S T) (hm : Smoothing m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (hs : 4 ≤ S) (hb : Pure B) (hl : Localization m χ T S B) (n : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ w : Weights (m h), ∀ E ∈ Icc (a^2) (b^2), χ E = 1 →
      ∀ g : CircleL2, let v := w.T (D.V (m h) (Real.sqrt E/h) g);
                     ‖restrictDisk 3 (v - fixedOp B h v)‖ ≤ Z*h^n*‖g‖ := by
  obtain ⟨Z,hZ,hz⟩ := trace_gain P H X hm hg hs hb hl n
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hz,hg,self_mem_nhdsWithin] with s ht hu hh w E he hχ g
  have hp : 0 < s := hh
  have hk := (div_pos H.pos hp).trans_le (wave_range H.pos hp H.order he).1
  exact test_transfer P.cuts hu.2 hk w (mul_nonneg hZ (pow_nonneg hp.le n)) (ht w E he hχ) g
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
