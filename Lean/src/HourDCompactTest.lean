import HourDCircle
import CoPhysicalPatch
import CoWindowSides

/-!
Compact rows for Lemma 4.5. The Banach–Steinhaus bound here only
serves to make a Bochner integral well defined at *one* frequency.
It is discarded before deriving estimates uniform in h.
-/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Real Topology ComplexConjugate ContDiff
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (angle_value)
open Helmholtz.Paper.SmoothRows
namespace Helmholtz.HourD

variable {n : Medium} {k h : ℝ} {U : Total} {r : RowFamily} {K : Set Plane}
    {p : Sym} {κ : Kernel} {x : Plane}

theorem compact_mass (hK : IsCompact K) (ht : totalSolution n k U)
    (hr : ∀ x, anglesOf U r x) :
    ∃ B : ℝ, ∀ y ∈ K, ‖r y‖ ≤ B := by
  let T (x : K) := innerSL ℂ (r x)
  have hpt (g : CircleL2) : ∃ B : ℝ, ∀ x : K, ‖T x g‖ ≤ B := by
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
      (continuous_const.mul (ht g).1 :
        Continuous (fun y => ((2*π:ℝ):ℂ)*synthesisValue U g y)).continuousOn
    refine ⟨B,fun x => ?_⟩
    change ‖inner ℂ (r x) g‖ ≤ B
    rw [angle_value (hr x)]
    exact hB x x.property
  obtain ⟨B,hB⟩ := banach_steinhaus hpt
  exact ⟨B,fun y hy => by simpa only [T,innerSL_apply_norm] using hB ⟨y,hy⟩⟩

theorem weighted_integral {g : Plane → ℂ} (hc : Continuous g) (hs : HasCompactSupport g)
    (hn : Continuous n) (ht : totalSolution n k U) (hr : ∀ x, anglesOf U r x) :
    Integrable (fun y => conj (g y) • weighted n r y) := by
  obtain ⟨B,hB⟩ := compact_mass (K := tsupport g) hs ht hr
  have hm : Continuous (fun y => Real.sqrt (n y)) := hn.sqrt
  have hi : Integrable (fun y => g y * (Real.sqrt (n y):ℂ)) :=
    compact_integrable hc hs (Complex.continuous_ofReal.comp hm)
  refine (hi.norm.mul_const B).mono' ((Complex.continuous_conj.comp hc).aestronglyMeasurable.smul
    (hm.aestronglyMeasurable.smul (row_measurable ht hr))) ?_
  filter_upwards with y
  by_cases hy : g y = 0
  · simp [hy]
  rw [weighted,norm_smul,Complex.norm_conj,norm_smul,norm_mul,Complex.norm_real,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB y (subset_closure hy)) (by positivity)

theorem compact_slice (hp : compactSymbol p) (x : Plane) :
    Continuous (fun ξ : Plane => (p (x,ξ):ℂ)) ∧
    HasCompactSupport (fun ξ : Plane => (p (x,ξ):ℂ)) := by
  refine ⟨Complex.continuous_ofReal.comp
    (hp.1.continuous.comp (continuous_const.prodMk continuous_id)),?_⟩
  have hk := (show IsCompact (tsupport p) from hp.2).image continuous_snd
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hk.isClosed
  intro ξ hξ
  exact ⟨(x,ξ),subset_closure (fun he => hξ (by simp [he])),rfl⟩

theorem phase_integral (hp : compactSymbol p) (h : ℝ) (x y : Plane) :
    Integrable (fun ξ : Plane => phaseFactor h x y ξ * (p (x,ξ):ℂ)) := by
  obtain ⟨hc,hs⟩ := compact_slice hp x
  simp_rw [mul_comm (phaseFactor h x y _)]
  exact compact_integrable hc hs (by unfold phaseFactor; fun_prop)

theorem left_compact (hp : compactSymbol p) (h : ℝ)
    (hc : Continuous (κ x)) (hs : HasCompactSupport (κ x)) :
    Continuous (left h κ p x) ∧ HasCompactSupport (left h κ p x) := by
  obtain ⟨hp',hp''⟩ := compact_slice hp x
  have hi := integrated_cont (F := fun y ξ => phaseFactor h x y ξ) hp' hp''
    (by unfold Function.uncurry phaseFactor; fun_prop)
  have he : left h κ p x = fun y =>
      κ x y * ((((2*π*h)^2:ℝ):ℂ)⁻¹ * ∫ ξ, (p (x,ξ):ℂ)*phaseFactor h x y ξ) := by
    funext y
    simp only [left,div_eq_mul_inv,mul_assoc,mul_comm (phaseFactor h x y _)]
  rw [he]
  exact ⟨hc.mul (continuous_const.mul hi),compact_factor hs _⟩

theorem good_row {A : Mask} (ha : admissible A)
    (hx : x ∈ K) (hk : IsCompact K) (hc : Continuous (κ x)) (hs : ∀ y ∉ K, κ x y = 0) :
    GoodRow h κ A x K := by
  have hb : HasCompactSupport (κ x) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun y hy => Classical.byContradiction fun hn => hy (hs y hn)) hk.isClosed)
  obtain ⟨hd,he⟩ := left_compact ha.2.2 h hc hb
  exact ⟨hx,hd,he,fun y hy => by simp [left,hs y hy]⟩

theorem physical_integrable {A : Mask} (ha : GoodRow h κ A x K)
    (hn : Continuous n) (ht : totalSolution n k U) (hr : ∀ x, anglesOf U r x) :
    Integrable (rightRow h κ A.2 (weighted n r) x) :=
  weighted_integral ha.2.1 ha.2.2.1 hn ht hr

#print axioms compact_mass
#print axioms phase_integral
#print axioms good_row
#print axioms physical_integrable
end Helmholtz.HourD
end
