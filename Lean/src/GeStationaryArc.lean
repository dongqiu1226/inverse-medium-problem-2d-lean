import GeStationaryUniform
import CoStationarySchur

/-!
Lemma 5.7, lines 1848–1892. Classification C.
Input FinitePhase is precisely the preceding Lemma 5.6 on one
arc, with a fixed amplitude budget. Its leading coefficient is
still the actual arclength Hessian. No kernel estimate is included.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

def Distinct (R : ℝ) (q : PairX) :=
  q.1 ∈ ball (0:Plane) R ∧ q.2 ∈ ball (0:Plane) R ∧ q.1 ≠ q.2

def PeriodicOptics (F : Optics) (R L : ℝ) :=
  ∀ x ∈ ball (0:Plane) R, Function.Periodic (F.fromBoundary x) L ∧
    Function.Periodic (F.correction x) L ∧ Function.Periodic (F.cosine x) L ∧
    Function.Periodic (F.travel x) L

def ArcCover {ι : Type} [Fintype ι] (χ : Cuts ι) (Ω : ι → Set ℝ) (L A : ℝ) :=
  ArcSquare χ ∧ ∀ i, Controlled 3 A (χ i) ∧ Function.Periodic (χ i) L ∧
    tsupport (χ i) ⊆ Ω i

def Optics.hess (F : Optics) (q : PairX) (e : Bool) :=
  |iteratedDeriv 2 (fun t ↦ F.phase q t/gapRadius q) (F.endpoint q e)|

def scaleLoss (k r : ℝ) :=
  ((k*r)^2)⁻¹ * Schur.loss (k*r) (r*Real.sqrt (k*r)) + (k*(k*r))⁻¹

def Optics.contribution (F : Optics) (k : ℝ) (q : PairX)
    (a : ℝ → ℝ) (e : Bool) :=
  (2*π/(k*gapRadius q))*(a (F.endpoint q e)^2/F.hess q e)

def FinitePhase {ι : Type} (F : Optics) (Ω : ι → Set ℝ) (R L k T C : ℝ) :=
  ∀ q : PairX, Distinct R q → 1 ≤ k*gapRadius q → ∀ i : ι,
    ∀ (a : ℝ → ℝ) (b : ℝ → ℂ), Controlled 3 T a → Controlled 1 T b →
      Function.Periodic a L → Function.Periodic b L →
      tsupport a ⊆ Ω i → tsupport b ⊆ Ω i →
        |‖oscillatory (edgeMeasure L) (F.phase q) k a b‖^2 -
          ∑ e : Bool, F.contribution k q a e| ≤ C*scaleLoss k (gapRadius q)

variable {ι : Type} [Fintype ι] {χ : Cuts ι} {Ω : ι → Set ℝ}
  {F : Optics} {q : PairX} {R L A k C : ℝ}

theorem Distinct.gap (h : Distinct R q) : 0 < gapRadius q :=
  norm_pos_iff.mpr (sub_ne_zero.mpr h.2.2)

theorem periodic_amplitudes (hw : PeriodicOptics F R L)
    (hχ : ArcCover χ Ω L A) (hq : Distinct R q) (k : ℝ) (σ τ : Bool) (i : ι) :
    Function.Periodic (mainAmplitude F σ τ (χ i) q) L ∧
    Function.Periodic (lowerAmplitude F σ τ (χ i) k q) L := by
  obtain ⟨ha,hb,hc,_⟩ := hw q.1 hq.1
  obtain ⟨ha',hb',hc',_⟩ := hw q.2 hq.2.1
  constructor <;> intro t <;>
    simp only [mainAmplitude,lowerAmplitude,Optics.amplitude,Optics.next,Optics.base,
      ha t,hb t,hc t,ha' t,hb' t,hc' t,(hχ.2 i).2.1 t]

theorem arc_estimate (h : F.Regular R A) (hw : PeriodicOptics F R L)
    (hχ : ArcCover χ Ω L A) (hk : 1 ≤ k)
    (hf : FinitePhase F Ω R L k (ampCost A) C)
    (hq : Distinct R q) (hr : 1 ≤ k*gapRadius q) (σ τ : Bool) (i : ι) :
    |‖localIntegral (edgeMeasure L) (F.field R k σ) (F.field R k τ) (χ i) q‖^2 -
      ∑ e : Bool, F.contribution k q (mainAmplitude F σ τ (χ i) q) e| ≤
        C*scaleLoss k (gapRadius q) := by
  rw [field_integral hq.1 hq.2.1 _ _ _ _ (zero_lt_one.trans_le hk)]
  obtain ⟨hu,hv⟩ := periodic_amplitudes hw hχ hq k σ τ i
  obtain ⟨hs,ht⟩ := amplitude_support F σ τ (χ i) k q
  exact hf q hq hr i _ _ (main_regular h hq.1 hq.2.1 (hχ.2 i).1 σ τ)
    (lower_regular h hq.1 hq.2.1 (hχ.2 i).1 hk σ τ) hu hv
    (hs.trans (hχ.2 i).2.2) (ht.trans (hχ.2 i).2.2)

#print axioms Distinct.gap
#print axioms periodic_amplitudes
#print axioms arc_estimate
end Helmholtz.Paper.Stationary
end
