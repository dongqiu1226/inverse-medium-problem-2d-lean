import Helmholtz.P1S6WignerOperator
import Helmholtz.P1S6WeakDomain

/-! Lemma 6.3, lines 2513–2555. Class C. The only external test actions concern the ordinary uncut calculus on the full plane. A real order minus two operator need not map the compact test class into itself before localization. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
variable {t : ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ}

open TestSpace
variable {A : Op ℂ DiskOp} {P D : CompOp ℂ DiskOp} {a : Slice ℂ}

def kineticSymbol : Slice ℂ := fun x => ‖x.2‖^2 - 1

def positionValue (v : ℂ → ℝ) (hv : ContDiff ℝ ∞ v) : C(Disk,ℂ) :=
  ⟨fun x => (v (coordinates x) : ℂ),Complex.continuous_ofReal.comp
    (hv.continuous.comp coordinates.continuous)⟩

structure WeylDefinitions (A : Op ℂ DiskOp) (P D : CompOp ℂ DiskOp) : Prop where
  phase : WignerIdentity A
  product : ∀ t : ℝ, 0 < t → ∀ a : Slice ℂ, SymbolSequence orderMinusTwo (fun _ => a) →
    ∀ f : CompactTest, ∃ g : SmoothPlane, realOp A t a (insertTest f) = sample g.val ∧
      (P t kineticSymbol a (insertTest f) : Disk → ℂ) =ᵐ[area] fun y => kinetic t g.val (coordinates y)
  multiplier : ∀ t : ℝ, 0 < t → ∀ a : Slice ℂ, SymbolSequence orderMinusTwo (fun _ => a) →
    ∀ v : ℂ → ℝ, ∀ hv : ContDiff ℝ ∞ v, HasCompactSupport v →
      P t (fun p => v p.1) a = pointwise area (positionValue v hv) ∘L realOp A t a
  dual : ∀ t : ℝ, 0 < t → ∀ a b : Slice ℂ, SymbolSequence orderMinusTwo (fun _ => a) →
    SymbolSequence orderTwo (fun _ => b) → (D t a b)† = P t b a

theorem kinetic_local (hw : WeylDefinitions A P D) (hk : Realizes volume (density χ) K)
    (ht : 0 < t) (hr : 2*π*χ.rOut ≤ 1/32) (ha : Spatial a) (f : CompactTest) :
    ∃ k : CompactTest, realOp A t (K t a) (insertTest f) = insertTest k ∧
      P t kineticSymbol (K t a) (insertTest f) = freeDifferential t k := by
  obtain ⟨g,hg,hd⟩ := hw.product t ht _ (masked_decay hk ht ha) f
  have hs := wigner_local hw.phase hk ht hr ha f
  rw [hg,← insert_trimmed] at hs
  refine ⟨trimmed g,hg.trans hs.symm,?_⟩
  apply Lp.ext
  filter_upwards [hd,kinetic_agreement t g.val (trimmed g).val hs.symm,
    embed_ae area (kineticDisk t (trimmed g))] with y h₁ h₂ h₃
  exact (h₁.trans h₂).trans h₃.symm

theorem principal_sequence (M : Model ℂ) (x : Regime) :
    SymbolSequence orderTwo (fun _ => input M.p 0 x) := by
  have h := normalize_symbol (w:=orderTwo) M.p_order 0
    (N:=fun _ => x.N) (b:=fun _ => x.b) (fun _ => x.hn) (fun _ => x.hb)
  refine ⟨fun i => ?_,fun n => ?_⟩
  · simpa [input] using h.1 0
  obtain ⟨C,hc⟩ := h.2 n
  exact ⟨C,fun _ y => by simpa [input] using hc 0 y⟩

#print axioms WeylDefinitions
#print axioms kinetic_local
#print axioms principal_sequence
end Helmholtz.Instability.P1HS

