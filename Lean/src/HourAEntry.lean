import HourAOriginal
import HourAArms
import HourRowEntry

/-!
Proposition 4.1. Assemble the uncut row data and the actual physical
mismatch. Only the auxiliary measurement on a short annulus is
used in the iteration. No angular data outside positive frequencies
are used by the conclusion.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Set Metric Filter LongChain
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (dataError data_integrable positiveRows)
open Helmholtz.HourD
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Data (Medium Forward)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Nontrapping.EscapeGraph (Triple gain)
open scoped Real ContDiff

variable {S : Set Medium} {D : Operators} {H : Radial.Profile} {F : Forward}
    {G : Set (Plane → ℝ)} {a b L d δ C A : ℝ}

def rawError (D : Operators) (p : MediumPair) := dataError (D.r p.1.n) (D.r p.2.n)

def RawBlock (S : Set Medium) (D : Operators) : Prop :=
  ∃ (T : ℝ → Op) (ℓ : ℝ → ℂ) (δ a b M d : ℝ),
    0 < δ ∧ SymbolOf T (fun ξ => ℓ ‖ξ‖) ∧ AnnularShell ℓ ∧
    0 < a ∧ a < b ∧ 0 < M ∧ 0 < d ∧
    Auxiliary T (fun i v => nearClass S δ i ∧ realTest v) qNorm (rawError D) a b M d

theorem inputs (c : ClassicalFacts H) (grad : PoissonGradient A) (hA : 0 ≤ A)
    (pr : PriorClass S) (hd : 0 < d) (hL : 3/2 < L)
    (hc : PhysicalCuts D G L) (he : ∀ m ∈ G, Eligible d m) (hS : media S ⊆ G)
    (hf : ForwardProblem S F) (hr : ∀ a b, 0 < a → a < b → RowCap S D a b)
    (r : RawBlock S D) : RowInputs S F := by
  obtain ⟨e,he'⟩ := circle_basis
  obtain ⟨U,hU⟩ := choose_angular c hd hL hc he hS
  obtain ⟨T,ℓ,δ,a,b,M,d₀,hδ,hT,hℓ,ha,hab,hM,hd₀,haux⟩ := r
  have hw := local_rows grad hA pr c hd hL hc he hS ha (hr a b ha hab)
  refine ⟨e,U,T,ℓ,δ,a,b,M,d₀,he',hδ,hT,hℓ,ha,hab,hM,hd₀,?_,
    field_window c hd hc he hS hf hU ha hw _⟩
  rintro ⟨x,y⟩ v ⟨⟨hx,hy,hn⟩,hv⟩ h hh hs _
  rw [hU.window hx hy hv ha hh b]
  have pos (z : Medium) (hz : z ∈ S) : positiveRows (D.r z.n) := by
    have hz' := hS (show z.n ∈ media S from ⟨z,hz,rfl⟩)
    exact positive_rows c hd hL hc hz' (he _ hz')
  exact haux (x,y) v ⟨⟨hx,hy,hn⟩,hv⟩ h hh hs
    (data_integrable ha hh (Causal.field_continuous (pos x hx) (pos y hy) hv) b)

theorem from_patches {κ : Type*} [PseudoMetricSpace κ] {n : ℕ}
    {T P : ℝ → Op} {ℓ : ℝ → ℂ} {φ : Plane → ℂ}
    {V W : Subtype (nearClass S δ) → ℝ → Op}
    {U : Subtype (nearClass S δ) → ℝ → Fin n → Op}
    (code : Subtype (nearClass S δ) → κ) (Z : Set (Triple κ)) (hk : IsCompact Z)
    (w : κ → Plane → ℝ) (hw : Continuous (Function.uncurry w))
    {l r γ R : ℝ} (hγ : 0 < γ)
    (bounds : ∀ i x, w i x ∈ Icc l r) (rise : ∀ p ∈ Z, 4*γ ≤ gain w p)
    (hT : SymbolOf T (fun ξ => ℓ ‖ξ‖)) (hℓ : AnnularShell ℓ)
    (hφ : ContDiff ℝ ∞ φ) (hφk : HasCompactSupport φ) (hφ₀ : (0:Plane) ∉ tsupport φ)
    (hP : SymbolOf P φ) (hδ : 0 < δ)
    (ha : 0 < a) (hab : a < b) (hc : 0 < C) (hd : 0 < d)
    (f : PatchFamily T P V W U (fun i => rawError D i.val) a b C d)
    (tail : LongTail code Z U R) (hr : RapidInverse V) :
    RawBlock S D := by
  obtain ⟨A,B,M,d₀,hA,hB,hM,hd₀,haux⟩ := auxiliary_from_graph code Z hk w hw hγ bounds rise
    hT hℓ hφ hφk hφ₀ hP ha hab (patchK_pos hc n).le (by positivity : 0 < min d 1)
    (f.equation hc) (f.graph hc hd tail.graph hr.locality)
  exact ⟨T,ℓ,δ,A,B,M,d₀,hδ,hT,hℓ,hA,hB,hM,hd₀,fun i v hi => haux ⟨i,hi.1⟩ v hi.2⟩

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
