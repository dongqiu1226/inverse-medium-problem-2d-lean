import HourCLocalization

/-!
Propagation through an arbitrary localized, unmodulated generator of
the effective series. The only propagation theorem used is the existing
resolvent relation, deduced from the local principal type theorem.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open RigidStrip (Optics Mesh scale medium Margin east north select east_eq)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {J r p : ℕ} {h : LensData r p} {δ : ℝ}
    {F : ℝ → DiskOp} {B : ℂ → ℂ} {A : Op ℂ LocalOp} {lee : LeeFlow (Phase ℂ)}
    {l m : ℕ} {v : Window J → X} {T : Operators J Directions X}

set_option maxHeartbeats 1500000 in
theorem propagated (o : Optics F A lee B) (d : Margin h δ)
    (hT : Localized (medium h) A l T) (hv : Admissible h δ A m v) :
    Admissible h δ A (l+m+J) (fun w => R (medium h) (F w.k) (T w (v w))) := by
  have data := data_of_optics o h
  have hsrc := hT.bound m v hv.1
  refine ⟨response_size data hsrc,?_⟩
  intro t x hx hd
  obtain ⟨K,hK,_⟩ := profile_mask nearDiagonal
  have h₀ := (data.bg.inside _ hd).1
  have rel := resolvent_rel (medium h) lee (t:=t.h) (A:=A) (B:=B) data.bg data.support
    t.mesh.pos t.mesh.upper t.mesh.zero t.anti hK radius_le (o.test K hK) o.zero o.principle
    o.outgoing o.fundamental (F := fun i => F (t.pt i).k)
    (fun i => data.represents (t.pt i).k (window_k (t.pt i))) (fun i => data.gps (t.pt i).k (window_k (t.pt i)))
    (u := fun i => T (t.pt i) (v (t.pt i))) (fun i => hT.shade (t.pt i) (v (t.pt i)))
    (t.moderate (v:=fun w => T w (v w)) hsrc) (x:=x) h₀ hx
  rcases rel with hw | ⟨y,hy,hy₀,hcy,s,hs,he⟩
  · exact hv.2 t x (hT.wave m v hv.1 t x (by linarith) hw).2 hd
  obtain ⟨hdy,hyv⟩ := hT.wave m v hv.1 t y hy₀ hy
  have hh := (hv.2 t y hyv hdy).2
  refine ⟨by rw [← he]; exact (medium h).char_flow lee hcy s,?_⟩
  by_contra! hbad
  have hm : 1-4*δ ≤ |inner ℝ east x.2| := by
    rw [east_eq]
    linarith [d.pos]
  have hc := ((medium h).visit_path lee d.chan hcy
    (d.chan.patches _ hdy) (d.chan.patches _ hd) hs he (Or.inr hm)).1
  rw [east_eq,east_eq] at hc
  apply hbad.not_ge
  rw [hc]
  exact hh

variable {S I : Type} [AddCommGroup S] [Module ℝ S]
    (M : Model ℂ) (z : OffAxis.Jets S I) (Q : Quantization J Directions X S)

/-- The smallest class needed by the recursive calculation, with
the half-envelope separated from the regularizing generators. -/
inductive Generated : ℕ → Operators J Directions X → Prop
  | base : Generated 0 (fun _ => multiply (halfEnvelope M))
  | zero (l : ℕ) : Generated l (fun _ => 0)
  | symbol (l : ℕ) (f : Window J → S) (hf : Size z l 0 f) :
      Generated l (fun w => Q w (f w))
  | add (l : ℕ) (T U : Operators J Directions X) (ht : Generated l T) (hu : Generated l U) :
      Generated l (fun w => T w + U w)
  | sub (l : ℕ) (T U : Operators J Directions X) (ht : Generated l T) (hu : Generated l U) :
      Generated l (fun w => T w - U w)
  | mul (l m : ℕ) (T U : Operators J Directions X) (ht : Generated l T) (hu : Generated m U) :
      Generated (l+m) (fun w => (T w).comp (U w))

def generatedClass : LocalClass M J where
  localOp := Generated M z Q
  base := .base
  zero := .zero
  add := .add
  sub := .sub
  mul := .mul

variable {M z Q}

def QuantizedLocal (M : Model ℂ) (A : Op ℂ LocalOp) (z : OffAxis.Jets S I)
    (Q : Quantization J Directions X S) :=
  ∀ l f, Size z l 0 f → Localized M A l (fun w => Q w (f w))

theorem generated_local (data : BackgroundData M F B) (loc : Localization A)
    (hQ : QuantizedLocal M A z Q) (hg : Generated M z Q l T) : Localized M A l T := by
  induction hg with
  | base => exact localized_base data.bg data.support loc
  | zero l => exact localized_zero M loc l
  | symbol l f hf => exact hQ l f hf
  | add _ _ _ _ _ h₁ h₂ => exact h₁.add h₂ loc
  | sub _ _ _ _ _ h₁ h₂ => exact h₁.sub h₂ loc
  | mul _ _ _ _ _ _ h₁ h₂ => exact h₁.comp h₂

def physicalFlow (o : Optics F A lee B) (cut : UnitCutoff A) (d : Margin h δ)
    (hQ : QuantizedLocal (medium h) A z Q) :
    RealWindow.Flow (diskAlgebra (medium h) (generatedClass (medium h) z Q))
      (diskChannel (medium h) F A (select δ) (physicalP (medium h))) where
  cost := J
  ge := le_rfl
  field := Admissible h δ A
  initial := admissible_initial o cut d
  weak _ _ _ hm hv := hv.weaken hm
  zero := admissible_zero h δ o.loc
  add _ _ _ hu hv := hu.add hv o.loc
  propagate _ _ _ _ ht hv :=
    propagated o d (generated_local (data_of_optics o h) o.loc hQ ht) hv
  inverse := physical_inverse A (select δ) (data_of_optics o h)

#print axioms propagated
#print axioms generated_local
#print axioms physicalFlow
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
