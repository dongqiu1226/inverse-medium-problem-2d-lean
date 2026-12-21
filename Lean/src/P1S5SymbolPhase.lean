import P1S5SymbolActions
import P1S5SymbolDatum
import Helmholtz.P1S5SymbolProject

/-!
Class C. Lemma 5.9, source/main.tex 3072–3104, 3151–3157.
The actual recursive phase list obeys the complete spatial symbol
estimates. They hold on the full unit disk and with the stronger
power on the exterior strip.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Cone

variable {G : Plane → ℂ} {κ h m B c b : ℝ} {J n q D N : ℕ} {F : Family}
    {U : ListField} {z : Plane} {A : Set Plane}

def waveEntry (U : ListField) (n q : ℕ) : ScaledField :=
  fun h u => asReal (U h u n q)

def signEntry (U : ListField) (n q : ℕ) (σ : Bool) : ScaledField :=
  fun h u => asReal (project σ (U h u n q))

theorem Built.project_entry (hu : Built G κ m B J F U)
    (hn : n < J) (hq : q ≤ retained J n) (σ : Bool) :
    Projects σ (waveEntry U n q) (waveEntry U n (q+1)) (signEntry U n q σ) :=
  fun h hh u hy => ⟨_,_,rfl,rfl,((hu h hh u hy.le).2 n hn).1 q hq,rfl⟩

theorem Built.project_gain (hu : Built G κ m B J F U)
    (hn : n < J) (hq : q ≤ retained J n)
    (hw : ∀ i ≤ retained J n+1,
      Symbol A N (weight (m-5/2) n i+(1/2+b)) (waveEntry U n i)) (σ : Bool) :
    Symbol A N (weight (m-5/2) n q+b) (signEntry U n q σ) := by
  have hs := hw (q+1) (by omega)
  rw [show weight (m-5/2) n (q+1)+(1/2+b) =
      weight (m-5/2) n q+(1/2+b)-1 by unfold weight;push_cast;ring] at hs
  exact ((hu.project_entry hn hq σ).symbol (hw q (by omega)) hs).relax (by linarith)

theorem Built.entry_symbol (hu : Built G κ m B J F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 2*(3*J+N+2)+J+4 ≤ D)
    (ha : Region A b J) (hn : n < J) (hq : q ≤ retained J n+1) :
    Symbol A N (weight (m-5/2) n q+(1/2+b)) (waveEntry U n q) := by
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    have hx : Symbols A N (m-5/2) 0 (required J n)
        (fun h u => lowerJet (U h u) n) := by
      intro j r hr
      by_cases hj : j < n
      · have hj' := hj.trans hn
        have hs := hu.project_gain hj' (allowed hn hj hr) (fun i hi => ih j hj hj' hi) false
        simp only [lowerJet,hj,if_true]
        exact hs.neg.relax (by linarith [ha.nonneg])
      simp only [lowerJet,hj,if_false]
      exact Symbol.zero _ _ _
    have ha' : GenSymbols A N (m-5/2) b (required J n) (fun h => datum G κ h m) := by
      intro k l hkl
      have he := hkl.trans (needed hn)
      exact datum_symbol hg ha (by omega) _ _
    apply (hf ha.nonneg ha' hx n q (by unfold required;omega)).congr
    intro h hh u hy
    funext θ
    exact ((hu h hh u hy.le).1 n hn q hq θ).symm

theorem Built.sign_symbol (hu : Built G κ m B J F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 2*(3*J+N+2)+J+4 ≤ D)
    (ha : Region A b J) (hn : n < J) (hq : q ≤ retained J n) (σ : Bool) :
    Symbol A N (weight (m-5/2) n q+b) (signEntry U n q σ) :=
  hu.project_gain hn hq (fun _ hi => hu.entry_symbol hf hg hd ha hn hi) σ

theorem Built.phase_symbol (hu : Built G κ m B J F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 2*(3*J+N+2)+J+4 ≤ D)
    (ha : Region A b J) (hn : n < J) :
    Symbol A N (weight (m-5/2) n 0+b) (fun h => phase U h (n+1)) :=
  hu.sign_symbol hf hg hd ha hn (by omega) true

#print axioms Built.project_entry
#print axioms Built.project_gain
#print axioms Built.entry_symbol
#print axioms Built.sign_symbol
#print axioms Built.phase_symbol
end Helmholtz.P1S5Flow
end
