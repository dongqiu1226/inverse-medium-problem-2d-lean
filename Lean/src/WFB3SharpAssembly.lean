import WFB3Sharp
import WFB3Moduli
import WFB3PerturbPairs
import WFB3AnnularPair
import WFB3ModeSum
import WFB3ArcContinuity

/-!
Theorem 1.2. Sharp rates with exactly the physical small ball and a
common forward map. The three remaining lower-side inputs are modal
data, low/high frequency estimates on fixed perturbations, and the
optical upper estimate on the chord set. The endpoint input for 5.9
and the analytical upper-side assumptions are still explicit.
-/
noncomputable section
namespace Helmholtz.Simple
open Helmholtz.Data Helmholtz.P1S5Flow Filter MeasureTheory
open Helmholtz.P1S5Flow.Perturb (PerturbData two_perturbations)
open Helmholtz.Concentration.BTwo.Ge (AffineDisk)
open Helmholtz.Concentration.P1S5Geometry (ChordObservation optical_of_chord)
open Helmholtz.Concentration.Angular (signedPolar PolarData polar_input)
open scoped Topology
set_option maxHeartbeats 1500000

def ModalInput (F : Forward) (l : ℕ) (β ε : ℝ) : Prop :=
  let m := (l:ℝ)+β
  ∃ C a₀ : ℝ, 0 < C ∧ 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ N : ℕ, 0 < N → ∀ u ∈ smallClass l β ε, ∀ v ∈ smallClass l β ε,
      u.n = signedPolar N a m → v.n = signedPolar N (-a) m →
      ∀ K : ℝ, 2 ≤ K → ∀ k ∈ Set.Icc 1 K,
        ModeEstimate.expansion N (C*(1+K)^((7:ℝ)/2)) K (F u k - F v k)

theorem polar_of_modal {l : ℕ} {β ε : ℝ} {F : Forward} (h : ModalInput F l β ε) :
    PolarData F l β ε := by
  obtain ⟨C,a₀,hC,ha₀,H⟩ := h
  refine ⟨4*C,a₀,by positivity,ha₀,?_⟩
  intro a ha ha' N hN u hu v hv hu' hv' K hK k hk
  have hk' : 0 ≤ K := by linarith
  have he := H a ha ha' N hN u hu v hv hu' hv' K hK k hk
  exact (ModeEstimate.expansion_bound hN (by positivity) hk' he).trans_eq (by ring)

def PaperOptimal (S : Set Medium) (F : Forward) (J : Medium → Medium → ℝ)
    (K δ D m c U V Z : ℝ) : Prop :=
  Moduli.Optimal S F J K δ D m c U V Z ∧
  (Real.exp (-(D*K)) ≤ δ → ∀ k ∈ Data.band K,
    c*(D+3)^(-m)*(Z+K^(-m)) ≤ omega S F J (Data.band K) δ ∧
    omega S F J (Data.band K) δ ≤ omega S F J {k} δ ∧
    omega S F J {k} δ ≤ V*(Z+K^(-m)))

theorem paper_of_optimal {S : Set Medium} {F : Forward} {J : Medium → Medium → ℝ}
    {K δ D m c U V Z : ℝ} (hm : 0 < m) (hD : 0 < D)
    (hK : 2 ≤ K) (hδ : 0 < δ) (hc : 0 ≤ c) (hz : 0 ≤ Z)
    (h : Moduli.Optimal S F J K δ D m c U V Z)
    (ha : ∀ k ∈ Data.band K, omega S F J (Data.band K) δ ≤ omega S F J {k} δ) :
    PaperOptimal S F J K δ D m c U V Z := by
  have hk : 0 < K := by linarith
  refine ⟨h,?_⟩
  intro hf k hmem
  refine ⟨?_,ha k hmem,(h.2.2 hf k hmem).2⟩
  have hcmp := Moduli.compare_cost hm hk (by linarith : 1 ≤ D+3)
    (hk.trans_le (Helmholtz2D.Radius.radius_ge hk hδ)) (Moduli.radius_ceiling hK hD hf) hz
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hcmp hc).trans h.1.1

theorem sharp_assembly {l : ℕ} {β ε B W D d m : ℝ} {F : Forward} {p : Parameters m}
    (hm : m = (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hB : 1 ≤ B) (hW : 0 < W) (hD : 0 < D) (hd : 0 < d)
    (hi : PaperInput (smallClass l β ε) F m p) (ha : AffineDisk)
    (hmodal : ModalInput F l β ε) (hwaves : PerturbData F l β ε)
    (hopt : ChordObservation B (smallClass l β ε) F W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K ^ (-d) →
      PaperOptimal (smallClass l β ε) F energyError K δ D m (c / 3) p.bandCost p.A
        ((δ / K) ^ (m / (m + 1 / 2)) + δ ^ (m + 1 / 2)) ∧
      PaperOptimal (smallClass l β ε) F uniformError K δ D m (c / 3) p.bandCost p.A
        ((δ / K) ^ (m / (m + 3 / 2)) + δ ^ m) := by
  subst m
  have hpol := polar_input p.hm hb hv he (polar_of_modal hmodal)
  have hpert := two_perturbations (D:=D) p.hm hb hv he hd hwaves
  have ho := optical_of_chord (zero_lt_one.trans_le hB) hW.le hopt
  obtain ⟨c,hc,H⟩ := sharp_physical rfl hb hv he hB hW hD hd hi ha hpol hpert ho
  refine ⟨c,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop (2:ℝ)] with K h hK
  intro δ hδ hδ'
  have hK' : 0 < K := by linarith
  have hm' : 0 < (l:ℝ)+β := by positivity
  have hi' {k : ℝ} (hk : k ∈ Data.band K) := omega_band_le_single p.hm hb hv he F hδ.le hk
  obtain ⟨h₂,hMax⟩ := h δ hδ hδ'
  exact ⟨paper_of_optimal hm' hD hK hδ (by positivity) (by positivity) h₂
    (fun _ hk => (hi' hk).1),
    paper_of_optimal hm' hD hK hδ (by positivity) (by positivity) hMax
      (fun _ hk => (hi' hk).2)⟩

#print axioms polar_of_modal
#print axioms paper_of_optimal
#print axioms sharp_assembly
end Helmholtz.Simple
end
