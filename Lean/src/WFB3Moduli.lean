import WFB3NormBridge
import WFB3Samples

/-!
Theorem 1.2, lines 247–251. The sets whose suprema define the two
moduli are nonempty and bounded. Inclusion of frequency sets reverses
the inequality between the corresponding moduli. For continuous data
on the closed band, the predicate used in Data.omega agrees with the
literal supremum condition even on a nonclosed subset of the band.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Data Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff

variable {l : ℕ} {β ε δ K : ℝ} {S : Set Medium}
  {I H : Set ℝ} {F : Forward} {J : Medium → Medium → ℝ}

theorem error_sets (hS : S.Nonempty) {C : ℝ}
    (hb : ∀ a ∈ S, ∀ b ∈ S, J a b ≤ C)
    {T : Medium → Medium → Prop} (ht : ∀ a ∈ S, T a a) :
    (errors S J T).Nonempty ∧ BddAbove (errors S J T) := by
  obtain ⟨a,ha⟩ := hS
  refine ⟨⟨J a a,a,ha,a,ha,ht a ha,rfl⟩,C,?_⟩
  rintro _ ⟨u,hu,v,hv,_,rfl⟩
  exact hb u hu v hv

theorem physical_error_sets (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β)
    (hv : β ≤ 1) (he : 0 < ε) {T : Medium → Medium → Prop}
    (ht : ∀ a ∈ smallClass l β ε, T a a) :
    let A := errors (smallClass l β ε) energyError T
    let B := errors (smallClass l β ε) uniformError T
    (A.Nonempty ∧ BddAbove A) ∧ (B.Nonempty ∧ BddAbove B) := by
  obtain ⟨u,hu,_⟩ := smallClass_distinct hm hb hv he
  exact ⟨error_sets ⟨u,hu⟩ (fun _ h _ h' => small_energy_bound h h') ht,
    error_sets ⟨u,hu⟩ (fun _ h _ h' => small_uniform_bound h h') ht⟩

theorem onSet_self (F : Forward) (I : Set ℝ) (hδ : 0 ≤ δ) (a : Medium) :
    onSet F I δ a a := by
  intro k _
  simpa [mismatch] using hδ

theorem onMean_self (F : Forward) (K : ℝ) (hδ : 0 ≤ δ) (a : Medium) :
    onMean F K δ a a := by
  simpa [onMean,mean,mismatch] using hδ

theorem omega_antitone (hS : S.Nonempty) {C : ℝ}
    (hb : ∀ a ∈ S, ∀ b ∈ S, J a b ≤ C)
    (F : Forward) (hδ : 0 ≤ δ) (hI : I ⊆ H) :
    omega S F J H δ ≤ omega S F J I δ := by
  have hH := error_sets hS hb (T := onSet F H δ) (fun a _ => onSet_self F H hδ a)
  have hi := error_sets hS hb (T := onSet F I δ) (fun a _ => onSet_self F I hδ a)
  apply csSup_le hH.1
  rintro _ ⟨u,hu,v,hv,huv,rfl⟩
  exact le_csSup hi.2 ⟨u,hu,v,hv,(fun k hk => huv k (hI hk)),rfl⟩

theorem omega_band_le_single (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β)
    (hv : β ≤ 1) (he : 0 < ε) (F : Forward) (hδ : 0 ≤ δ)
    {k : ℝ} (hk : k ∈ Helmholtz.Data.band K) :
    let S := smallClass l β ε
    omega S F energyError (Helmholtz.Data.band K) δ ≤ omega S F energyError {k} δ ∧
    omega S F uniformError (Helmholtz.Data.band K) δ ≤ omega S F uniformError {k} δ := by
  obtain ⟨u,hu,_⟩ := smallClass_distinct hm hb hv he
  have hI : {k} ⊆ Helmholtz.Data.band K := singleton_subset_iff.mpr hk
  exact ⟨omega_antitone ⟨u,hu⟩ (fun _ h _ h' => small_energy_bound h h') F hδ hI,
    omega_antitone ⟨u,hu⟩ (fun _ h _ h' => small_uniform_bound h h') F hδ hI⟩

theorem omega_supremum (hI : I.Nonempty) (hi : I ⊆ Helmholtz.Data.band K)
    (hc : ∀ a ∈ S, ∀ b ∈ S, ContinuousOn (mismatch F a b) (Helmholtz.Data.band K))
    (δ : ℝ) (J : Medium → Medium → ℝ) :
    omega S F J I δ = modulus S J (fun a b => Helmholtz.Data.maximum (mismatch F a b) I ≤ δ) := by
  have iff' (a : Medium) (ha : a ∈ S) (b : Medium) (hb : b ∈ S) :
      Helmholtz.Data.maximum (mismatch F a b) I ≤ δ ↔ onSet F I δ a b :=
    max_le_iff hI ((isCompact_Icc.image_of_continuousOn (hc a ha b hb)).bddAbove.mono
      (image_mono hi))
  unfold omega modulus
  congr 1
  ext t
  constructor
  · rintro ⟨a,ha,b,hb,ht,he⟩
    exact ⟨a,ha,b,hb,(iff' a ha b hb).mpr ht,he⟩
  · rintro ⟨a,ha,b,hb,ht,he⟩
    exact ⟨a,ha,b,hb,(iff' a ha b hb).mp ht,he⟩

#print axioms error_sets
#print axioms physical_error_sets
#print axioms onSet_self
#print axioms onMean_self
#print axioms omega_antitone
#print axioms omega_band_le_single
#print axioms omega_supremum
end Helmholtz.P1S5Flow
end
