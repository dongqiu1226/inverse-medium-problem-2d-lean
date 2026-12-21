import FinishStatements
import WFB3Moduli

/-! Theorem 1.2 in the supremum convention of main.tex.
The lower sample is valid on the whole band. The upper estimate uses
only a single member of the prescribed nonempty subset. In particular
the constants survive taking a nonclosed subset of the band. -/
noncomputable section
namespace Helmholtz.Main
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.HourD Helmholtz.P1S5Flow
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple Helmholtz.Simple.Diff Helmholtz.Simple.Diff.Regularization
open Helmholtz2D.Radius (radius)
set_option maxHeartbeats 2400000

variable {H : Radial.Profile} {S : Set Medium} {F G : Forward}
    {K δ D m c U V Z L : ℝ} {l : ℕ} {β ε : ℝ} {J : Medium → Medium → ℝ}

def maximumModulus (S : Set Medium) (G : Forward) (J : Medium → Medium → ℝ)
    (I : Set ℝ) (δ : ℝ) : ℝ :=
  modulus S J (fun a b => maximum (mismatch G a b) I ≤ δ)

def ExactModuli (S : Set Medium) (G : Forward) (J : Medium → Medium → ℝ)
    (K δ D c U c₀ V φ ψ : ℝ) :=
  Bracket c U φ (maximumModulus S G J (Data.band K) δ) ∧
    Bracket c U φ (modulus S J (onMean G K δ)) ∧
    (Real.exp (-(D*K)) ≤ δ → ∀ I : Set ℝ, I.Nonempty → I ⊆ Data.band K →
      Bracket c₀ V ψ (maximumModulus S G J I δ))

theorem exact_moduli (hc : ∀ a ∈ S, ∀ b ∈ S, ContinuousOn (mismatch G a b) (Data.band K))
    (hne : S.Nonempty) (hL : ∀ a ∈ S, ∀ b ∈ S, J a b ≤ L)
    (hk : 0 < K) (hd : 0 < δ)
    (h : PaperOptimal S G J K δ D m c U V Z) :
    ExactModuli S G J K δ D c U (c*(D+3)^(-m)) V
      (Z+radius K δ^(-m)) (Z+K^(-m)) := by
  have nonempty : (Data.band K).Nonempty := nonempty_Icc.mpr (by linarith : K/2 ≤ K)
  have hΩ (I : Set ℝ) (hi : I.Nonempty) (hs : I ⊆ Data.band K) :
      maximumModulus S G J I δ = omega S G J I δ := (omega_supremum hi hs hc δ J).symm
  refine ⟨?_,h.1.2.1,?_⟩
  · rw [hΩ _ nonempty Subset.rfl]
    exact h.1.1
  intro hfloor I hi hs
  obtain ⟨k,hk'⟩ := hi
  have hp := h.2 hfloor k (hs hk')
  rw [hΩ I ⟨k,hk'⟩ hs]
  exact ⟨hp.1.trans (omega_antitone hne hL G hd.le hs),
    (omega_antitone hne hL G hd.le (singleton_subset_iff.mpr hk')).trans hp.2.2⟩

/-- The threshold η does not depend on the forward representative,
the measurement set, or either accuracy exponent. -/
theorem Paper.optimality (P : Paper F) (facts : ClassicalFacts H)
    (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    let m := (l:ℝ)+β
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
      let S := smallClass l β ε
      ForwardProblem S F ∧ ∀ D d : ℝ, 0 < D → 0 < d →
        ∃ c U c₀ V : ℝ, 0 < c ∧ 0 < U ∧ 0 < c₀ ∧ 0 < V ∧
          ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
            ∀ G : Forward, ForwardProblem S G →
            ExactModuli S G energyError K δ D c U c₀ V
              (psi2 m K δ (radius K δ)) (psi2 m K δ K) ∧
            ExactModuli S G uniformError K δ D c U c₀ V
              (psiInf m K δ (radius K δ)) (psiInf m K δ K) := by
  let m := (l:ℝ)+β
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  obtain ⟨η,hη,ball⟩ := (P.simple l β hb hv hm).2
  refine ⟨η,hη,?_⟩
  intro ε he hε
  let S := smallClass l β ε
  have hreg : S ⊆ regular l β ε := small_regular
  have hi := regular_inclusion hl hreg
  have hF : ForwardProblem S F := fun u hu => P.physical u (hi hu)
  obtain ⟨a,ha,_⟩ := smallClass_distinct hm hb hv he
  have hne : S.Nonempty := ⟨a,ha⟩
  obtain ⟨q,hq⟩ := (ball ε he hε).2.2.1
  refine ⟨hF,?_⟩
  intro D d hD hd
  obtain ⟨c,hc,est⟩ := hq D d hD hd
  refine ⟨c/3,q.bandCost,c/3*(D+3)^(-m),q.A,by positivity,q.bandCost_positive,
    by positivity,q.hA,?_⟩
  filter_upwards [est,eventually_gt_atTop (0:ℝ)] with K hk hk₀
  intro δ hδ hsmall G g
  have hfg := P.unique S hi G g
  have cont (u : Medium) (hu : u ∈ S) (v : Medium) (hv : v ∈ S) :
      ContinuousOn (mismatch G u v) (Data.band K) := by
    have h₁ := forward_continuous facts g hu (hi hu)
    have h₂ := forward_continuous facts g hv (hi hv)
    exact (h₁.sub h₂).norm.mono (fun _ h => (half_pos hk₀).trans_le h.1)
  obtain ⟨h₂,hmax⟩ := hk δ hδ hsmall
  exact ⟨exact_moduli cont hne (fun _ h _ h' => small_energy_bound h h') hk₀ hδ
      (hfg.transfer_optimal hk₀ h₂),
    exact_moduli cont hne (fun _ h _ h' => small_uniform_bound h h') hk₀ hδ
      (hfg.transfer_optimal hk₀ hmax)⟩

#print axioms exact_moduli
#print axioms Paper.optimality
end Helmholtz.Main
end
