import HourEScales

/-! Combine the genuine scattering estimates and the chord calculation
for both signs in ResponseFamilies. This route does not require the
existence of a global bilinear operator on the entire field space. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data
open Helmholtz.Acoustic
open Helmholtz.Direct.Cut (Resolvent)
open Helmholtz.Paper.SmoothRows (cutResolvent)
open Helmholtz.HourD (ClassicalFacts Geometry)
open scoped Real ContDiff
set_option maxHeartbeats 2400000

def usableE (n : Medium) (k C : ℝ) : Prop :=
  ContDiff ℝ 1 n.n ∧ ∃ R : Resolvent, cutResolvent R n.n k 7 7 ∧ ‖R‖ ≤ C/k

def coeffCostE (D C : ℝ) := max (2*incidentCostE D) (2*errorCostE C)

variable {H : Helmholtz.Radial.Profile} {S : Set Medium} {F : Forward}
  {v w : Medium} {k B C D W K N m j a β ε : ℝ} {l : ℕ} {f : Plane → ℝ}

theorem bornE_pair (c : ClassicalFacts H) (h : ForwardProblem S F)
    (hv : v ∈ S) (hw : w ∈ S) (hv' : v.n = signed f N a m) (hw' : w.n = signed f N (-a) m)
    (hu : usableE v k C) (ht : usableE w k C)
    (hk : 0 < k) (hn : 0 < N) (ha : 0 < a) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hW : coeffCostE D C ≤ W) (hbudget : budgetE k N j D f) :
    ∃ z : Pattern, ‖z‖ ≤ W*a*(k*N^(-(m+j)-1/2)) ∧
      ‖F v k-F w k-z‖ ≤ W*a^2*(k^((5:ℝ)/2)*N^(-2*m-2*j)) := by
  obtain ⟨h₁,R,hR,hr⟩ := hu
  obtain ⟨h₂,T,hT,ht'⟩ := ht
  obtain ⟨hi,he⟩ := max_le_iff.mp hW
  let P := incidentE_vector k N m a hbudget.1
  let Q := incidentE_vector k N m (-a) hbudget.1
  refine ⟨P-Q,?_,?_⟩
  · have hP := incidentE_bound hk hn hd hbudget m a
    have hQ := incidentE_bound hk hn hd hbudget m (-a)
    rw [abs_of_pos ha] at hP
    rw [abs_neg,abs_of_pos ha] at hQ
    refine (norm_sub_le P Q).trans ((add_le_add hP hQ).trans ?_)
    calc
      _ = (2*incidentCostE D)*a*(k*N^(-(m+j)-1/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi ha.le) (by positivity)
  · have hP := (physicalE_remainder c h hv h₁ hk hc hR hr hv' hbudget.1).trans
      (errorE_bound hk hn hc hv' hbudget)
    have hQ := (physicalE_remainder c h hw h₂ hk hc hT ht' hw' hbudget.1).trans
      (errorE_bound hk hn hc hw' hbudget)
    rw [neg_sq] at hQ
    rw [show F v k-F w k-(P-Q) = (F v k-P)-(F w k-Q) by abel]
    refine (norm_sub_le _ _).trans ((add_le_add hP hQ).trans ?_)
    calc
      _ = (2*errorCostE C)*a^2*(k^((5:ℝ)/2)*N^(-2*m-2*j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _))
        (by positivity)

def cutProfilesE (S : Set Medium) (m : ℝ) : Prop :=
  ∃ C b K₀ : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b →
    ∀ N : ℝ, 1 ≤ N → ∀ k : ℝ, K₀ ≤ k → ∀ n ∈ S, ∀ s : ℝ, |s| = a →
      n.n = signed (oscillatory N) N s m ∨ n.n = signed (localized N) N s m →
        usableE n k C

theorem cutProfilesE_geometry (c : ClassicalFacts H) (g : Geometry S) (m : ℝ) :
    cutProfilesE S m := by
  obtain ⟨C,hC,hS⟩ := uniformCutE c g
  refine ⟨C,1,1,hC,zero_lt_one,?_⟩
  intro a _ _ N _ k hk n hn _ _ _
  exact ⟨(hS n hn).1,(hS n hn).2 k hk⟩

theorem responseE_both (c : ClassicalFacts H) (hB : 1/2 < B) (hm : 5 ≤ (l:ℝ)+β)
    (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (h : ForwardProblem (smallClass l β ε) F)
    (hcut : cutProfilesE (smallClass l β ε) ((l:ℝ)+β)) :
    ∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ W : ℝ, W₀ ≤ W → ResponseFamilies B W F l β ε := by
  obtain ⟨C,b,K₀,hC,hb',hc⟩ := hcut
  obtain ⟨W₁,b₁,_,hb₁,hch⟩ := bothChordsE_uniform hB hm hb hv he
  obtain ⟨M,hM,hdec⟩ := decayE_exists
  let D := max 0 (max (oscCostE M) (locCostE M))
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨max 1 (max W₁ (coeffCostE D C)),le_max_left _ _,?_⟩
  intro W hW
  obtain ⟨hW₁,hW₂⟩ := max_le_iff.mp (max_le_iff.mp hW).2
  refine ⟨min b b₁,lt_min hb' hb₁,?_⟩
  intro a ha hab
  obtain ⟨ha₁,ha₂⟩ := le_min_iff.mp hab
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop (2*K₀)] with K hK
  intro N hn hupper
  have hp := zero_lt_one.trans_le hn
  obtain ⟨h₀,h₁⟩ := hch W hW₁ a ha ha₂ N hn
  have hlow (k : ℝ) (hk : k ∈ Helmholtz.Data.band K) : K₀ ≤ k ∧ N ≤ k := by
    have hh : K/2 ≤ k := hk.1
    constructor <;> linarith
  constructor
  · intro u hu v hv' h₃ h₄ k hk
    refine ⟨fun _ => ?_,fun _ => h₀ u v h₃ h₄⟩
    obtain ⟨hk',hkn⟩ := hlow k hk
    have hx := hc a ha ha₁ N hn k hk'
    exact bornE_pair c h hu hv' h₃ h₄
      (hx u hu a (abs_of_pos ha) (Or.inl h₃))
      (hx v hv' (-a) ((abs_neg _).trans (abs_of_pos ha)) (Or.inl h₄))
      (hp.trans_le hkn) hp ha hC hD hW₂ (budgetE_both hdec hn hkn (le_max_right _ _)).1
  · intro u hu v hv' h₃ h₄ k hk
    refine ⟨fun _ => ?_,fun _ => h₁ u v h₃ h₄⟩
    obtain ⟨hk',hkn⟩ := hlow k hk
    have hx := hc a ha ha₁ N hn k hk'
    exact bornE_pair c h hu hv' h₃ h₄
      (hx u hu a (abs_of_pos ha) (Or.inr h₃))
      (hx v hv' (-a) ((abs_neg _).trans (abs_of_pos ha)) (Or.inr h₄))
      (hp.trans_le hkn) hp ha hC hD hW₂ (budgetE_both hdec hn hkn (le_max_right _ _)).2

theorem physicalProfilesE (c : ClassicalFacts H) (hB : 1/2 < B) (hm : 5 ≤ (l:ℝ)+β)
    (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (h : ForwardProblem (smallClass l β ε) F)
    (hcut : cutProfilesE (smallClass l β ε) ((l:ℝ)+β)) :
    ∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ W : ℝ, W₀ ≤ W → ProfileEstimates B W F l β ε := by
  obtain ⟨W₀,h₀,H₀⟩ := responseE_both c hB hm hb hv he h hcut
  exact ⟨W₀,h₀,fun W hW => profiles_of_chords (by linarith)
    (by linarith) (H₀ W hW)⟩

end Helmholtz.P1S5Flow.Perturb
end
