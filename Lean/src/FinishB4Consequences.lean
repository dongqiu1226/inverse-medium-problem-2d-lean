import FinishB4Cutoff
import FinishB4Square

/-! Consequences of Theorem 1.2. With precision beyond every exponential
the band and mean moduli have order Q^(-m) = o(K^(-m)). This does not
claim an improved sharp lower bound at a single wavenumber. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Data
open Helmholtz.P1S5Flow (smallClass smallClass_distinct)
open Set Filter
open scoped Topology
set_option maxHeartbeats 2600000

variable {S : Set Medium} {F : Forward} {J : Medium → Medium → ℝ}
  {m K δ d ψ Q c C A Ω : ℝ} {t : ℝ → ℝ}

theorem Bracket.compare (h : Bracket c C ψ Ω) (hc : 0 < c) (hC : 0 < C)
    (hu : Q ≤ ψ ∧ ψ ≤ A*Q) : Bracket c (C*A) Q Ω :=
  ⟨(mul_le_mul_of_nonneg_left hu.1 hc.le).trans h.1,
    h.2.trans ((mul_le_mul_of_nonneg_left hu.2 hC.le).trans_eq (mul_assoc _ _ _).symm)⟩

theorem MeanBand.compare (h : MeanBand S F J K δ c C ψ) (hc : 0 < c) (hC : 0 < C)
    (hu : Q ≤ ψ ∧ ψ ≤ A*Q) : MeanBand S F J K δ c (C*A) Q :=
  ⟨h.1.compare hc hC hu,h.2.compare hc hC hu⟩

theorem SharpRates.superexponential (h : SharpRates S F m) (ht : ∀ᶠ K in atTop, 0 < t K)
    (hl : Tendsto (fun K => Real.log (1/t K)/K) atTop atTop) :
    Tendsto (fun K => effectiveRadius K (t K)/K) atTop atTop ∧
    Tendsto (fun K => effectiveRadius K (t K)^(-m) / K^(-m)) atTop (𝓝 0) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ K : ℝ in atTop,
      let δ := t K
      let Q := effectiveRadius K δ
      MeanBand S F energyError K δ c C (Q^(-m)) ∧
      MeanBand S F uniformError K δ c C (Q^(-m)) := by
  obtain ⟨c,C,hc,hC,h₁⟩ := h.mean zero_lt_one
  obtain ⟨q,_⟩ := h
  have hm := q.hm
  refine ⟨cutoff_ratio ht hl,tail_ratio (by linarith) ht hl,c,C * sharpFactor q.N,hc,
    mul_pos hC (sharpFactor_pos _),?_⟩
  filter_upwards [h₁,ht,eventually_ge_atTop (2:ℝ),
    hl.eventually (eventually_ge_atTop (1:ℝ))] with K h₂ hd hK hk
  have h₃ : K ≤ Real.log (1/t K) := by
    simpa only [one_mul] using (le_div_iff₀ (by linarith : 0 < K)).mp hk
  obtain ⟨h₄,h₅⟩ := h₂ (t K) hd (high_precision hK hd h₃).1
  have ha : 1/2 ≤ m/(m+1/2) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hb : 1/2 ≤ m/(m+3/2) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  exact ⟨h₄.compare hc hC (tail_compare q.hN hK hd h₃ ha (by linarith : 1/2 ≤ m+1/2)),
    h₅.compare hc hC (tail_compare q.hN hK hd h₃ hb (by linarith : 1/2 ≤ m))⟩

/-- No extra continuity assumption is required for RMS observations on the
physical small ball. Both tests include membership in the actual band L². -/
theorem small_square {l : ℕ} {β ε : ℝ} {H : Radial.Profile}
    (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (p : HourD.ClassicalFacts H) (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (h : SharpRates (smallClass l β ε) F ((l:ℝ)+β))
    (hu : UpperRates (smallClass l β ε) F ((l:ℝ)+β)) (hd : 0 < d) :
    let S := smallClass l β ε
    let m := (l:ℝ)+β
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      SquareBand S F energyError K δ c C (psi2 m K δ (effectiveRadius K δ)) ∧
      SquareBand S F uniformError K δ c C (psiInf m K δ (effectiveRadius K δ)) := by
  obtain ⟨u,hu',_⟩ := smallClass_distinct hm hb hv he
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  refine h.square hu ⟨u,hu'⟩ ?_ hd
  intro n hn
  have h₁ : ContDiff ℝ 1 n.n := (Smoothing.native (small_regular hn)).of_le
    (by exact_mod_cast hl)
  exact (HourD.forward_continuous p f hn h₁).mono (fun x hk => (show (0:ℝ) < x from zero_lt_one.trans_le hk))

#print axioms SharpRates.superexponential
#print axioms small_square
end Helmholtz.Simple.Diff
end
