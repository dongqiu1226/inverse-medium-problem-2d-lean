import Helmholtz.SimpleExamples

/-!
Paper Theorem 1.2, lines 2104–2148, classification C.
Close the amplitude and frequency choices at both m=5 endpoints.
The small- and large-frequency scattering estimates remain explicit
obligations; in particular, no bound by the measurement tolerance is assumed.
-/
noncomputable section
namespace Helmholtz.Simple
open Filter Helmholtz.Data

/-- Paper 2111, 2122–2123 and 2144–2148, C. The same a works at both endpoints. -/
theorem choose_amplitude {C a₀ : ℝ} (hC : 0 ≤ C) (ha₀ : 0 < a₀) :
    ∃ a : ℝ, 0 < a ∧ a ≤ a₀ ∧ a ≤ 1 ∧ C*a ≤ 1/4 ∧ C*a^2 ≤ 1/4 := by
  let a := min a₀ (1/(4*(C+1)))
  have ha : 0 < a := by unfold a; positivity
  have ht : a*(4*(C+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have haC := mul_nonneg hC ha.le
  have h₁ : a ≤ 1 := by nlinarith
  have hb : C*a ≤ 1/4 := by nlinarith
  refine ⟨a, ha, min_le_left _ _, h₁, hb, ?_⟩
  rw [sq, ← mul_assoc]
  exact (mul_le_of_le_one_right haC h₁).trans hb

/-- Paper 2147, C. The two terms with vanishing powers use a, not an o(1) claim. -/
theorem crossover_budget {C a N : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hb : C*a ≤ 1/4)
    (hb' : C*a^2 ≤ 1/4) (hN : (4*C+1)^2 ≤ N) :
    C*a + C*a^2 ≤ 1 ∧ 2*(C*a) + 2*C*N^(-(1:ℝ)/2) ≤ 1 := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hs : 4*C+1 ≤ Real.sqrt N := by
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 4*C+1)] using Real.sqrt_le_sqrt hN
  have he : 2*C*N^(-(1:ℝ)/2) ≤ 1/2 := by
    rw [neg_div, Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      div_le_iff₀ (Real.sqrt_pos.2 hn)]
    linarith
  constructor <;> linarith

/-- Paper 2112, C. A single large-frequency threshold gives any prescribed
lower bound on N for all tolerances and both choices j=0,1. -/
theorem uniform_scale_threshold {m d X : ℝ} (hm : 5 ≤ m) (hd : 0 < d) (hx : 1 ≤ X) :
    ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) → ∀ j : ℝ,
      0 ≤ j → j ≤ 1 → X ≤ perturbationScale m j K δ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (X^(m+1/2+1))]
    with K hK hX
  intro δ hδ hδ' j hj hj'
  have hK₀ := zero_lt_one.trans_le hK
  have hx₀ := zero_lt_one.trans_le hx
  have hδ₁ := hδ'.trans (Real.rpow_le_one_of_one_le_of_nonpos hK (neg_nonpos.mpr hd.le))
  have hbase : X^(m+1/2+j) ≤ K/δ := by
    refine (Real.rpow_le_rpow_of_exponent_le hx (show m+1/2+j ≤ m+1/2+1 by linarith)).trans ?_
    exact hX.trans ((le_div_iff₀ hδ).mpr (mul_le_of_le_one_right hK₀.le hδ₁))
  have he : 0 < m+1/2+j := by linarith
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le _) hbase (inv_nonneg.mpr he.le)
  rw [← Real.rpow_mul hx₀.le, mul_inv_cancel₀ he.ne', Real.rpow_one] at hp
  exact hp

/-- The two unabsorbed estimates from 2121, 2134 and 2144 for a concrete
pair of media. Each estimate is on the full frequency band. -/
def Unabsorbed (S : Set Medium) (F : Forward) (J : Medium → Medium → ℝ)
    (m j a C c K N : ℝ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, c*N^(-m) ≤ J x y ∧
    ∀ k ∈ Data.band K,
      (K ≤ N^((m+j+1)/2) →
        mismatch F x y k ≤ (C*a)*(K*N^(-(m+j)-1/2)) +
          C*a^2*(K^((5:ℝ)/2)*N^(-2*m-2*j))) ∧
      (N^((m+j+1)/2) < K →
        mismatch F x y k ≤ (C*a)*(K*N^(-(m+j)-1/2)) +
          C*(K*N^(2-2*m)) + C*a*N^(2-m) + C*K⁻¹)

/-- Paper 2112–2148, C. Converts unabsorbed estimates to the existing
sampling interface without asking either example for a smallness budget. -/
theorem amplitude_to_sample {S : Set Medium} {F : Forward} {J : Medium → Medium → ℝ}
    {m j a C c K δ : ℝ} (hm : 5 ≤ m) (hj : 0 ≤ j) (hC : 0 ≤ C)
    (ha : 0 < a) (hb : C*a ≤ 1/4) (hb' : C*a^2 ≤ 1/4) (hδ : 0 < δ) (hk : δ ≤ K)
    (hN : (4*C+1)^2 ≤ perturbationScale m j K δ)
    (raw : Unabsorbed S F J m j a C c K (perturbationScale m j K δ)) :
    PerturbationFamily S F J m j K δ (perturbationScale m j K δ) c := by
  obtain ⟨x,hx,y,hy,size,data⟩ := raw
  obtain ⟨h₁,h₂⟩ := crossover_budget hC ha hb hb' hN
  obtain ⟨_,_,he⟩ := perturbation_identities hm hj hδ hk
  refine ⟨x,hx,y,hy,size,C*a,C*a^2,C,by positivity,by positivity,hC,h₁,h₂,?_⟩
  intro k h
  simpa only [he] using data k h

/-- Paper Theorem 1.2, lines 2111–2148, C. Select amplitude first,
then one positive lower constant and a frequency threshold for both norms.
The sample theorem is only needed when N ≤ K/8. -/
theorem simultaneous_amplitude {S : Set Medium} {F : Forward} {m D d C a₀ : ℝ}
    (hm : 5 ≤ m) (hd : 0 < d) (hC : 0 ≤ C) (ha₀ : 0 < a₀)
    (samples : ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c X : ℝ, 0 < c ∧
      ∀ᶠ K : ℝ in atTop, ∀ N : ℝ, X ≤ N → N ≤ K/8 →
        Unabsorbed S F energyError m 0 a C c K N ∧
        Unabsorbed S F uniformError m 1 a C c K N) :
    TwoPerturbations S F m D d := by
  obtain ⟨a,ha,ha',_,hb,hb'⟩ := choose_amplitude hC ha₀
  obtain ⟨c,X,hc,build⟩ := samples a ha ha'
  let Y := max 1 (max X ((4*C+1)^2))
  refine ⟨c,hc,?_⟩
  filter_upwards [build, eventually_ge_atTop (1:ℝ),
    uniform_scale_threshold hm hd (show 1 ≤ Y from le_max_left _ _)] with K hbuild hK hlarge
  intro δ hδ hδ' _
  have hk : δ ≤ K := (hδ'.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hK (neg_nonpos.mpr hd.le))).trans hK
  have h₀ := hlarge δ hδ hδ' 0 le_rfl zero_le_one
  have h₁ := hlarge δ hδ hδ' 1 zero_le_one le_rfl
  have hx : X ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  have hn : (4*C+1)^2 ≤ Y := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · intro h
    exact amplitude_to_sample hm le_rfl hC ha hb hb' hδ hk (hn.trans h₀)
      (hbuild _ (hx.trans h₀) h).1
  · intro h
    exact amplitude_to_sample hm zero_le_one hC ha hb hb' hδ hk (hn.trans h₁)
      (hbuild _ (hx.trans h₁) h).2

#print axioms choose_amplitude
#print axioms crossover_budget
#print axioms uniform_scale_threshold
#print axioms amplitude_to_sample
#print axioms simultaneous_amplitude
end Helmholtz.Simple
end
