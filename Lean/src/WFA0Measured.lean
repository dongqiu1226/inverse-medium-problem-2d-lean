import WFA0Radius

/-! Theorem 1.1. Transfer the pre-summation estimates to any comparison
observable, including the near field with the bound of Lemma 2.3. -/
noncomputable section
open Set Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Main Helmholtz2D.Radius
namespace Helmholtz.WFA0

def Comparison (S : Set Medium) (F : Forward) (e : Medium → Medium → ℝ → ℝ)
    (k₀ A : ℝ) : Prop :=
  ∀ a ∈ S, ∀ z ∈ S, ∀ k, k₀ ≤ k → mismatch F a z k ≤ A * e a z k

def Measured (S : Set Medium) (e : Medium → Medium → ℝ → ℝ)
    (k₀ K₀ α σ s r q : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ z ∈ S, ∀ K κ δ : ℝ,
    validWindow k₀ K₀ α K κ → 0 < δ → (∀ k ∈ Icc κ K, e a z k ≤ δ) →
    energyError a z ≤ C * (penalty σ κ k₀ δ + radius K δ ^ (-s)) ∧
    uniformError a z ≤ C * (penalty σ κ k₀ δ ^ r + radius K δ ^ (-q))

variable {S : Set Medium} {F : Forward} {e : Medium → Medium → ℝ → ℝ}
    {k₀ K₀ α σ c H B A s r q : ℝ}

private theorem transfer (hk : 0 < K₀) (ha : 0 < A) (hc : Comparison S F e k₀ A)
    (hs : 0 ≤ s) (hq : 0 ≤ q)
    (h : stabilityStatement S F k₀ K₀ α σ s r q) :
    Measured S e k₀ K₀ α σ s r q := by
  let L := max 1 A
  have hL : 1 ≤ L := le_max_left _ _
  have hp := zero_lt_one.trans_le hL
  obtain ⟨C,hC,est⟩ := h
  let M := max (max (L) (L^s)) (max (L^r) (L^q))
  have hm : 0 < M := by unfold M; positivity
  refine ⟨C*M,by positivity,?_⟩
  intro a ha' z hz K κ δ hw hd hδ
  have hk' := hk.trans_le hw.1
  have hκ : k₀ ≤ κ := hw.2.elim (fun h => h.ge) (fun h => h.1)
  have hon : onSet F (Icc κ K) (L*δ) a z := by
    intro k hmem
    exact (hc a ha' z hz k (hκ.trans hmem.1)).trans
      ((mul_le_mul_of_nonneg_left (hδ k hmem) ha.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le))
  have hD : 0 < penalty σ κ k₀ δ := mul_pos (Real.exp_pos _) hd
  have hQ := hk'.trans_le (radius_ge hk' hd)
  have he := est a ha' z hz K κ (L*δ) hw (mul_pos hp hd) hon
  rw [show penalty σ κ k₀ (L*δ) = L * penalty σ κ k₀ δ by unfold penalty; ring] at he
  have h₂ := scale_rate (r:=1) hL hk' hd hD hs
  simp only [Real.rpow_one] at h₂
  constructor
  · rw [mul_assoc]
    exact he.1.trans (mul_le_mul_of_nonneg_left
      (h₂.trans (mul_le_mul_of_nonneg_right (show max (L) (L^s) ≤ M from le_max_left _ _) (add_nonneg hD.le (Real.rpow_nonneg hQ.le (-s))))) hC.le)
  · rw [mul_assoc]
    exact he.2.trans (mul_le_mul_of_nonneg_left
      ((scale_rate (r:=r) hL hk' hd hD hq).trans
        (mul_le_mul_of_nonneg_right (show max (L^r) (L^q) ≤ M from le_max_right _ _) (add_nonneg (Real.rpow_nonneg hD.le r) (Real.rpow_nonneg hQ.le (-q))))) hC.le)

theorem measured_c11 (hk : 0 < K₀) (ha : 0 < A) (hc : Comparison S F e k₀ A)
    (hH : 1 ≤ H) (h : sources S F 4 2 k₀ K₀ α σ c H B) :
    Measured S e k₀ K₀ α σ 2 (4/5) 2 :=
  transfer hk ha hc (by norm_num) (by norm_num) (c11 hH h)

theorem measured_h52 (hk : 0 < K₀) (ha : 0 < A) (hc : Comparison S F e k₀ A)
    (hH : 1 ≤ H) (h : sources S F 3 (5/2) k₀ K₀ α σ c H B) :
    Measured S e k₀ K₀ α σ (5/2) (3/4) (3/2) :=
  transfer hk ha hc (by norm_num) (by norm_num) (h52 hH h)

#print axioms measured_c11
#print axioms measured_h52
end Helmholtz.WFA0
end


