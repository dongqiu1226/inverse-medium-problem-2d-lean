import FinishAUniformData
import WFA0Measured

/-! The near observable is the arclength norm of the scattered
fields on the unit circle. Both fields are required to have the
same representatives of the far fields as the data comparison.
The comparison constant does not enter the definition of Q. -/
noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.HourD Helmholtz.Direct.Comparison
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Nontrapping Helmholtz2D.Radius
namespace Helmholtz.Main

variable {H : Radial.Profile} {S : Set Medium} {F : Forward}
    {s r q k₀ K₀ α σ A : ℝ} {e : Medium → Medium → ℝ → ℝ}

def NearData (S : Set Medium) (F : Forward) (e : Medium → Medium → ℝ → ℝ) :=
  ∃ (W : Direct.Acoustic.Forward) (u : Medium → ℝ → TotalField), Labels S F W ∧
    (∀ n ∈ S, ∀ k, 0 < k → Observes W n.n k (u n k)) ∧
    ∀ m ∈ S, ∀ n ∈ S, ∀ k, 0 < k → e m n k = nearError k (u m k) (u n k)

theorem near_data (c : ClassicalFacts H) (hf : ForwardProblem S F)
    (hr : ∀ n ∈ S, ContDiff ℝ 1 n.n) : ∃ e, NearData S F e := by
  classical
  obtain ⟨W,hW,hw⟩ := choose_data hf
  have aux (n : Medium) (k : ℝ) : ∃ u, n ∈ S → 0 < k → Observes W n.n k u := by
    by_cases h : n ∈ S ∧ 0 < k
    · obtain ⟨u,hu⟩ := hW _ ⟨n,h.1,rfl⟩ _ h.2
      exact ⟨u,fun _ hk => physical_observations c.localSource hk (original (hr _ h.1)) hu⟩
    exact ⟨0,fun hn hk => (h ⟨hn,hk⟩).elim⟩
  choose u hu using aux
  exact ⟨fun m n k => nearError k (u m k) (u n k),W,u,hw,
    fun n hn k hk => hu n k hn hk,fun _ _ _ _ _ _ => rfl⟩

theorem NearData.compare (he : NearData S F e) (c : ClassicalFacts H) (hk : 0 < k₀) :
    ∃ A : ℝ, 1 ≤ A ∧ WFA0.Comparison S F e k₀ A := by
  obtain ⟨W,u,hw,hu,he⟩ := he
  obtain ⟨C,_,hc⟩ := measured_comparison c.nicholson c.relations c.exterior
    WFA2.circle_parseval hk
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro m hm n hn k ht
  have hp := hk.trans_le ht
  rw [hw.error hm hn hp,he m hm n hn k hp]
  exact (hc k ht W _ _ _ _ (fun x hx => m.exterior x hx.le)
    (fun x hx => n.exterior x hx.le) (hu _ hm _ hp) (hu _ hn _ hp)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

theorem near_measurement (hk : 0 < K₀) (ha : 1 ≤ A) (hc : WFA0.Comparison S F e k₀ A)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (h : stabilityStatement S F k₀ K₀ α σ s r q) :
    WFA0.Measured S e k₀ K₀ α σ s r q := by
  obtain ⟨C,hC,est⟩ := h
  let M := max (max A (A^s)) (max (A^r) (A^q))
  have hp := zero_lt_one.trans_le ha
  have hm : 0 < M := by unfold M; positivity
  refine ⟨C*M,by positivity,?_⟩
  intro m hm' n hn K κ δ hw hd he
  have hk' := hk.trans_le hw.1
  have hκ : k₀ ≤ κ := hw.2.elim (fun hz => hz.ge) (fun hz => hz.1)
  have he' : onSet F (Icc κ K) (A*δ) m n :=
    fun t ht => (hc m hm' n hn _ (hκ.trans ht.1)).trans
      (mul_le_mul_of_nonneg_left (he t ht) hp.le)
  have ht := est m hm' n hn K κ (A*δ) hw (mul_pos hp hd) he'
  rw [show penalty σ κ k₀ (A*δ) = A * penalty σ κ k₀ δ by unfold Nontrapping.penalty; ring] at ht
  have hD : 0 < penalty σ κ k₀ δ := penalty_pos hd
  have hQ := hk'.trans_le (radius_ge hk' hd)
  have ht₁ := WFA0.scale_rate (r:=1) ha hk' hd hD hs
  simp only [Real.rpow_one] at ht₁
  have ht₂ := WFA0.scale_rate (r:=r) ha hk' hd hD hq
  rw [mul_assoc C M _,mul_assoc C M _]
  exact ⟨ht.1.trans (mul_le_mul_of_nonneg_left (ht₁.trans
    (mul_le_mul_of_nonneg_right (show max A (A^s) ≤ M from le_max_left _ _)
      (add_nonneg hD.le (Real.rpow_nonneg hQ.le _)))) hC.le),
    ht.2.trans (mul_le_mul_of_nonneg_left (ht₂.trans
      (mul_le_mul_of_nonneg_right (show max (A^r) (A^q) ≤ M from le_max_right _ _)
        (add_nonneg (Real.rpow_nonneg hD.le _) (Real.rpow_nonneg hQ.le _)))) hC.le)⟩

#print axioms near_data
#print axioms near_measurement
end Helmholtz.Main
end
