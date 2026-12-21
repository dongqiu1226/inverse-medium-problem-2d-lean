import FinishAData

/-! A single constant for all representatives of the measured data.
The rescaled far-field norm serves only as a numerical lower bound
on each measured error. It is never used as a near-field solution. -/
noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.HourD Helmholtz.Direct.Comparison
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Nontrapping Helmholtz2D.Radius
namespace Helmholtz.Main.Block41

variable {H : Radial.Profile} {S : Set Medium} {F : Forward}
    {s r q k₀ K₀ α σ : ℝ}

def UniformNear (S : Set Medium) (k₀ K₀ α σ s r q : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ G : Forward, ForwardProblem S G →
    ∀ e, NearData S G e → ∀ m ∈ S, ∀ n ∈ S, ∀ K κ δ : ℝ,
      validWindow k₀ K₀ α K κ → 0 < δ → (∀ k ∈ Icc κ K, e m n k ≤ δ) →
      energyError m n ≤ C * (penalty σ κ k₀ δ + radius K δ ^ (-s)) ∧
      uniformError m n ≤ C * (penalty σ κ k₀ δ ^ r + radius K δ ^ (-q))

theorem near_uniform (c : ClassicalFacts H) (hk : 0 < k₀) (hK : k₀ < K₀)
    (hs : 0 ≤ s) (hq : 0 ≤ q)
    (agree : ∀ G : Forward, ForwardProblem S G →
      ∀ m ∈ S, ∀ k : ℝ, 0 < k → F m k = G m k)
    (h : stabilityStatement S F k₀ K₀ α σ s r q) :
    UniformNear S k₀ K₀ α σ s r q := by
  obtain ⟨B,_,hc⟩ := measured_comparison c.nicholson c.relations c.exterior
    WFA2.circle_parseval hk
  let A := max 1 B
  have ha : 1 ≤ A := le_max_left _ _
  have hp := zero_lt_one.trans_le ha
  let d := fun m n k => mismatch F m n k / A
  have comp : WFA0.Comparison S F d k₀ A := by
    intro m _ n _ k _
    exact le_of_eq (mul_div_cancel₀ (mismatch F m n k) hp.ne').symm
  obtain ⟨C,hC,Hd⟩ := near_measurement (hk.trans hK) ha comp hs hq h
  refine ⟨C,hC,?_⟩
  intro G hG e he m hm n hn K κ δ hw hd hu
  obtain ⟨W,u,labels,obs,meas⟩ := he
  apply Hd m hm n hn K κ δ hw hd
  intro k ht
  have hκ : k₀ ≤ κ := hw.2.elim (fun hz => hz.ge) (fun hz => hz.1)
  have hl := hκ.trans ht.1
  have hpos := hk.trans_le hl
  refine le_trans ?_ (hu k ht)
  change mismatch F m n k / A ≤ e m n k
  rw [div_le_iff₀ hp,mul_comm (e m n k),mismatch,agree G hG m hm k hpos,
    agree G hG n hn k hpos]
  change mismatch G m n k ≤ _
  rw [labels.error hm hn hpos,meas m hm n hn k hpos]
  exact (hc k hl W _ _ _ _ (fun x hx => m.exterior x hx.le)
    (fun x hx => n.exterior x hx.le) (obs _ hm _ hpos) (obs _ hn _ hpos)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

#print axioms near_uniform
end Helmholtz.Main.Block41
end
