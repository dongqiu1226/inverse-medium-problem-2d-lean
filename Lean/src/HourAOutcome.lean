import HourAPhysical

/-!
A single high-frequency control on the observation rows suffices.
This avoids dependence of the physical input on how many scales are
ultimately chosen in the escape argument.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Set Metric Filter LongChain
open Helmholtz.HourD Helmholtz.Main
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Data (Medium Forward)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)

variable {S : Set Medium} {D : Operators} {H : Radial.Profile} {F : Forward}
    {G : Set (Plane → ℝ)} {a b L d δ C A k₀ K₀ α M : ℝ}

theorem any_band (hcap : RowCap S D 1 2) (ha : 0 < a) (b : ℝ) : RowCap S D a b := by
  obtain ⟨R,t,hR,ht,hr⟩ := hcap
  refine ⟨R,a*t,hR,mul_pos ha ht,?_⟩
  intro x hx h hh hu k hk
  have hp := (div_pos ha hh).trans_le hk.1
  have hs : 1/k < t := by
    rw [div_lt_iff₀ hp]
    apply lt_of_mul_lt_mul_right _ hh.le
    rw [one_mul,mul_assoc]
    have h₀ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hh).mp hk.1) ht.le
    exact hu.trans_le (by rw [mul_comm a]; exact h₀)
  refine hr x hx (1/k) (div_pos zero_lt_one hp) hs k ⟨?_,?_⟩
  · rw [one_div,one_div,inv_inv]
  · rw [one_div,div_inv_eq_mul]
    linarith

theorem unit_from_band (hcap : RowCap S D a b) (ha : 0 < a) (hab : a ≤ b) :
    RowCap S D 1 2 := by
  obtain ⟨R,t,hR,ht,hr⟩ := hcap
  refine ⟨R,t/a,hR,div_pos ht ha,?_⟩
  intro x hx h hh hu k hk
  have hp := (div_pos zero_lt_one hh).trans_le hk.1
  have hs : a/k < t := by
    rw [div_lt_iff₀ hp]
    apply lt_of_mul_lt_mul_right _ hh.le
    rw [mul_assoc t]
    exact (by rw [mul_comm]; exact (lt_div_iff₀ ha).mp hu : a*h < t).trans_le
      (le_mul_of_one_le_right ht.le ((div_le_iff₀ hh).mp hk.1))
  have he : a/(a/k) = k := by field_simp
  exact hr x hx (a/k) (div_pos ha hp) hs k
    ⟨he.le,he.symm.le.trans (div_le_div_of_nonneg_right hab (div_pos ha hp).le)⟩

theorem diagonal_band {δ₀ : ℝ} {μ : Measure Plane}
    [IsProbabilityMeasure μ] {K k : ℝ} (ht : 0 < δ₀) (hc : 0 ≤ C) (ha : 0 < a) (hab : a ≤ b)
    (e : ∀ p : Subtype (nearClass S δ), ∀ h : ℝ, 0 < h → h < δ₀ →
      PairBand D μ p.val G L K k d a b h C)
    (hd : 0 < δ) : RowCap S D 1 2 := by
  refine unit_from_band ?_ ha hab
  refine ⟨C,δ₀,hc,ht,?_⟩
  intro x hx h hh hs q hq
  have hm : nearClass S δ (x,x) := by
    refine ⟨hx,hx,?_⟩
    intro y
    simp [hd.le]
  exact ((e ⟨(x,x),hm⟩ h hh hs).rows q hq).original

theorem raw_c11 (hk : 0 < k₀) (hK : k₀ < K₀) (hα : 0 < α) (hα' : α < 1)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u) (hn : Escapes S)
    (o : OpticalFacts) (c : ClassicalFacts H) (f : ForwardProblem S F)
    (grad : PoissonGradient A) (hA : 0 ≤ A) (hd : 0 < d) (hL : 3/2 < L)
    (hc : PhysicalCuts D G L) (he : ∀ m ∈ G, Eligible d m) (hS : media S ⊆ G)
    (hr : RowCap S D 1 2) (r : RawBlock S D) :
    WindowConclusion S F k₀ K₀ α 2 (4/5) 2 :=
  stability_c11 hk hK hα hα' ha hb hM hp hn o c f
    (inputs c grad hA (prior_c11_class ha hb hM hp) hd hL hc he hS f
      (fun _ _ hlo _ => any_band hr hlo _) r)

theorem raw_h52 (hk : 0 < k₀) (hK : k₀ < K₀) (hα : 0 < α) (hα' : α < 1)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, Sobolev (5/2) M u) (hn : Escapes S)
    (o : OpticalFacts) (c : ClassicalFacts H) (f : ForwardProblem S F)
    (grad : PoissonGradient A) (hA : 0 ≤ A) (hd : 0 < d) (hL : 3/2 < L)
    (hc : PhysicalCuts D G L) (he : ∀ m ∈ G, Eligible d m) (hS : media S ⊆ G)
    (hr : RowCap S D 1 2) (r : RawBlock S D) :
    WindowConclusion S F k₀ K₀ α (5/2) (3/4) (3/2) :=
  stability_h52 hk hK hα hα' ha hb hM hp hn o c f
    (inputs c grad hA (prior_h52_class o hb hM hp) hd hL hc he hS f
      (fun _ _ hlo _ => any_band hr hlo _) r)

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
