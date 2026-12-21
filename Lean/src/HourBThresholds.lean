import HourBCoarse
import Helmholtz.SimplePaper

/-! Uniform parameter choice for the upper half of Theorem 1.2. The
frequency cutoff also enforces the large-k condition on the optical data.
The data threshold is independent of the chosen frequency and pair. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data
open scoped Real
set_option maxHeartbeats 1200000

structure Choices (m k₀ C E Z₀ : ℝ) (p : Parameters m) : Prop where
  price : C ≤ p.C
  smallC : p.c ≤ 1
  prior : Z₀ ≤ p.B*p.c^m
  tail : C*(1+p.c^(-m)) ≤ p.B
  root : 4*p.C^2 ≤ p.b^((1:ℝ)/2)
  finalScale : p.C*(p.c^((3:ℝ)/2)*fineCost m p.C p.b+p.c^((3:ℝ)/2)+p.c) ≤ 1/2
  frequency : ∀ K : ℝ, p.K₀ < K → ∀ k ∈ Data.band K,
    k₀ ≤ k ∧ 1 ≤ k ∧ k⁻¹ ≤ 1/2 ∧ p.b*k⁻¹ ≤ 1 ∧
      p.C*(p.C^2*p.C^((11:ℝ)/15)*k⁻¹^((13:ℝ)/75)) ≤ 1/2
  threshold : ∀ t r X : ℝ, 0 ≤ r → r ≤ t → t ≤ p.t₀ → 0 ≤ X →
    X ≤ firstCost E*((t+r)*r+(t+r)^(m+1))^((4:ℝ)/5) →
      p.C^2*X^((1:ℝ)/15) ≤ 1/2

theorem choose_parameters {m k₀ C E Z₀ : ℝ} (hm : 5 ≤ m)
    (hC : 0 < C) (he : 0 < E) (hz : 0 ≤ Z₀) :
    ∃ p : Parameters m, Choices m k₀ C E Z₀ p := by
  have hf : 0 < firstCost E := by unfold firstCost; positivity
  obtain ⟨b,c,B,r₀,hb,hc,hc₁,hB,hr,hr',hroot,hscale,hprior,hcut⟩ :=
    uniform_fine_cutoffs (m:=m) hC hz
  obtain ⟨t₀,ht,ht',hco⟩ := uniform_coarse_cutoff hC hf hm
  obtain ⟨N,hN⟩ := exists_nat_gt (m+1)
  let L := max B (C*(1+c^(-m)))
  let K₀ := 2*max 1 (max k₀ r₀⁻¹)
  let A := max 1 (singleCost m C b L * (2:ℝ)^m)
  have h₁ : B ≤ L := le_max_left _ _
  have h₂ : 2 ≤ K₀ := by
    unfold K₀
    linarith only [le_max_left (1:ℝ) (max k₀ r₀⁻¹)]
  let p : Parameters m :=
    { C := C, b := b, c := c, B := L, K₀ := K₀, t₀ := t₀
      A := A, D := 1, a := 1, N := N, hm := hm, hC := hC
      hb := hb, hc := hc, hB := hB.trans_le h₁, hK₀ := h₂
      ht₀ := ht, ht₁ := by linarith
      hA := zero_lt_one.trans_le (le_max_left _ _)
      hD := le_rfl, ha := zero_lt_one, hN := hN.le
      dominates := le_max_right _ _ }
  refine ⟨p,le_rfl,hc₁,hprior.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)),
    le_max_right _ _,hroot,hscale,?_,hco⟩
  intro K hK k hk
  have h₃ : max 1 (max k₀ r₀⁻¹) ≤ k := by
    change 2*max 1 (max k₀ r₀⁻¹) < K at hK
    linarith only [hK,show K/2 ≤ k from hk.1]
  have hk₁ := (le_max_left _ _).trans h₃
  have hk₂ := (le_max_right _ _).trans h₃
  have hk₀ := zero_lt_one.trans_le hk₁
  have hi : k⁻¹ ≤ r₀ := by
    simpa [one_div] using one_div_le_one_div_of_le (inv_pos.mpr hr) ((le_max_right _ _).trans hk₂)
  exact ⟨(le_max_left _ _).trans hk₂,hk₁,hi.trans hr',hcut k⁻¹ (inv_pos.mpr hk₀).le hi⟩

#print axioms choose_parameters
end Helmholtz.Simple.Upper
end
