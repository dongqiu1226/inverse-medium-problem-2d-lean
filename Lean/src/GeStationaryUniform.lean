import GeStationaryAmplitudes

/-!
Lemma 5.7, lines 1878–1885. Classification C.
One coefficient budget works for all three products, before k,
the two interior points, the arc or the member of the family.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

def ampCost (A : ℝ) := 64*A*(jetCost A)^2

theorem ampCost_pos {A : ℝ} (ha : 1 ≤ A) : 0 < ampCost A := by
  have hh := zero_lt_one.trans_le ha
  unfold ampCost jetCost
  positivity

variable {F : Optics} {R A k : ℝ} {q : PairX} {χ : ℝ → ℝ}

theorem main_regular (h : F.Regular R A) (hx : q.1 ∈ ball (0:Plane) R)
    (hz : q.2 ∈ ball (0:Plane) R) (hc : Controlled 3 A χ) (σ τ : Bool) :
    Controlled 3 (ampCost A) (mainAmplitude F σ τ χ q) := by
  apply (hc.multiply ((h.jet hx σ).1.multiply (h.jet hz τ).1)).mono
  unfold ampCost
  exact le_of_eq (by ring)

theorem lower_regular (h : F.Regular R A) (hx : q.1 ∈ ball (0:Plane) R)
    (hz : q.2 ∈ ball (0:Plane) R) (hc : Controlled 3 A χ)
    (hk : 1 ≤ k) (σ τ : Bool) :
    Controlled 1 (ampCost A) (lowerAmplitude F σ τ χ k q) := by
  obtain ⟨ha,hb⟩ := h.jet hx σ
  obtain ⟨hc',hd⟩ := h.jet hz τ
  have hi := controlled_const 1 Complex.I Complex.norm_I.le
  have hk' : ‖(k:ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hk)]
    exact inv_le_one_of_one_le₀ hk
  have h₀ := ha.down.down.complexify.multiply hd.complexify
  have h₁ := hb.complexify.multiply hc'.down.down.complexify
  have h₂ := (controlled_const 1 _ hk').multiply (hb.complexify.multiply hd.complexify)
  have h₃ := (hi.multiply (h₀.sum h₁.negate)).sum h₂
  unfold lowerAmplitude
  simp only [sub_eq_add_neg]
  apply (hc.down.down.complexify.multiply h₃).mono
  have hA := zero_lt_one.trans_le h.1
  unfold ampCost
  nlinarith [mul_nonneg hA.le (sq_nonneg (jetCost A))]

theorem amplitude_support (F : Optics) (σ τ : Bool) (χ : ℝ → ℝ) (k : ℝ) (q : PairX) :
    tsupport (mainAmplitude F σ τ χ q) ⊆ tsupport χ ∧
      tsupport (lowerAmplitude F σ τ χ k q) ⊆ tsupport χ := by
  constructor <;> apply closure_mono
  · intro t ht hh
    exact ht (by simp [mainAmplitude,hh])
  · intro t ht hh
    exact ht (by simp [lowerAmplitude,hh])

#print axioms ampCost_pos
#print axioms main_regular
#print axioms lower_regular
#print axioms amplitude_support
end Helmholtz.Paper.Stationary
end
