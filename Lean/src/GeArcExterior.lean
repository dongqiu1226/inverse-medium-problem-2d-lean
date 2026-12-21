import GeArcReciprocal

/-!
Lemma 5.6, lines 1751 and 1771–1774. Classification C.
The off-critical contribution uses the original complex integral,
with separate A and k⁻¹ B terms.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def incident (κ k a b : ℝ) (φ : Scalar) (f F : ZAmp) :=
  modulated κ a b φ (fun t ↦ f t + F t/(k:ℂ))

variable {a b M δ κ k : ℝ} {φ v w z : Scalar} {f g h F G : ZAmp}

theorem incident_split (hab : a ≤ b) (κ k : ℝ) (hp : First φ v a b)
    (hf : FirstZ f g a b) (hF : FirstZ F G a b) :
    incident κ k a b φ f F =
      modulated κ a b φ f + modulated κ a b φ F/(k:ℂ) := by
  have hi := modulated_mem hab κ hp hf.cont
  have hj := (modulated_mem hab κ hp hF.cont).mul_const (k:ℂ)⁻¹
  unfold incident modulated
  simp only [div_eq_mul_inv,mul_add,← mul_assoc]
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_mul_const]

theorem nonstationary (hab : a ≤ b) (hm : 0 ≤ M) (hd : 0 < δ)
    (hk : 0 < k) (hκ : 0 < |κ|) (hp : First φ v a b)
    (hv : Twice v w z a b)
    (hl : ∀ t ∈ Icc a b, δ ≤ |v t| ∧ |w t| ≤ M ∧ |z t| ≤ M)
    (hf : FirstZ f g a b) (hg : FirstZ g h a b)
    (he : f a = 0 ∧ f b = 0) (he' : g a = 0 ∧ g b = 0)
    (hc : ∀ t ∈ Icc a b, ‖f t‖ ≤ M ∧ ‖g t‖ ≤ M ∧ ‖h t‖ ≤ M)
    (hF : FirstZ F G a b) (hG : F a = 0 ∧ F b = 0)
    (hj : ∀ t ∈ Icc a b, ‖F t‖ ≤ M ∧ ‖G t‖ ≤ M) :
    ‖incident κ k a b φ f F‖ ≤
      offCost a b M (recipCost M δ) * (1/|κ|^2 + 1/(k*|κ|)) := by
  obtain ⟨hu,hi⟩ := recip_regular hv hd (fun t ht ↦ (hl t ht).1)
  rw [incident_split hab κ k hp hf hF]
  exact off_decay hab hm (by unfold recipCost; positivity : 0 ≤ recipCost M δ)
    hk hκ hp hf hg hu hi he he' hc
    (fun t ht ↦ recip_bound hm hd (hl t ht).1 (hl t ht).2.1 (hl t ht).2.2) hF hG hj

theorem offCost_nonneg (hab : a ≤ b) (hm : 0 ≤ M) (hd : 0 < δ) :
    0 ≤ offCost a b M (recipCost M δ) := by
  have h := sub_nonneg.mpr hab
  unfold offCost recipCost
  positivity

#print axioms incident_split
#print axioms nonstationary
#print axioms offCost_nonneg
end Helmholtz.Simple.FiniteMorse.RealArc
end
