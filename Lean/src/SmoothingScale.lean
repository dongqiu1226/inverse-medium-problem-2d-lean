import ReferenceResolvent

/- Frequency window for centered smoothing at radius h^β. Both the
time of escape and the threshold in h precede the choice of either
field, the source, the incidence, and the original coefficient. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.LocalResolvent
open Virial

theorem rpow_cut {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioc (0:ℝ) h₀, h^b ≤ p := by
  refine ⟨p^(1/b),Real.rpow_pos_of_pos hp _,?_⟩
  intro h hh
  apply (Real.rpow_le_rpow hh.1.le hh.2 hb.le).trans_eq
  rw [← Real.rpow_mul hp.le,div_mul_cancel₀ _ hb.ne',Real.rpow_one]

theorem scale_identity {h : ℝ} (hh : 0 < h) (β A C : ℝ) :
    A*(C*(h^β)^2)/h = (A*C)*h^(2*β-1) := by
  rw [Real.rpow_sub hh,Real.rpow_one,two_mul,Real.rpow_add hh]
  ring

theorem smooth_response {S : Set Density} {A C R ρ β : ℝ}
    (hA : 0 < A) (hβ : 1/2 < β) (hρ : R < ρ)
    (hS : S.Nonempty) (hc : ∀ m ∈ S, Coefficient m C) (hf : ∀ m ∈ S, flatOutside m R)
    (hl : ∀ m ∈ boundedClosure S C R, leaves m R) :
    ∃ T h₀ : ℝ, 0 < T ∧ 0 < h₀ ∧
      ∀ m ∈ S, ∀ h ∈ Ioc (0:ℝ) h₀,
        ∃ n : Density, ContDiff ℝ ∞ n ∧ Coefficient n C ∧ flatOutside n ρ ∧
          C1Close m n (C*h^β) ∧ (∀ x, |n x-m x| ≤ C*(h^β)^2) ∧
          (∀ X P : ℝ → Plane, solves n X P → ∀ a b : ℝ,
            energy n X P a = 1 → ‖X a‖ ≤ ρ → T ≤ |b-a| → ρ < ‖X b‖) ∧
          (referenceBound m h ρ A → ∀ (L : Wave → ℂ) (z u v : Wave),
            squareOn ρ u → squareOn ρ v → equation h m u L → equation h n v L →
            radiates h (u-z) → radiates h (v-z) →
            mass ρ v ≤ 4*mass ρ u ∧
            mass ρ (v-u) ≤ 4*((A*C)*h^(2*β-1))^2*mass ρ u) := by
  obtain ⟨T,r,ht,hr,hs⟩ := uniform_smoothing hS hc hf hl hρ
  obtain ⟨m₀,hm₀⟩ := hS
  have hC := (hc m₀ hm₀).cp
  obtain ⟨d,hd,h₁⟩ := rpow_cut (by linarith : 0 < β) hr
  obtain ⟨e,he,h₂⟩ := rpow_cut (by linarith : 0 < 2*β-1)
    (by positivity : 0 < (1/2)/(A*C))
  refine ⟨T,min d e,ht,lt_min hd he,?_⟩
  intro m hm h hh
  have hp := hh.1
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hh.2
  obtain ⟨n,hn,hc',hf',hclose,hgap,hexit⟩ :=
    hs m hm (h^β) ⟨Real.rpow_pos_of_pos hp _,h₁ h ⟨hp,h₃⟩⟩
  refine ⟨n,hn,hc',hf',hclose,hgap,hexit,?_⟩
  intro hres L z u v hu hv hmu hnv hou hov
  have hsmall : A*(C*(h^β)^2)/h ≤ 1/2 := by
    rw [scale_identity hp,mul_comm]
    exact (le_div_iff₀ (mul_pos hA hC)).mp (h₂ h ⟨hp,h₄⟩)
  have hb : flatOutside m ρ := fun x hx => hf m hm x (hρ.trans hx)
  have hu' := local_difference hp hA.le (by positivity) hsmall hres
    (hc m hm).diff.continuous hn.continuous hb hf' hgap hu hv hmu hnv hou hov
  rw [scale_identity hp] at hu'
  exact hu'

#print axioms rpow_cut
#print axioms scale_identity
#print axioms smooth_response
end Helmholtz.Concentration.LocalResolvent
end
