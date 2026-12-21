import ScAnnularResponse

/-!
Lemma 4.8, lines 1242–1245. Two localized input
factors kill I−φ(hD) exactly on the full L² space. No
L¹ condition on the test function is needed.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def reflected (p : Plane → ℂ) (ξ : Plane) := conj (p (-ξ))

variable {r R h : ℝ} {φ : Plane → ℝ} {p q : Plane → ℂ} {P : ℝ → Op}

theorem conjugate_incoming (p : Plane → ℂ) (y : Plane) :
    conj (incomingRow p y) = incomingRow (reflected p) y := by
  rw [show reflected p = fun ξ ↦ (fun x ↦ conj (p x)) (-ξ) by rfl,← incoming_reflected (fun x => conj (p x)) y]
  unfold incomingRow inverseIntegral
  rw [← integral_conj]
  simp only [map_mul,starRingEnd_self_apply]

theorem reflected_integrable (hp : Integrable p) : Integrable (reflected p) :=
  hp.comp_neg.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
    hp.comp_neg.aestronglyMeasurable) (by
      filter_upwards with ξ
      simp [reflected])

theorem reflected_sum (hs : sumSupported h r R p q) :
    sumSupported h r R (reflected p) (reflected q) := by
  intro ξ η hp hq
  have hp' : p (-ξ) ≠ 0 := fun he ↦ hp (by simp [reflected,he])
  have hq' : q (-η) ≠ 0 := fun he ↦ hq (by simp [reflected,he])
  have hu := hs _ _ hp' hq'
  rw [show -ξ + -η = -(ξ+η) by abel] at hu
  simpa only [scaled,smul_neg,norm_neg] using hu

theorem reflected_product (hp : Integrable p) (hq : Integrable q)
    (hm : MemLp (incomingRow p) 2 volume) :
    ∃ g : Signal, ∀ᵐ y : Plane,
      g y = conj (incomingRow p y * incomingRow q y) := by
  let F := fun y ↦ conj (incomingRow p y * incomingRow q y)
  let M := ∫ ξ, ‖q ξ‖
  have hc : Continuous F :=
    Complex.continuous_conj.comp ((incoming_cont hp).mul (incoming_cont hq))
  have h : MemLp F 2 volume := by
    apply (hm.norm.const_smul M).mono hc.aestronglyMeasurable
    filter_upwards with y
    change ‖conj (incomingRow p y*incomingRow q y)‖ ≤ ‖M*‖incomingRow p y‖‖
    rw [Complex.norm_conj,norm_mul,mul_comm,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (row_bound hq y) (norm_nonneg _)).trans
      (le_abs_self _)
  exact ⟨h.toLp _,h.coeFn_toLp⟩

theorem annulus_fixed (inv : SmoothInversion) (hi : InverseL1 physicalFrame)
    (hh : 0 < h) (hr : 0 < r) (hφ : SumAnnulus r R φ)
    (hP : Acts physicalFrame P (complexSymbol φ))
    (hp : Integrable p) (hq : Integrable q) (hs : sumSupported h r R p q)
    {g : Signal} (hg : ∀ᵐ y : Plane, g y = conj (incomingRow p y * incomingRow q y)) :
    P h g = g := by
  obtain ⟨hc,hk,_⟩ := annulus_data hr hφ
  have ht : Continuous (scaled h) := by unfold scaled; fun_prop
  have hA := multiplier_kernel hi (hc.continuous.comp ht)
    (scaled_compact hk hh) (hP h hh)
  apply Lp.ext
  filter_upwards [hA g,hg] with x hx he
  rw [hx.2,he,map_mul,conjugate_incoming,conjugate_incoming]
  rw [← reproduce_pair inv hh hr hφ (reflected_integrable hp)
    (reflected_integrable hq) (reflected_sum hs) x]
  apply integral_congr_ae
  filter_upwards [hg] with y hy
  simp only [hy,map_mul,conjugate_incoming,multiplierRow,shellSymbol]


theorem annulus_annihilate (inv : SmoothInversion) (hi : InverseL1 physicalFrame)
    (hh : 0 < h) (hr : 0 < r) (hφ : SumAnnulus r R φ)
    (hP : Acts physicalFrame P (complexSymbol φ))
    (hp : Integrable p) (hq : Integrable q) (hs : sumSupported h r R p q)
    (hm : MemLp (incomingRow p) 2 volume) (f : Signal) :
    let u := f - P h f
    Integrable (fun y : Plane ↦ incomingRow p y * incomingRow q y * u y) ∧
      (∫ y : Plane, incomingRow p y * incomingRow q y * u y) = 0 := by
  obtain ⟨g,hg⟩ := reflected_product hp hq hm
  have hg' := annulus_fixed inv hi hh hr hφ hP hp hq hs hg
  have hsym : SymmetricMap (P h) :=
    symmetric_multiplier (Φ := physical)
      (m := shellSymbol φ h) (hP h hh) (fun ξ ↦ Complex.conj_ofReal _)
  let u := f - P h f
  have he : (fun y : Plane ↦ inner ℂ (g y) (u y)) =ᵐ[volume]
      fun y ↦ incomingRow p y * incomingRow q y * u y := by
    filter_upwards [hg] with y hy
    change u y * conj (g y) = _
    rw [hy,starRingEnd_self_apply,mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) g u).congr he,?_⟩
  rw [← integral_congr_ae he,← L2.inner_def]
  unfold u
  rw [inner_sub_right,← hsym,hg',sub_self]

#print axioms conjugate_incoming
#print axioms reflected_integrable
#print axioms reflected_sum
#print axioms reflected_product
#print axioms annulus_fixed
#print axioms annulus_annihilate

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
