import Helmholtz.P1S4Propagation
import Helmholtz.P1S4RuleClosure
import Helmholtz.P1S4DTruncate

/-! Lemma 4.2 (895–898). Spatial endpoints. Isolate the elliptic
regularity needed for a single, time-independent enlarged energy band. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Embed Helmholtz.P1S4Calculus
open Helmholtz.P1S4Mean Helmholtz.P1S4Global Helmholtz.P1S4Resolvent Helmholtz.P1S4Profile
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.WFA0

def Rows (B : ℝ → Op) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ u : Plane → State,
    Realization (B h) u ∧ ∀ j ≤ N, ∀ z, ‖iteratedFDeriv ℝ j u z‖ ≤ C*(h^(j+1))⁻¹

def rowPrice (j : ℕ) (D E : ℝ) :=
  ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ) * ((i.factorial:ℝ)*D) * E

theorem spatial_rows {b : Kernel} {B K : ℝ → Op} (hb : Cutoff b B)
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), P1S4Exterior.spatial b B h) (hk : Rows K) :
    Rows (fun h => B h * K h) := by
  intro N
  obtain ⟨D,hD,h₁⟩ := finite_budget hb N
  obtain ⟨E,hE,h₂⟩ := hk N
  obtain ⟨_,_,h₃⟩ := hb.1
  obtain ⟨C,hC⟩ := ((finite_le_nat N).image (rowPrice · D E)).bddAbove
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,hs,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with h hd hu h₄ h₅ hh hone
  have hp : 0 < h := hh
  have hl : h ≤ 1 := le_of_lt hone
  obtain ⟨u,hu,he⟩ := hu
  let f : Plane → ℂ := fun x => b h (x,0)
  have hf : ContDiff ℝ ∞ f := h₄.1.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Plane => (x,(0:Plane))))
  have hg : ContDiff ℝ ∞ (fun x => conj (f x)) := Complex.conjCLE.contDiff.comp hf
  refine ⟨fun x => conj (f x) • u x,⟨hg.smul hu.smooth,?_⟩,?_⟩
  · intro v
    filter_upwards [h₅.2 (K h v),hu.acts v] with x hx hy
    change B h (K h v) x = _
    rw [hx,hy,inner_smul_left,starRingEnd_self_apply]
  intro j hj x
  have hc : rowPrice j D E ≤ |C|+1 :=
    (hC (mem_image_of_mem _ hj)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine (norm_iteratedFDeriv_smul_le hg hu.smooth x
    (n:=j) (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [rowPrice,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hcj : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro z
    change ‖conj z‖ ≤ _
    simp
  have ha : ‖iteratedFDeriv ℝ i (fun x => conj (f x)) x‖ ≤ (i.factorial:ℝ)*D := by
    refine ((Complex.conjCLE : ℂ →L[ℝ] ℂ).norm_iteratedFDeriv_comp_left
      (hf.contDiffAt (x:=x)) (n:=i) (by exact_mod_cast (le_top : (i:ℕ∞) ≤ ⊤))).trans ?_
    exact (mul_le_mul hcj (P1S4Rows.symbol_slice i h₄.1
      (fun k hk => hd k (hk.trans (hij.trans hj))) x 0) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hpow : (h^(j-i+1))⁻¹ ≤ (h^(j+1))⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_of_le_one hp.le hl (by omega))
  rw [mul_assoc _ E]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity))
    ((he _ (by omega : j-i ≤ N) x).trans (mul_le_mul_of_nonneg_left hpow hE.le))
    (norm_nonneg _) (by positivity)

#print axioms spatial_rows
end Helmholtz.WFA0
end

