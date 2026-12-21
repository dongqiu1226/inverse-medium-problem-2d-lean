import Helmholtz.P1S4TermContinuous

/-! Lemma 4.7. Expand three independently partitioned kernels.
The two spatial integrals are Bochner integrals and their
integrability is proved for every term, including zero factors. -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.P1S4Actual
open Helmholtz.P1S4Integral
namespace Helmholtz.WFA3

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
variable {q v : Plane → ℂ}

theorem inner_int {L : Plane → ℂ} {K : Plane → Plane → ℂ}
    (hL : Continuous L) (hK : Continuous (Function.uncurry K)) (hq : Test q) (y : Plane) :
    Integrable (fun z => L z * (q z * K z y)) := by
  have hc : Continuous (fun z => K z y) := hK.comp (continuous_id.prodMk continuous_const)
  exact (hL.mul (hq.cont.mul hc)).integrable_of_hasCompactSupport
    (hq.compact.mul_right.mul_left)

theorem outer_int {L N : Plane → ℂ} {K : Plane → Plane → ℂ}
    (hL : Continuous L) (hN : Continuous N) (hK : Continuous (Function.uncurry K))
    (hq : Test q) (hv : Test v) :
    Integrable (fun y => N y * (v y * ∫ z, L z * (q z * K z y))) := by
  let G := fun y z => L z * (q z * K z y)
  have hG : Continuous (Function.uncurry G) :=
    (hL.comp continuous_snd).mul ((hq.cont.comp continuous_snd).mul
      (hK.comp (continuous_snd.prodMk continuous_fst)))
  have hi := test_integral hG hq (by intro y z hz; simp [G,hz])
  exact (hN.mul (hv.cont.mul hi)).integrable_of_hasCompactSupport
    (hv.compact.mul_right.mul_left)

theorem expand_inner {L : ι → Plane → ℂ} {K : κ → Plane → Plane → ℂ}
    (hL : ∀ i, Continuous (L i)) (hK : ∀ j, Continuous (Function.uncurry (K j)))
    (hq : Test q) (y : Plane) :
    (∫ z, (∑ i, L i z) * (q z * ∑ j, K j z y)) =
    ∑ i, ∑ j, ∫ z, L i z * (q z * K j z y) := by
  have h (i j) := inner_int (hL i) (hK j) hq y
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => h i j)

theorem expand_term {L : ι → Plane → ℂ} {K : κ → Plane → Plane → ℂ}
    {N : ν → Plane → ℂ} (hL : ∀ i, Continuous (L i))
    (hK : ∀ j, Continuous (Function.uncurry (K j)))
    (hN : ∀ k, Continuous (N k)) (hq : Test q) (hv : Test v) (w : ℂ) :
    w * term (fun z => ∑ i, L i z) (fun y => ∑ k, N k y)
      (fun z y => ∑ j, K j z y) q v =
    ∑ a : ν × ι × κ, w * term (L a.2.1) (N a.1) (K a.2.2) q v := by
  have h (k i j) := outer_int (hL i) (hN k) (hK j) hq hv
  have hi (k i) := integrable_finsetSum Finset.univ (fun j _ => h k i j)
  have hk (k) := integrable_finsetSum Finset.univ (fun i _ => hi k i)
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [term, expand_inner hL hK hq, Finset.sum_mul, Finset.mul_sum,
    Fintype.sum_prod_type]
  rw [integral_finsetSum _ (fun k _ => hk k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun i _ => hi k i)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => h k i j)

#print axioms inner_int
#print axioms outer_int
#print axioms expand_inner
#print axioms expand_term
end Helmholtz.WFA3
end
