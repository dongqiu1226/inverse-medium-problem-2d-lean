import InxTransfer
import PlaneJump

/-!
Lemma 5.1, 1453 and 1459. Conjugating an outgoing point source does
not preserve the source itself. On angular Fourier columns it replaces
H by −conj H. The absolute value of every two-angle entry is preserved
when only the first source is so replaced. This uses no assertion that
the point-source covariance kernel is real.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.Instability.FirstBorn.Kernels

def mirror (H : ℤ → ℂ) (i : ℤ) := -conj (H i)

theorem mirror_norm (H : ℤ → ℂ) (i : ℤ) : ‖mirror H i‖ = ‖H i‖ := by
  simp [mirror]

theorem reverse_column (H : Profile) (x k : ℝ) (z : Plane) (i : ℤ) :
    signedFactor H x (-i) * cylindrical k (-i) z =
      signedFactor H x i * conj (cylindrical k i z) := by
  cases i with
  | ofNat j =>
    cases j with
    | zero => simp [signedFactor,cylindrical,bessel_conj]
    | succ j =>
      have hp : 0 < Int.ofNat (j+1) := by
        change (0:ℤ) < ((j+1:ℕ) : ℤ)
        exact_mod_cast Nat.succ_pos j
      rw [signedFactor, signedFactor, if_pos (neg_neg_of_pos hp), if_neg hp.not_gt]
      change ((-1:ℂ)^(j+1) * H (j+1) x) *
        ((-1:ℂ)^(j+1) * (conj (Angular.unitCoord z))^(j+1) * bessel (j+1) (k*‖z‖)) =
        (1 * H (j+1) x) * conj ((Angular.unitCoord z)^(j+1) * bessel (j+1) (k*‖z‖))
      rw [map_mul,map_pow,bessel_conj]
      have he : (-1:ℂ)^(j+1) * (-1:ℂ)^(j+1) = 1 := by rw [← mul_pow]; simp
      linear_combination (H (j+1) x * (conj (Angular.unitCoord z))^(j+1) *
        bessel (j+1) (k*‖z‖)) * he
  | negSucc j =>
    rw [signedFactor, signedFactor, if_neg (by omega), if_pos (by omega)]
    change (1 * H (j+1) x) * ((Angular.unitCoord z)^(j+1) * bessel (j+1) (k*‖z‖)) =
      ((-1:ℂ)^(j+1) * H (j+1) x) *
        conj ((-1:ℂ)^(j+1) * (conj (Angular.unitCoord z))^(j+1) * bessel (j+1) (k*‖z‖))
    simp [map_mul,map_pow,bessel_conj]
    have he : (-1:ℂ)^(j+1) * (-1:ℂ)^(j+1) = 1 := by rw [← mul_pow]; simp
    linear_combination -(H (j+1) x * (Angular.unitCoord z)^(j+1) *
      bessel (j+1) (k*‖z‖)) * he

theorem mirror_scalar (H : Profile) (x k t : ℝ) (z : Plane) (i : ℤ) :
    conj (character (-(-i)) t *
      (Complex.I/4 * signedFactor H x (-i) * cylindrical k (-i) z)) =
    character (-i) t * (Complex.I/4 * mirror (signedFactor H x) i * cylindrical k i z) := by
  rw [neg_neg,mul_assoc (Complex.I/4) _ _,reverse_column,map_mul,← same_character i,
    opposite_character]
  simp [mirror, map_ofNat]
  <;> ring

theorem mirror_series {H : Profile} {k R : ℝ} (hg : InteriorGraf H k R)
    (t : ℝ) (z : Plane) (hz : ‖z‖ < R) :
    HasSum (fun i : ℤ => character (-i) t *
      (Complex.I/4 * mirror (signedFactor H (k*R)) i * cylindrical k i z))
      (conj (pointKernel H k R t z)) := by
  have hi : HasSum (fun i : ℤ => character (-(-i)) t *
      (Complex.I/4 * signedFactor H (k*R) (-i) * cylindrical k (-i) z))
      (pointKernel H k R t z) := (Equiv.neg ℤ).hasSum_iff.mpr (hg t z hz)
  have hc : Continuous (fun w : ℂ => conj w) := by fun_prop
  have ht : Tendsto (fun I : Finset ℤ => conj (∑ i ∈ I, character (-(-i)) t *
      (Complex.I/4 * signedFactor H (k*R) (-i) * cylindrical k (-i) z)))
      atTop (𝓝 (conj (pointKernel H k R t z))) := hc.continuousAt.tendsto.comp hi
  simp_rw [map_sum,mirror_scalar] at ht
  exact ht

variable {ν : Measure Plane} [IsFiniteMeasure ν]

theorem mirror_expansion {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (hg : InteriorGraf H k R) :
    Expansion (barField ∘ source d h h₁ hk hR hz)
      (pointMode (mirror (signedFactor H (k*R))) (columns ν hk.le)) := by
  refine graf_expansion (source_summable hq h₁ (k*R)).1 (source_nonneg q (k*R)) ?_ ?_
  · intro i
    rw [mirror_norm]
    exact source_ae ν h hq h₁ hk hR hz i
  · intro t
    have hc : ∀ᵐ z ∂ν, ∀ i : ℤ, columns ν hk.le i z = cylindrical k i z :=
      ae_all_iff.mpr (columns_value ν hk.le)
    filter_upwards [hz,hc,source_value d h h₁ hk hR hz t,
      bar_point (source d h h₁ hk hR hz t)] with z hs he hv hb
    simp_rw [Function.comp_apply,hb,he,hv]
    exact mirror_series hg t z (hs.trans_lt (by nlinarith))

theorem mirror_energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (B : Response E) {H : ℤ → ℂ} {p w : ℝ → E} {V : ℤ → E}
    (hp : Expansion p (pointMode H V)) (hw : Expansion w (pointMode (mirror H) V)) :
    areaEnergy (measurement B w p 1) = areaEnergy (measurement B p p 1) := by
  have he (i j : ℤ) : entrySq (measurement B w p 1) i j =
      entrySq (measurement B p p 1) i j := by
    rw [entrySq,entrySq,entry_modes B hw hp,entry_modes B hp hp]
    simp only [pointMode,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
      norm_mul,mirror_norm]
  have hh : (fun I : Finset ℤ => block I (measurement B w p 1)) =
      fun I : Finset ℤ => block I (measurement B p p 1) := by
    funext I
    unfold block
    simp_rw [he]
  have ht := parseval B hw hp 1
  rw [hh] at ht
  exact tendsto_nhds_unique ht (parseval B hp hp 1)

theorem first_source_invariant {H : Profile} (d : Relations H) (h : Nicholson H)
    {q k R : ℝ} (hq : 0 ≤ q) (h₁ : q < 1) (hk : 0 < k) (hR : 0 < R)
    (hz : ∀ᵐ z ∂ν, ‖z‖ ≤ q*R) (hg : InteriorGraf H k R)
    (v : Field ν) (M : EndField ν) (B : Response (Pair ν)) :
    let p := source d h h₁ hk hR hz
    let L := lift v M
    areaEnergy (measurement B (L ∘ (barField ∘ p)) (L ∘ p) 1) =
      areaEnergy (measurement B (L ∘ p) (L ∘ p) 1) := by
  have hp := map_expansion (lift v M) (expanded_source d h hq h₁ hk hR hz hg)
  have hw := map_expansion (lift v M) (mirror_expansion d h hq h₁ hk hR hz hg)
  rw [map_point] at hp hw
  exact mirror_energy B hp hw

#print axioms mirror_norm
#print axioms reverse_column
#print axioms mirror_scalar
#print axioms mirror_series
#print axioms mirror_expansion
#print axioms mirror_energy
#print axioms first_source_invariant

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
