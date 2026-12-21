import DiskBoundary
import NicholsonLower

/-!
# Reverse point-source comparison without a frequency cutoff

Class C, Lemma 5.1. A positive lower bound for x |H_j(x)|² at
x = kR gives the reverse comparison for all Fourier entries at once.
The general comparison allows every R>0 and every common response.
The specialized disk example is restricted separately to R≥1.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Radial Helmholtz.Simple.CircularData

def reverseCost (c : ℝ) := 32 / (π * c^2)

theorem reverse_positive {c : ℝ} (hc : 0 < c) : 0 < reverseCost c := by
  unfold reverseCost
  positivity

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : ℤ → E} {H : ℤ → ℂ} {p g f : ℝ → E} {k R c : ℝ}

theorem reverse_entry (B : Response E)
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    (hk : 0 < k) (hc : 0 < c) (hl : ∀ i, c ≤ k*R * ‖H i‖^2)
    (i j : ℤ) :
    entrySq (measurement B g f (farPrefactor k)) i j ≤
      reverseCost c * k * R^2 * entrySq (measurement B p p 1) i j := by
  have hm : c^2 ≤ (k*R*‖H i‖^2) * (k*R*‖H j‖^2) := by
    rw [pow_two]
    exact mul_le_mul (hl i) (hl j) hc.le (hc.le.trans (hl i))
  have hu : 1 ≤ reverseCost c * k * R^2 * (π*k/32 * ‖H i‖^2 * ‖H j‖^2) := by
    calc
      _ = reverseCost c * (π/32) * c^2 := by
        have hπ := Real.pi_pos
        unfold reverseCost
        field_simp <;> ring
      _ ≤ reverseCost c * (π/32) * ((k*R*‖H i‖^2) * (k*R*‖H j‖^2)) :=
        mul_le_mul_of_nonneg_left hm (mul_nonneg (reverse_positive hc).le (by positivity))
      _ = _ := by ring
  unfold entrySq
  rw [point_far_identity B hp hg hf hk (-i) j,neg_neg,
    ← mul_assoc (reverseCost c * k * R^2)]
  exact le_mul_of_one_le_left (sq_nonneg _) hu

theorem reverse_block (B : Response E)
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    (hk : 0 < k) (hc : 0 < c) (hl : ∀ i, c ≤ k*R * ‖H i‖^2)
    (J : Finset ℤ) :
    block J (measurement B g f (farPrefactor k)) ≤
      reverseCost c * k * R^2 * block J (measurement B p p 1) := by
  simp only [block,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun j _ => reverse_entry B hp hg hf hk hc hl i j))

theorem reverse_energy (B : Response E)
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    (hk : 0 < k) (hc : 0 < c) (hl : ∀ i, c ≤ k*R * ‖H i‖^2) :
    areaEnergy (measurement B g f (farPrefactor k)) ≤
      reverseCost c * k * R^2 * areaEnergy (measurement B p p 1) := by
  have h₁ := parseval B hg hf (farPrefactor k)
  have h₂ := parseval B hp hp 1
  have ht : Tendsto (fun J : Finset ℤ =>
      reverseCost c * k * R^2 * block J (measurement B p p 1))
      atTop (𝓝 (reverseCost c * k * R^2 * areaEnergy (measurement B p p 1))) :=
    tendsto_const_nhds.mul h₂
  exact le_of_tendsto_of_tendsto h₁ ht
    (Eventually.of_forall (reverse_block B hp hg hf hk hc hl))

/-- The data use two operators, one for each medium. Within a fixed
medium both sets of incidences must use the very same bilinear map. -/
theorem reverse_pair (Q : Bool → Response E)
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    (hk : 0 < k) (hR : 0 < R) (hc : 0 < c) (hl : ∀ i, c ≤ k*R * ‖H i‖^2)
    {P F : Bool → ℝ → ℝ → ℂ}
    (hP : ∀ s, P s = measurement (Q s) p p 1)
    (hF : ∀ s, F s = measurement (Q s) g f (farPrefactor k)) :
    arcError F^2 ≤ reverseCost c * (k * boundaryErrorSq R P) := by
  have he := reverse_energy (Q false - Q true) hp hg hf hk hc hl
  have hsub (u v : ℝ → E) (z : ℂ) (A : Bool → ℝ → ℝ → ℂ)
      (ha : ∀ s, A s = measurement (Q s) u v z) :
      areaEnergy (measurement (Q false-Q true) u v z) = arcError A^2 := by
    rw [arc_sq]
    have hab : measurement (Q false-Q true) u v z =
        fun β α => A false β α - A true β α := by
      funext β α
      rw [ha false,ha true]
      simp only [measurement,ContinuousLinearMap.sub_apply,mul_sub]
    rw [hab]
  rw [hsub g f _ F hF,hsub p p _ P hP] at he
  rw [boundary_scale hR.le]
  exact he.trans_eq (by ring)

theorem reverse_rate (Q : Bool → Response E)
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    (hk : 0 < k) (hR : 0 < R) (hc : 0 < c) (hl : ∀ i, c ≤ k*R * ‖H i‖^2)
    {P F : Bool → ℝ → ℝ → ℂ}
    (hP : ∀ s, P s = measurement (Q s) p p 1)
    (hF : ∀ s, F s = measurement (Q s) g f (farPrefactor k))
    {N D : ℝ} (hN : 0 < N) (hD : 0 ≤ D) (he : k * boundaryErrorSq R P ≤ D^2/N^2) :
    arcError F ≤ Real.sqrt (reverseCost c) * D / N := by
  have hu := reverse_pair Q hp hg hf hk hR hc hl hP hF
  have hv := Real.sqrt_le_sqrt (hu.trans (mul_le_mul_of_nonneg_left he (reverse_positive hc).le))
  rw [Real.sqrt_sq (show 0 ≤ arcError F from Real.sqrt_nonneg _),
    Real.sqrt_mul (reverse_positive hc).le,Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq hD,Real.sqrt_sq hN.le,← mul_div_assoc] at hv
  exact hv

end

/-- Choose the constant before k, both responses and every angular
column. No uniform lower bound down to k=0 is asserted. -/
theorem reverse_uniform {H : Profile} (h : Nicholson H) {k₀ R : ℝ}
    (hk₀ : 0 < k₀) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, k₀ ≤ k →
      ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        (Q : Bool → Response E) (V : ℤ → E) (p g f : ℝ → E),
        Expansion p (pointMode (signedFactor H (k*R)) V) →
        Expansion g (planeMode (-Complex.I) V) →
        Expansion f (planeMode Complex.I V) →
        ∀ F P : Bool → ℝ → ℝ → ℂ,
        (∀ s, P s = measurement (Q s) p p 1) →
        (∀ s, F s = measurement (Q s) g f (farPrefactor k)) →
        arcError F^2 ≤ C * (k * boundaryErrorSq R P) := by
  obtain ⟨c,hc,hl⟩ := lower_all h (mul_pos hk₀ hR)
  refine ⟨reverseCost c,reverse_positive hc,?_⟩
  intro k hk E _ _ _ Q V p g f hp hg hf F P hP hF
  refine reverse_pair Q hp hg hf (hk₀.trans_le hk) hR hc ?_ hP hF
  intro i
  rw [signed_norm]
  exact hl i.natAbs _ (mul_le_mul_of_nonneg_right hk hR.le)

theorem disk_point_expansion {H : Profile} (d : Relations H) (h : Nicholson H)
    {k R : ℝ} (hk : 0 < k) (hR : 1 ≤ R) (hg : ScalarGraf H k R) :
    Expansion (pointState d h hk hR)
      (pointMode (signedFactor H (k*R)) (radialColumns hk.le)) :=
  graf_expansion (shell_summable (k*R)).1 (shell_nonneg _)
    (shell_estimate h hk (le_mul_of_one_le_right hk.le hR)) (point_series d h hk hR hg)

/-- Instantiation on the disk pair from Lemma 5.8. The proof selects
the comparison constant before the amplitude, the angular index and
the frequency, then reconstructs the common operators for both data. -/
theorem disk_reverse {H : Profile} (d : Relations H) (h : Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {k₀ R : ℝ} (hk₀ : 0 < k₀) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ N : ℕ, 1 ≤ N → (2*freeC*B)^2 ≤ N →
      ∀ m : ℝ, 2 ≤ m → ∀ b : ℝ, |b| ≤ B →
      ∀ k : ℝ, k₀ ≤ k → k ≤ 2*N/Real.exp 1 → ScalarGraf H k R →
      ∀ F P : Bool → ℝ → ℝ → ℂ,
        measured H k N (b/(N:ℝ)^m) F → pointMeasured H k R N (b/(N:ℝ)^m) P →
        arcError F^2 ≤ C * (k * boundaryErrorSq R P) := by
  obtain ⟨C,hC,hu⟩ := reverse_uniform h hk₀ (zero_lt_one.trans_le hR)
  refine ⟨C,hC,?_⟩
  intro B hB N hN hlarge m hm b hb k hk' hK hg F P hF hP
  have hk := hk₀.trans_le hk'
  obtain ⟨G,M,D,hG,hM,hD,huniq,hQ⟩ := shared_operators d h hLimit hB hN hlarge hm hb hk hK hF
  let Q := fun s => diskResponse k ((M s).comp (D s))
  exact hu k hk' State Q (radialColumns hk.le) (pointState d h hk hR) (negativeWave k)
    (positiveWave k) (disk_point_expansion d h hk hR hg)
    (expansion_negative hk.le) (expansion_positive hk.le) F P
    (point_representation d h hk hR hG hM hD huniq hP) (fun s => (hQ s).2)

#print axioms reverse_positive
#print axioms reverse_entry
#print axioms reverse_block
#print axioms reverse_energy
#print axioms reverse_pair
#print axioms reverse_rate
#print axioms reverse_uniform
#print axioms disk_point_expansion
#print axioms disk_reverse

end Helmholtz.Optimality.AngularParity.Disk
end
