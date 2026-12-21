import HourFCutoffs

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Spectral graph constructed degree by degree. The only abstract
spectral input is orthogonal summation with bounded diagonal
multipliers for the harmonic decomposition. -/
open Helmholtz.Optimality.AngularParity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : SphereChart E}

structure Resolution (S : SphereChart E) where
  mode : ℕ → E →L[ℂ] E
  coeff : ℕ → ℕ → E →L[ℂ] ℂ
  separate : ∀ j v w, (∀ m, coeff j m v = coeff j m w) → mode j v = mode j w
  degree : ∀ j w, mode j w ∈ S.D j
  synthesis : ∀ w, HasSum (fun j => mode j w) w
  diagonal : ∀ (c : ℕ → ℂ) (C : ℝ), 0 ≤ C → (∀ j, ‖c j‖ ≤ C) →
    ∃ L : E →L[ℂ] E, ‖L‖ ≤ C ∧ (∀ j, ∀ v ∈ S.D j, L v = c j • v) ∧
      ∀ j w, mode j (L w) = c j • mode j w

theorem Resolution.multipliers (R : Resolution S) : MultiplierTheorem S := by
  intro k hk χ hs hc hχ
  choose C hC ha hdiag using fun n : ℕ =>
    R.diagonal (fun j => (χ (((j:ℝ)+1/2)/k n):ℂ)) 1 zero_le_one
      (fun j => by rw [Complex.norm_real,Real.norm_eq_abs];exact hχ _)
  exact ⟨C,ha,hC⟩

theorem Resolution.extend (R : Resolution S) {T L : E →L[ℂ] E}
    (he : ∀ j, ∀ v ∈ S.D j, T v = L v) : T = L := by
  apply ContinuousLinearMap.ext
  intro w
  have hh := T.hasSum (R.synthesis w)
  have hh' := L.hasSum (R.synthesis w)
  have hf (j : ℕ) := he j _ (R.degree j w)
  simp only [Function.comp_apply,hf] at hh
  exact hh.unique hh'

theorem Resolution.contraction (R : Resolution S) (s : ℝ) (w : E) : ‖S.U s w‖ ≤ ‖w‖ := by
  obtain ⟨T,hT,he,_⟩ := R.diagonal (fun j => turn (-(s*((j:ℝ)+1/2))))
    1 zero_le_one (fun _ => (turn_unit _).le)
  have ht : S.U s = T := R.extend (fun j v hv =>
    ((S.degrees.2 j _ hv).2 s).trans (he j v hv).symm)
  rw [ht]
  exact (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)

theorem Resolution.unitary (R : Resolution S) (s : ℝ) (w : E) : ‖S.U s w‖ = ‖w‖ := by
  have h : (S.U (-s)).comp (S.U s) = S.U 0 := by
    apply R.extend
    intro j v hv
    rw [comp_apply,(S.degrees.2 j v hv).2,map_smul,(S.degrees.2 j v hv).2,
      smul_smul,← turn_add,neg_mul,neg_neg,neg_add_cancel,turn_zero,one_smul,wave_init]
  have he : S.U (-s) (S.U s w) = w :=
    (congrArg (fun T : E →L[ℂ] E => T w) h).trans (wave_init S w)
  have hrev := R.contraction (-s) (S.U s w)
  rw [he] at hrev
  exact le_antisymm (R.contraction s w) hrev

theorem eigen_norm_lower (j : ℕ) : 1/2 ≤ ‖eigen j‖ := by
  rw [eigen,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem eigen_nonzero (j : ℕ) : eigen j ≠ 0 :=
  norm_pos_iff.mp (by linarith [eigen_norm_lower j])

theorem Resolution.graphs (R : Resolution S) {w e : E}
    (he : ∀ j, R.mode j e = (eigen j)^2 • R.mode j w) :
    ∃ d, Graph S.D w d ∧ Graph S.D d e ∧ ‖d‖ ≤ 2 * ‖e‖ := by
  have h₂ (j : ℕ) : ‖(eigen j)⁻¹‖ ≤ 2 := by
    rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (eigen_nonzero j))]
    linarith [eigen_norm_lower j]
  obtain ⟨Q,hQ,_,hm⟩ := R.diagonal (fun j => (eigen j)⁻¹) 2 (by norm_num) h₂
  have h₁ (j : ℕ) : R.mode j (Q e) = eigen j • R.mode j w := by
    rw [hm,he,smul_smul,pow_two,inv_mul_cancel_left₀ (eigen_nonzero j)]
  have h₃ (j : ℕ) : eigen j • R.mode j (Q e) = R.mode j e := by
    rw [h₁,smul_smul,he,pow_two]
  refine ⟨Q e,⟨fun j => R.mode j w,fun j => R.degree j _,R.synthesis w,?_⟩,
    ⟨fun j => R.mode j (Q e),fun j => R.degree j _,R.synthesis _,?_⟩,
    (Q.le_opNorm e).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))⟩
  · simpa only [h₁] using R.synthesis (Q e)
  simpa only [h₃] using R.synthesis e

def eigenLap («λ₀» : ℝ) (j : ℕ) : ℝ := «λ₀»^2 * j * ((j:ℝ)+1)

theorem Resolution.square (R : Resolution S) {w P : E} {«λ₀» : ℝ} («hλ» : 0 < «λ₀»)
    (he : ∀ j, R.mode j P = (eigenLap «λ₀» j:ℂ) • R.mode j w) :
    ∃ d e, Graph S.D w d ∧ Graph S.D d e ∧ SpectralSquare «λ₀» w e P ∧ ‖d‖ ≤ 2*‖e‖ := by
  let e := (((«λ₀»^2:ℝ)⁻¹:ℝ):ℂ) • P + (1/4:ℂ) • w
  have hh (j : ℕ) : R.mode j e = (eigen j)^2 • R.mode j w := by
    have hid : (((«λ₀»^2:ℝ)⁻¹:ℝ):ℂ)*(eigenLap «λ₀» j:ℂ) + (1/4:ℂ) = (eigen j)^2 := by
      rw [eigenLap,eigen]
      push_cast
      have hn : («λ₀»:ℂ) ≠ 0 := by exact_mod_cast «hλ».ne'
      field_simp
      <;> ring
    unfold e
    rw [map_add,map_smul,map_smul,he,smul_smul,← add_smul,hid]
  obtain ⟨d,hw,hd,hn⟩ := R.graphs hh
  exact ⟨d,e,hw,hd,rfl,hn⟩

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
