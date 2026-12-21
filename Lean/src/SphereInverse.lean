import ChartTransfer

/-! Recover the actual graph identity from diagonal harmonic multipliers
and the off-diagonal estimate with one derivative on the right.
The operator class is fixed throughout and no graph parametrix is assumed. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : SphereChart E} {k : ℕ → ℝ} {M : Model ℂ} {a : ℝ}
    {D : Set ℂ} {Ψ : MicrolocalClass E}
set_option maxHeartbeats 1800000

/-- The restriction to a compact annulus of a negative-order multiplier
does not enlarge microsupport. Shifts can vary arbitrarily in [0,∞). -/
def ResolventProduct (S : SphereChart E) (Ψ : MicrolocalClass E) :=
  ∀ b : ℕ → ℝ, (∀ n, 0 ≤ b n) → ∀ L : Family E,
    (∀ n j, ∀ v ∈ S.D j, L n v = (eigen j + (b n : ℂ))⁻¹ • v) →
    ∀ Q, Ψ.admissible Q →
      Ψ.admissible (fun n => (Q n).comp (L n)) ∧
      Ψ.support (fun n => (Q n).comp (L n)) ⊆ Ψ.support Q

/-- One right derivative of a disjoint product is smoothing to all
orders. Only the values on individual harmonics are prescribed. -/
def SeparatedDerivative (S : SphereChart E) (k : ℕ → ℝ) (Ψ : MicrolocalClass E) :=
  ∀ Q B, Ψ.admissible Q → Ψ.admissible B → Ψ.support Q ⊆ Ψ.core B →
    ∃ Z : Family E, Negligible (scale k) Z ∧
      ∀ n j, ∀ v ∈ S.D j, Z n v = eigen j • restricted Q B n v

theorem shifted_bound {b : ℝ} (hb : 0 ≤ b) (j : ℕ) :
    1/2 ≤ ‖eigen j + (b:ℂ)‖ := by
  rw [eigen,← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem shifted_inverse (d : Resolution S) {b : ℝ} (hb : 0 ≤ b) :
    ∃ L : E →L[ℂ] E, ‖L‖ ≤ 2 ∧
      (∀ j, ∀ v ∈ S.D j, L v = (eigen j + (b:ℂ))⁻¹ • v) ∧
      ∀ x y, Graph S.D x y → L (y + (b:ℂ) • x) = x := by
  have hpos (j : ℕ) : 0 < ‖eigen j + (b:ℂ)‖ := by linarith [shifted_bound hb j]
  have h (j : ℕ) : ‖(eigen j + (b:ℂ))⁻¹‖ ≤ 2 := by
    rw [norm_inv,← one_div,div_le_iff₀ (hpos j)]
    linarith [shifted_bound hb j]
  obtain ⟨L,hL,he,_⟩ := d.diagonal _ 2 (by norm_num) h
  refine ⟨L,hL,he,?_⟩
  rintro x y ⟨u,hu,hx,hy⟩
  have hs := L.hasSum (hy.add (hx.const_smul (b:ℂ)))
  have eq (j : ℕ) : L (eigen j • u j + (b:ℂ) • u j) = u j := by
    rw [← add_smul,map_smul,he j _ (hu j),smul_smul,
      mul_inv_cancel₀ (norm_pos_iff.mp (hpos j)),one_smul]
  simp only [eq] at hs
  exact hs.unique hx

theorem derivative_on_graph {A Z : E →L[ℂ] E}
    (hz : ∀ j, ∀ v ∈ S.D j, Z v = eigen j • A v)
    {x y : E} (h : Graph S.D x y) : Z x = A y := by
  obtain ⟨u,hu,hx,hy⟩ := h
  have hs := Z.hasSum hx
  have ht := A.hasSum hy
  simp only [fun j => hz j _ (hu j)] at hs
  simp only [map_smul] at ht
  exact hs.unique ht

theorem parameter_linear (a : ℝ) {v : ℝ} (hv : 1 ≤ v) :
    parameter a v ≤ (|a⁻¹|+1)*v := by
  have h : 0 ≤ v := by linarith
  unfold Helmholtz.Instability.Sphere.parameter
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_eq_mul_inv,mul_pow,mul_pow,add_sq,sq_abs]
  nlinarith [show 0 ≤ |a⁻¹| * v^2 by positivity,show 1 ≤ v^2 by nlinarith]

theorem shifted_negligible (hk : ∀ n, 1 ≤ k n) {A : Family E}
    (h : Negligible (scale k) A) (a : ℝ) :
    Negligible (scale k) (fun n => (parameter a (k n):ℂ) • A n) := by
  intro r
  obtain ⟨C,hC⟩ := h (r+1)
  refine ⟨(|a⁻¹|+1)*C,?_⟩
  filter_upwards [hC] with n hn
  have hp := zero_lt_one.trans_le (hk n)
  have hp' : 0 ≤ parameter a (k n) := Real.sqrt_nonneg _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hp']
  refine (mul_le_mul (parameter_linear a (hk n)) hn (norm_nonneg _) (by positivity)).trans_eq ?_
  change (|a⁻¹|+1)*k n * (C*((k n)⁻¹)^(r+1)) = _ * ((k n)⁻¹)^r
  rw [pow_succ]
  field_simp

theorem inverse_from_products (d : Resolution S) (hk : ∀ n, 1 ≤ k n)
    (sym : ChartSymbols M D k Ψ) (prod : SupportProducts S k Ψ)
    (res : ResolventProduct S Ψ) (der : SeparatedDerivative S k Ψ) :
    EllipticInverse S a k Ψ := by
  let b := fun n => parameter a (k n)
  have hb (n) : 0 ≤ b n := Real.sqrt_nonneg _
  choose L hnorm hL hinv using fun n => shifted_inverse d (hb n)
  intro Q B hQ hB hsub
  let P : Family E := fun n => (Q n).comp (L n)
  obtain ⟨hp,hs⟩ := res b hb L hL Q hQ
  have inside : Ψ.support P ⊆ Ψ.core B := hs.trans hsub
  obtain ⟨Z,hZ,hz⟩ := der P B hp hB inside
  have hR := shifted_negligible hk (prod.separated P B hp hB inside) a
  refine ⟨P,_,sym.bounded P hp,hZ.add hR,?_⟩
  intro n x y h
  have he : Z n x = restricted P B n y := derivative_on_graph (S:=S) (hz n) h
  have hi : P n (y + (b n : ℂ) • x) = Q n x := by
    change Q n (L n _) = _
    rw [hinv n x y h]
  change Q n x = P n (B n (y + (b n:ℂ) • x)) + (Z n x + (b n:ℂ) • restricted P B n x)
  rw [he,← map_smul,← map_add]
  let v := y + (b n:ℂ) • x
  change Q n x = P n (B n v) + P n (v - B n v)
  rw [map_sub]
  change Q n x = P n (B n v) + (P n (y + (b n:ℂ) • x) - P n (B n v))
  rw [hi]
  abel

#print axioms shifted_inverse
#print axioms inverse_from_products
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
