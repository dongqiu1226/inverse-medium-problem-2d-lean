import TimeRepresentative
import Helmholtz.Continuation

/-!
Lemma 3.1, lines 573–613. The two weak tests use *all* pairs of
continuous functionals agreeing on the same space of spatial tests.
The resolvent bound is needed only on that test space and only above a
positive threshold. No closed range, inverse at k=0, or time observation
bound is assumed.
-/
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Helmholtz.WaveWindow.FirstWave.SpatialGraph

variable {D X G : Type*} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

abbrev Tests (U : D →ₗ[ℂ] X) (V : D →ₗ[ℂ] G) :=
  {q : (X →L[ℂ] ℂ) × (G →L[ℂ] ℂ) // ∀ φ, q.1 (U φ) = q.2 (V φ)}

def left (U : D →ₗ[ℂ] X) (V : D →ₗ[ℂ] G) (q : Tests U V) := q.val.1
def right (U : D →ₗ[ℂ] X) (V : D →ₗ[ℂ] G) (q : Tests U V) := q.val.2

def Matches (U : D →ₗ[ℂ] X) (V : D →ₗ[ℂ] G) (x : X) (y : G) : Prop :=
  ∀ q : Tests U V, left U V q x = right U V q y

theorem sample (U : D →ₗ[ℂ] X) (V : D →ₗ[ℂ] G) (φ : D) :
    Matches U V (U φ) (V φ) := fun q => q.property φ

theorem test_eq {U : D →ₗ[ℂ] X} {V : D →ₗ[ℂ] G} {x : X} {y : G}
    (h : Matches U V x y) (a : X →L[ℂ] ℂ) (b : G →L[ℂ] ℂ)
    (he : ∀ φ, a (U φ) = b (V φ)) : a x = b y :=
  h ⟨(a,b), he⟩

theorem inner_test {U : D →ₗ[ℂ] X} {V : D →ₗ[ℂ] G} {x : X} {y : G}
    (h : Matches U V x y) (a : X) (b : G)
    (he : ∀ φ, inner ℂ a (U φ) = inner ℂ b (V φ)) :
    inner ℂ a x = inner ℂ b y :=
  test_eq h (innerSL ℂ a) (innerSL ℂ b) he

/-- C. Transfer the bound on a shifted spatial operator to every weak
pair. The dual functional depends on the candidate x, so the test family
must be fixed before quantifying x and must contain every such pair. -/
theorem transfer [CompleteSpace G]
    {U : D →ₗ[ℂ] X} {V : D →ₗ[ℂ] G} {x : X} {y : G}
    (h : Matches U V x y) (S : X →L[ℂ] X) (A : X →L[ℂ] G)
    {K : ℝ} (hK : 0 ≤ K)
    (bound : ∀ φ, ‖S (U φ)‖ ≤ K * ‖V φ - A (U φ)‖) :
    ‖S x‖ ≤ K * ‖y - A x‖ := by
  let W := V - A.toLinearMap.comp U
  let a := (innerSL ℂ (S x)).comp S
  let l := a.toLinearMap.comp U
  have hd (φ : D) : ‖l φ‖ ≤ (‖S x‖ * K) * ‖W φ‖ := by
    change ‖inner ℂ (S x) (S (U φ))‖ ≤ (‖S x‖ * K) * ‖V φ - A (U φ)‖
    rw [mul_assoc]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (bound φ) (norm_nonneg _))
  obtain ⟨p, hp, he⟩ := Helmholtz.Continuation.represent_on_range W l
    (mul_nonneg (norm_nonneg _) hK) hd
  let b := innerSL ℂ p
  have hg : ∀ φ, (a + b.comp A) (U φ) = b (V φ) := by
    intro φ
    have hφ : inner ℂ p (V φ - A (U φ)) = a (U φ) := he φ
    change a (U φ) + inner ℂ p (A (U φ)) = inner ℂ p (V φ)
    rw [← hφ, inner_sub_right, sub_add_cancel]
  have hs : inner ℂ (S x) (S x) = inner ℂ p (y - A x) := by
    rw [inner_sub_right]
    exact eq_sub_iff_add_eq.mpr (test_eq h (a + b.comp A) b hg)
  have hn : ‖S x‖^2 ≤ (‖S x‖ * K) * ‖y - A x‖ := by
    have hu := (norm_inner_le_norm (𝕜 := ℂ) p (y - A x)).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    rw [← hs] at hu
    simpa [inner_self_eq_norm_sq_to_K, norm_pow] using hu
  rcases (norm_nonneg (S x)).eq_or_lt with heq | hpos
  · rw [← heq]
    exact mul_nonneg hK (norm_nonneg _)
  · rw [sq, mul_assoc] at hn
    exact le_of_mul_le_mul_left hn hpos

theorem transfer_poincare [CompleteSpace G]
    {U : D →ₗ[ℂ] X} {V : D →ₗ[ℂ] G} {x : X} {d : G}
    (h : Matches U V x d) {L : ℝ} (hL : 0 ≤ L)
    (bound : ∀ φ, ‖U φ‖ ≤ L * ‖V φ‖) :
    ‖x‖ ≤ L * ‖d‖ := by
  simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply, sub_zero]
    using transfer h (ContinuousLinearMap.id ℂ X) (0 : X →L[ℂ] G) hL
      (fun φ => by simpa using bound φ)

/-- C. Extend Green's identity from spatial test pairs to an operator
graph pair and two independent first-order graph pairs. -/
theorem weak_green {U P : D →ₗ[ℂ] X} {V : D →ₗ[ℂ] G}
    (green : ∀ φ ψ, inner ℂ (P φ) (U ψ) = inner ℂ (V φ) (V ψ))
    {x y b : X} {d e : G}
    (hop : Matches U P x y) (hg : Matches U V x d) (hb : Matches U V b e) :
    inner ℂ y b = inner ℂ d e := by
  have hsym (φ ψ : D) : inner ℂ (P φ) (U ψ) = inner ℂ (U φ) (P ψ) := by
    rw [green φ ψ]
    simpa only [inner_conj_symm] using
      congrArg (fun z : ℂ => conj z) (green ψ φ).symm
  apply inner_test hb y d
  intro φ
  have h₁ := inner_test hop (P φ) (U φ) (hsym φ)
  have h₂ := inner_test hg (P φ) (V φ) (green φ)
  simpa only [inner_conj_symm] using
    congrArg (fun z : ℂ => conj z) (h₁.symm.trans h₂)

def cutoff (L : ℝ) := 1 / (2 * (L+1))
def graphCost (L R : ℝ) := 3 * (L^2 + R^2)

theorem cutoff_pos {L : ℝ} (hL : 0 ≤ L) : 0 < cutoff L := by
  unfold cutoff
  positivity

theorem graphCost_nonneg (L R : ℝ) : 0 ≤ graphCost L R := by
  unfold graphCost
  positivity

theorem ik_norm (k : ℝ) (x : X) :
    ‖(Complex.I * (k : ℂ)) • x‖ = |k| * ‖x‖ := by
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- C. Positive frequencies on the test class suffice for the entire
exterior band, with the same constant for negative k. -/
theorem high [CompleteSpace X] {U P : D →ₗ[ℂ] X}
    {L R : ℝ} (hR : 0 ≤ R)
    (res : ∀ k : ℝ, cutoff L ≤ k → ∀ φ,
      k * ‖U φ‖ ≤ R * ‖P φ - ((k : ℂ)^2) • U φ‖)
    {x y : X} (h : Matches U P x y) {k : ℝ} (hk : cutoff L ≤ |k|) :
    |k| * ‖x‖ ≤ R * ‖y - ((k : ℂ)^2) • x‖ := by
  let S := (Complex.I * (k : ℂ)) • ContinuousLinearMap.id ℂ X
  let A := ((k : ℂ)^2) • ContinuousLinearMap.id ℂ X
  have he : ((|k| : ℝ) : ℂ)^2 = (k : ℂ)^2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  have ht (φ : D) : ‖S (U φ)‖ ≤ R * ‖P φ - A (U φ)‖ := by
    change ‖(Complex.I * (k : ℂ)) • U φ‖ ≤ R * ‖P φ - ((k : ℂ)^2) • U φ‖
    rw [ik_norm]
    simpa only [he] using res |k| hk φ
  rw [← ik_norm]
  exact transfer h S A hR ht

/-- C. The only use of the cutoff value is in this strict low-frequency
case. Equality belongs to the positive resolvent band. -/
theorem scalar_bound {k u e f L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hu : 0 ≤ u) (he : 0 ≤ e) (hf : 0 ≤ f) (hp : u ≤ L * e)
    (hg : e^2 ≤ f*u + (|k| * u)^2)
    (hh : cutoff L ≤ |k| → |k| * u ≤ R*f) :
    (|k| * u)^2 + e^2 ≤ graphCost L R * f^2 := by
  have h₀ : e^2 ≤ L^2 * f^2 + 2*(|k| * u)^2 := by
    nlinarith only [hg, mul_le_mul_of_nonneg_left hp hf, sq_nonneg (e-L*f)]
  unfold graphCost
  rcases le_or_gt (cutoff L) |k| with hb | hb
  · have h₁ := pow_le_pow_left₀ (mul_nonneg (abs_nonneg k) hu) (hh hb) 2
    nlinarith only [h₀, h₁, sq_nonneg (L*f)]
  · have h₂ : |k| * L ≤ 1/2 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 2*(L+1))).mp hb
      linarith [abs_nonneg k]
    have h₃ : |k| * u ≤ e/2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hp (abs_nonneg k),
        mul_le_mul_of_nonneg_right h₂ he]
    have h₄ := pow_le_pow_left₀ (mul_nonneg (abs_nonneg k) hu) h₃ 2
    nlinarith only [h₀, h₄, sq_nonneg (L*f), sq_nonneg (R*f)]

section Real
variable [InnerProductSpace ℝ X] [InnerProductSpace ℝ G]

/-- Avoid requiring definitional equality of the two inner-product
structures. The real part follows from the common norm. -/
theorem real_part (x y : X) : inner ℝ x y = (inner ℂ x y).re := by
  have hc : ‖x+y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (inner ℂ x y).re + ‖y‖ ^ 2 :=
    norm_add_sq (𝕜 := ℂ) x y
  have hr : ‖x+y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 :=
    norm_add_sq (𝕜 := ℝ) x y
  linarith

theorem residual_energy {x y : X} {d : G} (k : ℝ)
    (hg : inner ℂ y x = inner ℂ d d) :
    ‖d‖^2 ≤ ‖y - ((k : ℂ)^2) • x‖ * ‖x‖ + (|k| * ‖x‖)^2 := by
  have h₁ : (inner ℂ x y).re = ‖d‖^2 := by
    rw [← real_part, real_inner_comm, real_part, hg, ← real_part, real_inner_self_eq_norm_sq]
  have h₂ : (inner ℂ x (((k : ℂ)^2) • x)).re = (|k| * ‖x‖)^2 := by
    have hself : inner ℂ x x = ((‖x‖^2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [inner_smul_right, hself, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_pow, sq_abs]
  have h := real_inner_le_norm x (y - ((k : ℂ)^2) • x)
  rw [real_part, inner_sub_right, Complex.sub_re, h₁, h₂] at h
  linarith only [h]

/-- C. The uniform estimate required by FirstWave.single_frequency,
including zero frequency and the whole negative half axis. -/
theorem spatial [CompleteSpace X] [CompleteSpace G]
    {U P : D →ₗ[ℂ] X} {V : D →ₗ[ℂ] G} {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (poincare : ∀ φ, ‖U φ‖ ≤ L * ‖V φ‖)
    (green : ∀ φ ψ, inner ℂ (P φ) (U ψ) = inner ℂ (V φ) (V ψ))
    (res : ∀ k : ℝ, cutoff L ≤ k → ∀ φ,
      k * ‖U φ‖ ≤ R * ‖P φ - ((k : ℂ)^2) • U φ‖)
    (k : ℝ) (x y : X) (d : G) (hop : Matches U P x y) (hg : Matches U V x d) :
    ‖(Complex.I * (k : ℂ)) • x‖^2 + ‖d‖^2 ≤
      graphCost L R * ‖y - ((k : ℂ)^2) • x‖^2 := by
  rw [ik_norm]
  exact scalar_bound hL hR (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (transfer_poincare hg hL poincare)
    (residual_energy k (weak_green green hop hg hg)) (high hR res hop)

variable [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ G]

/-- C. Differentiate after weak testing. Neither the test space D nor
the unbounded operator acting on it needs a time derivative. -/
theorem derivative_matches {U : D →ₗ[ℂ] X} {V : D →ₗ[ℂ] G}
    {u : ℝ → X} {p : ℝ → G} {v : X} {d : G} {t : ℝ}
    (h : ∀ s, Matches U V (u s) (p s))
    (hu : HasDerivAt u v t) (hp : HasDerivAt p d t) : Matches U V v d := by
  intro i
  have heq : (fun s => left U V i (u s)) = (fun s => right U V i (p s)) :=
    funext fun s => h s i
  have hl : HasDerivAt (fun s => left U V i (u s)) (left U V i v) t :=
    ((left U V i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hr : HasDerivAt (fun s => right U V i (p s)) (right U V i d) t :=
    ((right U V i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hp
  rw [heq] at hl
  exact hl.unique hr

theorem kinetic_green {U P : D →ₗ[ℂ] X} {V : D →ₗ[ℂ] G}
    (green : ∀ φ ψ, inner ℂ (P φ) (U ψ) = inner ℂ (V φ) (V ψ))
    (φ : ℝ → D) {v : X} {d : G} {t : ℝ}
    (hu : HasDerivAt (fun s => U (φ s)) v t)
    (hp : HasDerivAt (fun s => V (φ s)) d t) :
    inner ℝ (V (φ t)) d = inner ℝ v (P (φ t)) := by
  have hm : Matches U V v d :=
    derivative_matches (fun s => sample U V (φ s)) hu hp
  have hw := weak_green green (sample U P (φ t)) (sample U V (φ t)) hm
  calc
    _ = (inner ℂ (V (φ t)) d).re := real_part _ _
    _ = (inner ℂ (P (φ t)) v).re := congrArg Complex.re hw.symm
    _ = inner ℝ (P (φ t)) v := (real_part _ _).symm
    _ = _ := real_inner_comm _ _

/-- C. Lines 594–606. The curve ranges over the original spatial
test space. The full spatial bound, the gradient of the time derivative,
and both time Fourier representatives are now conclusions of prior steps. -/
theorem terminal [CompleteSpace X] [CompleteSpace G]
    {U P : D →ₗ[ℂ] X} {V : D →ₗ[ℂ] G} {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (poincare : ∀ φ, ‖U φ‖ ≤ L * ‖V φ‖)
    (green : ∀ φ ψ, inner ℂ (P φ) (U ψ) = inner ℂ (V φ) (V ψ))
    (res : ∀ k : ℝ, cutoff L ≤ k → ∀ φ,
      k * ‖U φ‖ ≤ R * ‖P φ - ((k : ℂ)^2) • U φ‖)
    {T Y : ℝ} (hT : duration L (graphCost L R) ≤ T) (hY : 0 ≤ Y)
    (φ : ℝ → D) (v z : ℝ → X) (p' : ℝ → G)
    (hu : ContinuousOn (fun t => U (φ t)) (Icc (-T) 0))
    (hv : ContinuousOn v (Icc (-T) 0)) (hz : ContinuousOn z (Icc (-T) 0))
    (hP : ContinuousOn (fun t => P (φ t)) (Icc (-T) 0))
    (hp : ContinuousOn (fun t => V (φ t)) (Icc (-T) 0))
    (du : ∀ t ∈ Ioo (-T) 0, HasDerivAt (fun s => U (φ s)) (v t) t)
    (dv : ∀ t ∈ Ioo (-T) 0, HasDerivAt v (z t) t)
    (dp : ∀ t ∈ Ioo (-T) 0, HasDerivAt (fun s => V (φ s)) (p' t) t)
    (mass : (∫ t in (-T)..0, ‖z t + P (φ t)‖^2) ≤ Y^2) :
    ‖v 0‖ ≤ Real.sqrt (6*T) * Y ∧
    ‖V (φ 0)‖ ≤ Real.sqrt (6*T) * Y ∧
    ‖U (φ 0)‖ ≤ L * (Real.sqrt (6*T) * Y) := by
  refine TimeRepresentative.terminal_components (left U P) (right U P)
    (left U V) (right U V) (graphCost_nonneg L R) hL
    (spatial hL hR poincare green res) hT hY
    (fun t => U (φ t)) v z (fun t => P (φ t)) (fun t => V (φ t)) p'
    hu hv hz hP hp du dv dp ?_ ?_ ?_ ?_ mass
  · exact fun i t _ => sample U P (φ t) i
  · exact fun i t _ => sample U V (φ t) i
  · intro t _
    have he : ‖V (φ t)‖ ≤ energy v (fun s => V (φ s)) t :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    exact (poincare (φ t)).trans (mul_le_mul_of_nonneg_left he hL)
  · exact fun t ht => kinetic_green green φ (du t ht) (dp t ht)

end Real

#print axioms sample
#print axioms test_eq
#print axioms inner_test
#print axioms transfer
#print axioms transfer_poincare
#print axioms weak_green
#print axioms cutoff_pos
#print axioms graphCost_nonneg
#print axioms ik_norm
#print axioms high
#print axioms scalar_bound
#print axioms real_part
#print axioms residual_energy
#print axioms spatial
#print axioms derivative_matches
#print axioms kinetic_green
#print axioms terminal

end Helmholtz.WaveWindow.FirstWave.SpatialGraph
end
