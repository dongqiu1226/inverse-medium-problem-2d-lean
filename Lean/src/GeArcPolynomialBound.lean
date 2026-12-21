import GeArcPolynomial

/-!
Lemma 5.6, lines 1803 and 1832. Classification C.
A uniform order-two absolute error for the compact polynomial.
C is a compact-cube bound from GeArcCube chosen before κ.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {b M C a u v κ : ℝ}

def polyCost (b M C : ℝ) := 2*M*cost b + (2+2*b)*C

theorem polyCost_nonneg (hb : 0 < b) (hm : 0 ≤ M) (hc : 0 ≤ C) :
    0 ≤ polyCost b M C := by
  have hd := cost_nonneg hb
  unfold polyCost
  positivity

theorem polynomial_ends (hb : 0 < b) (hc : JetBound b M C)
    (ha : InBox a u v M) (κ : ℝ) :
    ‖edge κ (-b) b (jet b a u v).r‖ ≤ 2*C ∧
    ‖osc κ (-b) b (jet b a u v).w‖ ≤ 2*b*C := by
  have hh : -b ≤ b := by linarith
  constructor
  · unfold edge
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul,norm_quad,one_mul,Complex.norm_real,Real.norm_eq_abs,two_mul]
    exact add_le_add (hc _ _ _ ha b ⟨hh,le_rfl⟩).2.2.2.1
      (hc _ _ _ ha (-b) ⟨le_rfl,hh⟩).2.2.2.1
  have hw : Continuous (jet b a u v).w := by unfold Sextic.w; fun_prop
  exact (arc_bound hh κ hw.continuousOn (fun x hx ↦
    (hc _ _ _ ha x hx).2.2.2.2)).trans_eq (by ring)

theorem norm_sides {x y z w : ℂ} :
    ‖x-y-z+w‖ ≤ ‖x‖+‖y‖+‖z‖+‖w‖ :=
  (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)

theorem polynomial_bound (hF : FresnelLimit) (hb : 0 < b) (hc : JetBound b M C)
    (ha : InBox a u v M) (hk : 1 ≤ |κ|) :
    |κ|^2 * ‖(cap hb a u v).wave κ - approximation κ a v‖ ≤ polyCost b M C := by
  let D := rate κ * (fresnel κ (-b) b - leading κ)
  obtain ⟨h₁,h₂⟩ := fresnel_error hF hb hk
  obtain ⟨h₃,h₄⟩ := polynomial_ends hb hc ha κ
  have h₅ : ‖(a:ℂ) * (rate κ * (D - 2 * rim κ b))‖ ≤ M*cost b := by
    rw [norm_mul,norm_mul,norm_rate,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ha.1 h₁ (by positivity) ((abs_nonneg _).trans ha.1)
  have h₆ : ‖(v/2:ℂ) * D‖ ≤ M*cost b := by
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      show ‖(2:ℂ)‖ = 2 by norm_num]
    exact mul_le_mul (by linarith [abs_nonneg v,ha.2.2]) h₂
      (norm_nonneg _) ((abs_nonneg _).trans ha.1)
  have he : ‖rate κ ^ 2‖ = |κ|^2 := by rw [norm_pow,norm_rate]
  rw [← he,← norm_mul,polynomial_error hb a u v (abs_pos.mp (zero_lt_one.trans_le hk))]
  exact norm_sides.trans
    ((add_le_add (add_le_add (add_le_add h₅ h₆) h₃) h₄).trans_eq
      (by unfold polyCost; ring))

#print axioms polyCost_nonneg
#print axioms polynomial_ends
#print axioms norm_sides
#print axioms polynomial_bound
end Helmholtz.Simple.FiniteMorse.RealArc
end
