import Helmholtz.P1S5PolarAlgebra

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
The three polar expansions have a common affine part after inversion.
Cancel it exactly before differentiating. Neither the remainder field
nor its norm occurs in the hypotheses of the cancellation estimate.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Helmholtz.Data
set_option maxHeartbeats 1100000

structure Coeffs where
  a : Polar → ℝ
  l : Polar → ℝ
  b₀ : Polar → ℝ
  b₁ : Polar → ℝ
  b₂ : Polar → ℝ

def Coeffs.D (g : Coeffs) (p : Polar) := g.a p + p.2.1 * g.l p + p.2.1 * p.2.1 * g.b₀ p
def Coeffs.J (g : Coeffs) (p : Polar) := 1 + p.2.1 * p.2.1 * g.b₁ p
def Coeffs.W (g : Coeffs) (p : Polar) :=
  (g.a p)⁻¹ - p.2.1 * g.l p / (g.a p)^2 + p.2.1^2 * g.b₂ p

def Coeffs.reduced (g : Coeffs) (p : Polar) :=
  2 * (((g.l p * (g.l p + p.2.1 * g.b₀ p) - g.a p * g.b₀ p) /
     g.D p / g.a p / g.a p - g.b₁ p / g.D p / g.J p) - g.b₂ p)

structure Coeffs.Good (g : Coeffs) (c B : ℝ) (p : Polar) : Prop where
  a : Bounded B g.a p
  l : Bounded B g.l p
  b₀ : Bounded B g.b₀ p
  b₁ : Bounded B g.b₁ p
  b₂ : Bounded B g.b₂ p
  ha : c ≤ g.a p
  hd : c ≤ g.D p
  hj : c ≤ g.J p

theorem cancel_scalar {r a l b u v d j : ℝ}
    (hr : r ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0) (hj : j ≠ 0)
    (hd' : d = a + r*l + r*r*b) (hj' : j = 1+r*r*u) :
    2 / (r*d*j) - 2*(a⁻¹ - r*l/a^2 + r^2*v)*r⁻¹ =
    r * (2 * (((l*(l+r*b)-a*b)/d/a/a - u/d/j) - v)) := by
  have h₁ : 1/(d*j) = 1/d - r^2*u/d/j := by
    field_simp
    rw [hj']
    ring
  have h₂ : 1/d - a⁻¹ + r*l/a^2 = r^2*((l*(l+r*b)-a*b)/d/a/a) := by
    field_simp
    rw [hd']
    ring
  calc
    _ = 2 * r⁻¹ * (1/(d*j) - a⁻¹ + r*l/a^2 - r^2*v) := by field_simp; ring
    _ = 2 * r⁻¹ * ((1/d - a⁻¹ + r*l/a^2) - r^2*u/d/j - r^2*v) := by rw [h₁]; ring
    _ = _ := by rw [h₂]; field_simp

theorem Coeffs.cancel {g : Coeffs} {c B : ℝ} {p : Polar}
    (hg : g.Good c B p) (hc : 0 < c) (hr : p.2.1 ≠ 0) :
    2 / (p.2.1 * g.D p * g.J p) - 2 * g.W p * p.2.1⁻¹ = p.2.1 * g.reduced p :=
  cancel_scalar hr (hc.trans_le hg.ha).ne' (hc.trans_le hg.hd).ne'
    (hc.trans_le hg.hj).ne' rfl rfl

theorem reduced_bound (R B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : Coeffs) (p : Polar),
      p ∈ domain R → g.Good c B p → Bounded M g.reduced p := by
  let I := {i : Coeffs × Polar // i.2 ∈ domain R ∧ i.1.Good c B i.2}
  let X (i : I) := i.val.2
  let G (i : I) := i.val.1
  have hs (i : I) : X i ∈ domain R := i.property.1
  have h (i : I) : (G i).Good c B (X i) := i.property.2
  have hr : Uniform X (fun _ p => p.2.1) :=
    uniform_fixed (domain_compact R) hs (by fun_prop)
  have h₁ : Uniform X (fun _ _ => 1) :=
    uniform_fixed (domain_compact R) hs contDiff_const
  have h₂ : Uniform X (fun _ _ => 2) :=
    uniform_fixed (domain_compact R) hs contDiff_const
  have ha : Uniform X (fun i => (G i).a) := ⟨B,fun i => (h i).a⟩
  have hl : Uniform X (fun i => (G i).l) := ⟨B,fun i => (h i).l⟩
  have hb : Uniform X (fun i => (G i).b₀) := ⟨B,fun i => (h i).b₀⟩
  have hu : Uniform X (fun i => (G i).b₁) := ⟨B,fun i => (h i).b₁⟩
  have hv : Uniform X (fun i => (G i).b₂) := ⟨B,fun i => (h i).b₂⟩
  have hd : Uniform X (fun i => (G i).D) := (ha.add (hr.mul hl)).add ((hr.mul hr).mul hb)
  have hj : Uniform X (fun i => (G i).J) := h₁.add ((hr.mul hr).mul hu)
  have hm := (hl.mul (hl.add (hr.mul hb))).sub (ha.mul hb)
  have ht := ((hm.div hd hc (fun i => (h i).hd)).div ha hc
    (fun i => (h i).ha)).div ha hc (fun i => (h i).ha)
  have hk := (hu.div hd hc (fun i => (h i).hd)).div hj hc (fun i => (h i).hj)
  have hz : Uniform X (fun i => (G i).reduced) := h₂.mul ((ht.sub hk).sub hv)
  obtain ⟨M,hM⟩ := hz
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro g p hp hg
  have he : Bounded M g.reduced p := hM ⟨(g,p),hp,hg⟩
  rwa [abs_of_nonneg he.pos]

#print axioms cancel_scalar
#print axioms Coeffs.cancel
#print axioms reduced_bound
end Helmholtz.P1S5Polar
end
