import HourAIteration

/-!
A single bound for the finite list of spatial tests appearing in
the two exterior divisions. The bound is fixed before k, the
coefficient, and the angular input are selected.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Set Metric Filter
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.LocalResolvent (lap)
open Helmholtz.Direct.Comparison (dx lap_dx)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (plateau plateau_compact)
open scoped ContDiff

variable {φ u : Function2} {S A B : ℝ}

def LocalTest (φ : Function2) := Test φ ∧ tsupport φ ⊆ closedBall (0:Plane) 2

theorem LocalTest.partial (h : LocalTest φ) (j : Fin 2) : LocalTest (dx j φ) :=
  ⟨h.1.diff j,(tsupport_fderiv_apply_subset ℝ (basisVec j)).trans h.2⟩

theorem LocalTest.lap_test (h : LocalTest φ) : LocalTest (lap φ) := by
  refine ⟨h.1.laplacian,closure_minimal ?_ isClosed_closedBall⟩
  intro x hx
  by_contra hs
  have hd (j : Fin 2) : dx j (dx j φ) x = 0 := image_eq_zero_of_notMem_tsupport
    (fun ht => hs (((h.partial j).partial j).2 ht))
  exact hx (by rw [lap_dx h.1.1,hd,hd,add_zero])

def SmallOn (u : Function2) (A : ℝ) :=
  0 ≤ A ∧ Continuous u ∧ ∀ x, ‖x‖ ≤ 2 → ‖u x‖ ≤ A

theorem LocalTest.bound (ht : LocalTest φ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u A, SmallOn u A →
      Size (φ*u) (D*A) ∧ ∀ x, ‖(φ*u) x‖ ≤ D*A := by
  have hr := Regular.compact ht.1.1.continuous ht.1.2
  obtain ⟨C,hC⟩ := hr.2.2
  let D := max (amt φ) C
  have hD : 0 ≤ D := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  refine ⟨D,hD,?_⟩
  intro u A hu
  have h (x) : ‖(φ*u) x‖ ≤ A*‖φ x‖ := by
    by_cases hx : x ∈ tsupport φ
    · have hx' : ‖x‖ ≤ 2 := by simpa [mem_closedBall] using ht.2 hx
      rw [Pi.mul_apply,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hu.2.2 _ hx') (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  constructor
  · rw [mul_comm D A]
    exact (hr.mem.enlarge (le_max_left (amt φ) C)).scale (hr.1.mul hu.2.1) hu.1 h
  · intro x
    rw [mul_comm D]
    exact (h x).trans (mul_le_mul_of_nonneg_left ((hC x).trans (le_max_right _ _)) hu.1)

theorem LocalTest.controlled (ht : LocalTest φ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u A, SmallOn u A → Controlled u φ (D*A) := by
  obtain ⟨C,hC,H⟩ := ht.bound
  obtain ⟨L,hL,H'⟩ := ht.lap_test.bound
  obtain ⟨X,_,hx⟩ := (ht.partial 0).bound
  obtain ⟨Y,_,hy⟩ := (ht.partial 1).bound
  let D := max (max C L) (max X Y)
  have he : C ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨D,hC.trans he,?_⟩
  intro u A hu
  have mono {a : ℝ} (h : a ≤ D) := mul_le_mul_of_nonneg_right h hu.1
  obtain ⟨h₁,h₂⟩ := H u A hu
  refine ⟨h₁.enlarge (mono he),fun x => (h₂ x).trans (mono he),
    (H' u A hu).1.enlarge (mono ((le_max_right _ _).trans (le_max_left _ _))),?_⟩
  intro i
  fin_cases i
  · exact (hx u A hu).1.enlarge (mono ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hy u A hu).1.enlarge (mono ((le_max_right _ _).trans (le_max_right _ _)))

theorem LocalTest.nested (ht : LocalTest φ) (i : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u A, SmallOn u A → Nested i u φ (D*A) := by
  induction i generalizing φ with
  | zero => exact ht.controlled
  | succ i ih =>
    obtain ⟨C,hC,H⟩ := ht.controlled
    obtain ⟨X,_,hx⟩ := ih (ht.partial 0)
    obtain ⟨Y,_,hy⟩ := ih (ht.partial 1)
    refine ⟨max C (max X Y),hC.trans (le_max_left _ _),?_⟩
    intro u A hu
    rw [Nested]
    have h₀ : Nested 0 u φ (C*A) := H u A hu
    refine ⟨h₀.weaken (mul_le_mul_of_nonneg_right (le_max_left _ _) hu.1),?_⟩
    intro j
    fin_cases j
    · exact (hx u A hu).weaken (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hu.1)
    · exact (hy u A hu).weaken (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hu.1)

def sample (γ : Plane → ℝ) (x : Plane) := (γ x:ℂ)

theorem sample_test {γ : Plane → ℝ} (hγ : plateau γ (9/8) (5/4)) :
    LocalTest (sample γ) := by
  refine ⟨⟨Complex.ofRealCLM.contDiff.comp hγ.1,
    (plateau_compact hγ).comp_left Complex.ofReal_zero⟩,closure_minimal ?_ isClosed_closedBall⟩
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  exact hx (by simp [sample,hγ.2.2.2.2 x (by linarith)])

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
