import GeCritical

/-!
Appendix B.2, lines 2955–2957 and 2974–2987. Classification C.
Polarize the actual bilinear eikonal identity in a spatial direction
and in the real angle. Both product terms contribute the same sum,
hence the factor 1/2 in the momentum equation.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

theorem deriv_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (d : ι → ℂ)
    {x : ℝ} (h : ∀ i ∈ s, HasDerivAt (f i) (d i) x) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, d i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0:ℂ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem reflect_two (n : ℕ) (a b : Fin 2 → ℕ → ℂ) :
    (∑ j ∈ Finset.range (n+1), ∑ l : Fin 2, a l j * b l (n-j)) =
    (∑ j ∈ Finset.range (n+1), ∑ l : Fin 2, b l j * a l (n-j)) := by
  refine Finset.sum_bij (fun i _ => n-i) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_range]
    omega
  · intro i hi j hj he
    rw [Finset.mem_range] at hi hj
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨n-j,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [show n-(n-i)=i by omega]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem differentiate_square (n : ℕ) {x : ℝ}
    (f : Fin 2 → ℕ → ℝ → ℂ) (d : Fin 2 → ℕ → ℂ) {g : ℝ → ℂ} {v : ℂ}
    (hf : ∀ l, ∀ i ≤ n, HasDerivAt (f l i) (d l i) x)
    (hg : HasDerivAt g v x)
    (he : ∀ᶠ t in 𝓝 x, (∑ i ∈ Finset.range (n+1), ∑ l : Fin 2,
      f l i t * f l (n-i) t) = g t) :
    v/2 = ∑ i ∈ Finset.range (n+1), ∑ l : Fin 2, d l i * f l (n-i) x := by
  let A := fun i l => d l i * f l (n-i) x
  let B := fun i l => f l i x * d l (n-i)
  have hd : HasDerivAt (fun t => ∑ i ∈ Finset.range (n+1), ∑ l : Fin 2,
      f l i t * f l (n-i) t)
      (∑ i ∈ Finset.range (n+1), ∑ l : Fin 2, (A i l + B i l)) x := by
    refine deriv_sum _ (fun i t => ∑ l : Fin 2, f l i t * f l (n-i) t) _ ?_
    intro i hi
    refine deriv_sum _ (fun l t => f l i t * f l (n-i) t) _ ?_
    intro l _
    exact (hf l i (by simpa using hi)).mul (hf l (n-i) (Nat.sub_le _ _))
  have hu := hg.unique (hd.congr_of_eventuallyEq (Filter.EventuallyEq.symm he))
  simp only [Finset.sum_add_distrib,A,B] at hu
  rw [reflect_two n (fun l i => f l i x) d] at hu
  rw [hu]
  ring

def dx (Φ : PhaseJet) (l : Fin 2) (i : ℕ) (x : Plane) (θ : ℝ) :=
  fderiv ℝ (fun y => Φ i y θ) x (basisVec l)

def hes (Φ : PhaseJet) (l k : Fin 2) (i : ℕ) (x : Plane) (θ : ℝ) :=
  fderiv ℝ (fun y => dx Φ k i y θ) x (basisVec l)

def turn (Φ : PhaseJet) (l : Fin 2) (i : ℕ) (x : Plane) (θ : ℝ) :=
  deriv (dx Φ l i x) θ

def half (μ : MetricJet) (l : Fin 2) (i : ℕ) (x : Plane) :=
  (fderiv ℝ (μ i) x (basisVec l) : ℂ)/2

theorem differentiate_space {J n : ℕ} {μ : MetricJet} {Φ : PhaseJet}
    (he : Eikonal μ Φ J) (hn : n ≤ J) {x : Plane} (hx : x ∈ U) (θ : ℝ)
    (l : Fin 2) (hm : DifferentiableAt ℝ (μ n) x)
    (hf : ∀ k, ∀ i ≤ n, DifferentiableAt ℝ (fun y => dx Φ k i y θ) x) :
    half μ l n x = ∑ i ∈ Finset.range (n+1), ∑ k : Fin 2,
      hes Φ l k i x θ * dx Φ k (n-i) x θ := by
  let c := fun t : ℝ => x + t • basisVec l
  have hc : HasDerivAt c (basisVec l) 0 := by
    simpa only [c,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (basisVec l)).const_add x)
  have h₀ : c 0 = x := by simp [c]
  have hμ : HasDerivAt (fun t => (μ n (c t) : ℂ))
      (fderiv ℝ (μ n) x (basisVec l) : ℂ) 0 := by
    have hm' : HasFDerivAt (μ n) (fderiv ℝ (μ n) x) (c 0) := by
      rw [h₀]
      exact hm.hasFDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hm'.comp_hasDerivAt 0 hc)
  let f := fun k i t => dx Φ k i (c t) θ
  have h₁ (k : Fin 2) (i : ℕ) (hi : i ≤ n) :
      HasDerivAt (f k i) (hes Φ l k i x θ) 0 := by
    have hd : HasFDerivAt (fun y => dx Φ k i y θ)
        (fderiv ℝ (fun y => dx Φ k i y θ) x) (c 0) := by
      rw [h₀]
      exact (hf k i hi).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hc
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ U :=
    hc.continuousAt.eventually (isOpen_ball.mem_nhds (by rwa [h₀] : c 0 ∈ U))
  have h₂ := differentiate_square n f (fun k i => hes Φ l k i x θ) h₁ hμ
    (hu.mono fun t ht => he n hn (c t) ht θ)
  simpa only [f,h₀,half] using h₂

theorem differentiate_turn {J n : ℕ} {μ : MetricJet} {Φ : PhaseJet}
    (he : Eikonal μ Φ J) (hn : n ≤ J) {x : Plane} (hx : x ∈ U) (θ : ℝ)
    (hf : ∀ k, ∀ i ≤ n, DifferentiableAt ℝ (dx Φ k i x) θ) :
    (0:ℂ) = ∑ i ∈ Finset.range (n+1), ∑ k : Fin 2,
      turn Φ k i x θ * dx Φ k (n-i) x θ := by
  have h := differentiate_square n (fun k i => dx Φ k i x)
    (fun k i => turn Φ k i x θ) (fun k i hi => (hf k i hi).hasDerivAt)
    (hasDerivAt_const θ (μ n x:ℂ)) (Filter.Eventually.of_forall (he n hn x hx))
  simpa only [zero_div] using h

#print axioms deriv_sum
#print axioms reflect_two
#print axioms differentiate_square
#print axioms differentiate_space
#print axioms differentiate_turn
end Helmholtz.Concentration.BTwo.Ge
end
