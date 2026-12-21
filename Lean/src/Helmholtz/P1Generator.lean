import Helmholtz.P1CriticalPath

/-!
Class C, source/main.tex 3183–3198.
Specialize the critical-value comparison to a bivariate Taylor polynomial
of the same generator at both endpoints. Equality of endpoint phases is
only required at the level of finite jets at the chord angle.
-/
noncomputable section
namespace Helmholtz.P1Flow
open Polynomial Helmholtz.Concentration
set_option maxHeartbeats 900000

def generator (J : ℕ) (g : ℕ → ℕ → ℂ) (p : ℂ) (a : ℕ → ℂ)
    (m : Fin (J+1) → ℂ) : ℂ[X] :=
  let q := ∑ i : Fin (J+1), C (m i) * X^i.val
  X * ∑ i ∈ Finset.range (J+1), ∑ k ∈ Finset.range (J+1-i),
    C (g i k) * (correction J a)^i * (q - C p)^k

def momentum (J : ℕ) (Φ : PhaseJet) (z : Plane) (θ : ℝ) (a : ℕ → ℂ)
    (i : Fin (J+1)) : ℂ :=
  ∑ l ∈ Finset.range (i.val+1), ∑ n ∈ Finset.range (i.val-l+1),
    ((correction J a)^n).coeff (i.val-l) *
      iteratedDeriv (n+1) (Φ l z) θ / (n.factorial : ℂ)

def SameJets (J : ℕ) (U Φ : PhaseJet) (z z' : Plane) (θ : ℝ) :=
  ∀ i ≤ J, ∀ k ≤ J+1, table U z z' θ i k = table Φ z z' θ i k

/-- The generator coefficients g(i,k) include the two Taylor factorials.
The input PDE is evaluated at every formal angle. In particular its use
is not restricted to critical angles. -/
def GeneratorFlow (J : ℕ) (U : ℝ → PhaseJet) (z z' : Plane) (θ : ℝ) :=
  ∃ (L p : ℂ) (g : ℕ → ℕ → ℂ) (V : ℝ → ℕ → ℂ[X]),
    L ≠ 0 ∧ (∀ s, table (U s) z z' θ 0 1 = 0) ∧
    (∀ s, table (U s) z z' θ 0 2 = -L) ∧
    (∀ s, ∀ n ≤ J+1, JetDeriv (fun t => taylor J (table (U t) z z' θ) n) (V s n) s) ∧
    ∀ s, ∀ a : ℕ → ℂ, ∀ j ≤ J,
      let P := momentum J (U s) z θ a
      (compose (J+1) (V s) (correction J a)).coeff j =
        (generator J g p a (fun i => P i + substituted (U s) J z z' θ a 1 i.val)).coeff j -
        (generator J g p a P).coeff j

variable {J : ℕ} {U : ℝ → PhaseJet} {Φ Ψ : PhaseJet}
variable {z z' : Plane} {θ : ℝ}

theorem GeneratorFlow.common (h : GeneratorFlow J U z z' θ) :
    CommonFlow J U z z' θ := by
  obtain ⟨L,p,g,V,hL,h₀,h₂,hv,hg⟩ := h
  exact ⟨L,V,(fun s => momentum J (U s) z θ),
    (fun _ a m => (generator J g p a m).coeff),hL,h₀,h₂,hv,hg⟩

theorem SameJets.substitute (h : SameJets J Φ Ψ z z' θ) (a : ℕ → ℂ)
    {d j : ℕ} (hd : d ≤ 1) (hj : j ≤ J) :
    substituted Φ J z z' θ a d j = substituted Ψ J z z' θ a d j := by
  unfold substituted
  apply Finset.sum_congr rfl
  intro i hi
  replace hi := Finset.mem_range.mp hi
  apply Finset.sum_congr rfl
  intro n hn
  replace hn := Finset.mem_range.mp hn
  have he := h i (by omega) (n+d) (by omega)
  unfold table at he
  rw [he]

theorem common_generator {a b : ℕ → ℂ}
    (hu : GeneratorFlow J U z z' θ)
    (hΦ : SameJets J (U 1) Φ z z' θ) (hΨ : SameJets J (U 0) Ψ z z' θ)
    (ha : ∀ i ≤ J, substituted Φ J z z' θ a 1 i = 0)
    (hb : ∀ i ≤ J, substituted Ψ J z z' θ b 1 i = 0) :
    ∀ j ≤ J, substituted Φ J z z' θ a 0 j = substituted Ψ J z z' θ b 0 j := by
  have hc := flow_values hu.common
    (fun i hi => (hΦ.substitute a le_rfl hi).trans (ha i hi))
    (fun i hi => (hΨ.substitute b le_rfl hi).trans (hb i hi))
  intro j hj
  rw [← hΦ.substitute a (Nat.zero_le 1) hj,← hΨ.substitute b (Nat.zero_le 1) hj,hc j hj]

#print axioms GeneratorFlow.common
#print axioms SameJets.substitute
#print axioms common_generator
end Helmholtz.P1Flow
end
