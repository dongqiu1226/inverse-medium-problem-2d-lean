import Helmholtz.P1S5Signs
import P1S5Restrict

/-!
Class C. Lemma 5.9, source/main.tex 3050–3064, 3131–3157.
Uniqueness of the finite split under a true pointwise nonlinear map
on the jets. Only the retained angular derivatives are used.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.Concentration
open Helmholtz.Concentration.MetricPair Real Set
set_option maxHeartbeats 1250000

abbrev Orbit := ℝ → AngularJet
def OneSide (σ : Bool) (J : ℕ) (x : Orbit) :=
  ∀ n < J, ∀ q ≤ retained J n, Signed σ (fun t => x t (n,q))

def Solves (F : Family) (a : ℝ → GeneratorData) (J : ℕ) (x y : Orbit) :=
  OneSide false J x ∧ OneSide true J y ∧ ∀ θ, Match J (F (a θ) (x θ)) (y θ)

variable {G : Plane → ℂ} {J n q : ℕ} {h κ m B : ℝ} {z : Plane} {σ : Bool}
    {F : Family} {U : ListField} {x y v w : Orbit} {a : ℝ → GeneratorData}

theorem Built.solves (hu : Built G κ m B J F U) (hf : Equivariant F) (hl : Local F)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) :
    Solves F (datum G κ h m z) J (jet (negative U h) z) (jet (phase U h) z) := by
  refine ⟨?_,?_,hu.solution hf hl hh hz⟩
  · intro n hn q hq
    simp only [jet,hu.negative_derivative hh hz hn hq]
    exact (Signed.projected _ _).neg
  intro n hn q hq
  simp only [jet,hu.positive_derivative hh hz hn hq]
  exact Signed.projected _ _

theorem Solves.unique (hf : Local F) (hu : Solves F a J x y) (hv : Solves F a J v w) :
    ∀ θ, Match J (x θ) (v θ) ∧ Match J (y θ) (w θ) := by
  have he : ∀ n < J, ∀ q ≤ retained J n, ∀ θ, x θ (n,q) = v θ (n,q) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn q hq
      have hd : (fun t => y t (n,q) - w t (n,q)) =
          fun t => x t (n,q) - v t (n,q) := by
        funext t
        have hy : Agree n q (x t) (v t) := by
          intro j hj r hr
          exact ih j hj (hj.trans hn) r (allowed hn hj (by unfold required; omega)) t
        have h := hf (a t) hy
        unfold diff at h
        rw [hu.2.2 t n hn q hq,hv.2.2 t n hn q hq] at h
        linear_combination h
      have hp := (hu.2.1 n hn q hq).sub (hv.2.1 n hn q hq)
      rw [hd] at hp
      exact fun θ => sub_eq_zero.mp (hp.unique ((hu.1 n hn q hq).sub (hv.1 n hn q hq)) θ)
  intro θ
  have hx : Match J (x θ) (v θ) := fun n hn q hq => he n hn q hq θ
  exact ⟨hx,(hu.2.2 θ).symm.trans ((hx.map hf (a θ)).trans (hv.2.2 θ))⟩

theorem OneSide.reflected (hx : OneSide σ J x) : OneSide (!σ) J (fun t => reflect (x t)) :=
  fun n hn q hq => (hx n hn q hq).reflect

#print axioms Built.solves
#print axioms Solves.unique
#print axioms OneSide.reflected
end Helmholtz.P1S5Flow
end
