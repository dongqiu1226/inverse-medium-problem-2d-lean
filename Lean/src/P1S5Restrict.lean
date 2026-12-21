import P1S5Odd
import P1S5Outside

/-!
Class C. Lemma 5.9, source/main.tex 3092–3118.
Restricting a full angular jet commutes with every local action.
Compute extra coefficients when proving joint regularity and
retain the original series when testing stationary values.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Cone

variable {G : Plane → ℂ} {κ h m B c b : ℝ} {J n q D N : ℕ} {F : Family}
    {U : ListField} {z : Plane} {A : Set Plane}

variable {L : ℕ} {x y w : AngularJet}

def Match (J : ℕ) (x y : AngularJet) :=
  ∀ n < J, ∀ q ≤ retained J n, x (n,q) = y (n,q)

theorem Match.refl (J : ℕ) (x : AngularJet) : Match J x x :=
  fun _ _ _ _ => rfl

theorem Match.symm (hx : Match J x y) : Match J y x :=
  fun n hn q hq => (hx n hn q hq).symm

theorem Match.trans (hx : Match J x y) (hy : Match J y w) : Match J x w :=
  fun n hn q hq => (hx n hn q hq).trans (hy n hn q hq)

theorem Match.reflected (hx : Match J x y) : Match J (reflect x) (reflect y) :=
  fun n hn q hq => congrArg (fun a : ℂ => conj a) (hx n hn q hq)

theorem Match.agree (hx : Match J x y) (hn : n < J) (hq : q ≤ retained J n+1) :
    Agree n q x y := by
  intro i hi r hr
  exact hx i (hi.trans hn) r (allowed hn hi (by unfold required; omega))

theorem Match.map (hx : Match J x y) (hf : Local F) (a : GeneratorData) :
    Match J (F a x) (F a y) := by
  intro n hn q hq
  have he := hf a (hx.agree hn (by omega : q ≤ retained J n+1))
  unfold diff at he
  rw [hx n hn q hq] at he
  linear_combination he

theorem Built.solution (hu : Built G κ m B J F U) (hf : Equivariant F) (hl : Local F)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (θ : ℝ) :
    Match J (F (datum G κ h m z θ) (jet (negative U h) z θ)) (jet (phase U h) z θ) :=
  fun _ hn _ hq => hu.split hf hl hh hz hn hq θ

theorem Built.prior_agree (hu : Built G κ m B J F U) (hh : h ∈ Ioc 0 1)
    (hz : ‖z‖ ≤ 1) (hn : n < J) (hq : q ≤ retained J n+1) (θ : ℝ) :
    Agree n q (jet (phase U h) z θ) (priorPlus (U h z) n θ) := by
  intro j hj r hr
  have hu' := allowed hn hj (q:=r) (by unfold required; omega)
  simp only [jet,priorPlus,hj,if_true,hu.positive_derivative hh hz (hj.trans hn) hu']

theorem transport_local (z : Plane) : Local (transport z) := by
  unfold transport
  split
  · exact forward_local
  exact inverse_local.bar

#print axioms Match.refl
#print axioms Match.symm
#print axioms Match.trans
#print axioms Match.reflected
#print axioms Match.agree
#print axioms Match.map
#print axioms Built.solution
#print axioms Built.prior_agree
#print axioms transport_local

theorem gain_mono (hl : J ≤ L) (hh : h ∈ Ioc 0 1) (z : Plane) :
    gain L h z ≤ gain J h z := by
  unfold gain
  split
  · exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
      (by gcongr)
  exact le_rfl

theorem Built.reduce (hu : Built G κ m B L F U) (hB : 0 ≤ B) (hl : J ≤ L) :
    Built G κ m B J F U := by
  have hr (i : ℕ) : retained J i ≤ retained L i := by unfold retained;omega
  intro h hh z hz
  obtain ⟨hg,hg'⟩ := hu h hh z hz
  constructor
  · intro i hi q hq θ
    exact hg i (hi.trans_le hl) q (hq.trans (Nat.add_le_add_right (hr i) _)) θ
  intro i hi
  obtain ⟨hs,ht⟩ := hg' i (hi.trans_le hl)
  refine ⟨fun j hj => hs j (hj.trans (hr i)),?_⟩
  intro j hj
  have hp := hh.1
  exact (ht j (hj.trans (Nat.add_le_add_right (hr i) _))).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (gain_mono hl hh z) hB) (by positivity))

#print axioms gain_mono
#print axioms Built.reduce
end Helmholtz.P1S5Flow
end
