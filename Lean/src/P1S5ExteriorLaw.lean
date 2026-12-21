import P1S5BandPower

/-!
Class C. Lemma 5.9, source/main.tex 3140–3157.
Deduce the exterior phase identity by uniqueness of the split system.
Both sides are covered by the same argument. The prescribed sign is
on generator data only.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.Concentration
open Helmholtz.Concentration.MetricPair Real Set
set_option maxHeartbeats 1250000

def companion (z : Plane) : Family :=
  if z 0 < 0 then fun a => action (barData a) else fun a => (action a).symm

def side (z : Plane) : Bool := decide (z 0 < 0)

variable {G : Plane → ℂ} {J : ℕ} {h c κ m B C : ℝ} {z : Plane}
    {U V : ListField} {x y : Orbit} {a : ℝ → GeneratorData}

theorem transport_relation (z : Plane) (a : GeneratorData) (x : AngularJet) :
    left a (companion z a x) = transport z a (right a x) := by
  unfold left right companion transport
  split
  · have he := (pair_identities a).2.1 (action (barData a) x)
    rw [Equiv.symm_apply_apply] at he
    exact he
  have he := (pair_identities a).2.2 ((action a).symm x)
  rw [Equiv.apply_symm_apply] at he
  exact he

theorem preserves_sides (ha : DataSide (side z) J a) (hx : OneSide false J x)
    (hy : OneSide true J y) :
    OneSide false J (fun t => companion z (a t) (x t)) ∧
      OneSide true J (fun t => transport z (a t) (y t)) := by
  unfold side at ha
  unfold companion transport
  split
  · rename_i hz
    rw [decide_eq_true hz] at ha
    exact ⟨side_evolve ha.bar hx 1,side_evolve ha hy 1⟩
  rename_i hz
  rw [decide_eq_false hz] at ha
  exact ⟨side_evolve ha hx (-1),side_evolve ha.bar hy (-1)⟩

theorem transport_solves (ha : DataSide (side z) J a) (hu : Solves right a J x y) :
    Solves left a J (fun t => companion z (a t) (x t)) (fun t => transport z (a t) (y t)) := by
  obtain ⟨hx,hy⟩ := preserves_sides ha hu.1 hu.2.1
  refine ⟨hx,hy,?_⟩
  intro θ
  simp only [transport_relation]
  exact (hu.2.2 θ).map (transport_local z) _

theorem outside_law (hu : Built G κ m B J left U) (hv : Built G κ m C J right V)
    (ha : ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ = 1/3 → c < |z 0| →
      DataSide (side z) J (datum G κ h m z)) :
    OutsideLaw G κ m c J U V := by
  intro h hh z hz hc n hn θ
  have hz' : ‖z‖ ≤ 1 := by linarith
  have h₁ := hu.solves turn_left left_local hh hz'
  have h₂ := hv.solves turn_right right_local hh hz'
  have ht := transport_solves (ha h hh z hz hc) h₂
  have he := (Solves.unique left_local h₁ ht θ).2 n hn 0 (by omega)
  have hl := transport_local z (datum G κ h m z θ)
    (hv.prior_agree hh hz' hn (by omega : 0 ≤ retained J n+1) θ)
  rw [← hl]
  simpa only [jet,iteratedDeriv_zero,diff] using congrArg
    (fun u : ℂ => u - phase V h (n+1) z θ) he

#print axioms transport_relation
#print axioms preserves_sides
#print axioms transport_solves
#print axioms outside_law
end Helmholtz.P1S5Flow
end
