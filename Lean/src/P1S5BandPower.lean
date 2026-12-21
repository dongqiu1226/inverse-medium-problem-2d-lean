import P1S5Unique
import Helmholtz.P1S5BandTime

/-!
Class C. Lemma 5.9, source/main.tex 3140–3157.
Strict Fourier signs for the real Picard stages. A generator factor is
kept inside the induction, so the zeroth power need not have a sign.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration.MetricPair Finset
set_option maxHeartbeats 1350000

def DataSide (σ : Bool) (J : ℕ) (a : ℝ → GeneratorData) :=
  ∀ k < J, ∀ l, k+l ≤ 3*J → Signed σ (fun t => a t k l)

def TimeSide (σ : Bool) (J : ℕ) (x : ℝ → Orbit) :=
  ∀ n < J, ∀ r ≤ retained J n, SidePath σ (fun s t => x s t (n,r))

variable {σ : Bool} {J n r : ℕ} {x : ℝ → Orbit} {a : ℝ → GeneratorData}

theorem DataSide.bar (ha : DataSide σ J a) : DataSide (!σ) J (fun t => barData (a t)) :=
  fun k hk l hl => (ha k hk l hl).reflect

theorem side_power (hx : TimeSide σ J x) (k : ℕ) (hn : n < J) (hr : r ≤ retained J n)
    {g : Path} (hg : SidePath σ g) :
    SidePath σ (fun s t => g s t * jetPower (x s t) k n r) := by
  induction k generalizing n r g with
  | zero =>
    by_cases he : n = 0 ∧ r = 0
    · simpa [jetPower,he] using hg
    simp only [jetPower,if_neg he,mul_zero]
    exact SidePath.zero _
  | succ k ih =>
    simp only [jetPower,Finset.mul_sum,← mul_assoc]
    apply SidePath.sum
    intro j hj
    apply SidePath.sum
    intro l hl
    have hj' := mem_range.mp hj
    have hl' := mem_range.mp hl
    have hq := allowed hn hj' (q:=l+1) (by unfold required; omega)
    have hq' : r-l ≤ retained J (n-(j+1)) := by
      unfold retained at *
      omega
    have hg' : SidePath σ (fun s t => g s t*(r.choose l:ℂ)) := by
      simpa only [mul_comm] using hg.scale (r.choose l:ℂ)
    exact ih (by omega : n-(j+1) < J) hq' (hg'.mul (hx j (hj'.trans hn) (l+1) hq))

theorem side_field (ha : DataSide σ J a) (hx : TimeSide σ J x)
    (hn : n < J) (hr : r ≤ retained J n) :
    SidePath σ (fun s t => vectorField (a t) (x s t) (n,r)) := by
  simp only [vectorField]
  apply SidePath.sum
  intro k hk
  apply SidePath.sum
  intro l hl
  have hk' := mem_range.mp hk
  have hl' := mem_range.mp hl
  have hd := needed hn
  unfold required at hd
  have hu := ha k (by omega) l (by omega)
  apply side_power hx k hn ((Nat.sub_le r l).trans hr)
  apply SidePath.static
  convert hu.scale ((r.choose l:ℂ)/k.factorial) using 1
  funext t
  ring

theorem side_stage {y : Orbit} (ha : DataSide σ J a) (hy : OneSide σ J y) (l : ℕ) :
    TimeSide σ J (fun s t => stage (vectorField (a t)) l s (y t)) := by
  induction l with
  | zero => exact fun n hn r hr => SidePath.static (hy n hn r hr)
  | succ l ih =>
    intro n hn r hr
    simp only [stage]
    exact (SidePath.static (hy n hn r hr)).add (side_field ha ih hn hr).primitive

theorem side_evolve {y : Orbit} (ha : DataSide σ J a) (hy : OneSide σ J y) (s : ℝ) :
    OneSide σ J (fun t => evolve order (vectorField (a t)) s (y t)) :=
  fun n hn r hr => (side_stage ha hy (n+1) n hn r hr).eval s

#print axioms DataSide.bar
#print axioms side_power
#print axioms side_field
#print axioms side_stage
#print axioms side_evolve
end Helmholtz.P1S5Flow
end
