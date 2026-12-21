import HourFDetector

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Turn arbitrary rapid positive-cost majorants into a uniform
threshold for a monotone proposition. This works for varying angles
and varying words. It makes no measurable or continuous selections. -/
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem uniform_cost {X : Type} (Q : ℝ → ℝ → X → Prop) (H : ℝ → ℝ → X → ℝ → Prop)
    (hm : ∀ n k x ε ε', H n k x ε → ε ≤ ε' → H n k x ε')
    (hs : ∀ N k : ℕ → ℝ, Mesh N k → ∀ z : ℕ → X, (∀ i, Q (N i) (k i) (z i)) →
      ∃ e : ℕ → ℝ, Negligible (scale k) e ∧ ∀ i, H (N i) (k i) (z i) (e i))
    (J : ℕ) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ x, Q N k x → H N k x (N^(-a)) := by
  let bad := fun (n k ε : ℝ) => 0 ≤ ε ∧ ∃ x, Q n k x ∧ ¬H n k x ε
  have hbad : ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ ε, bad N k ε → ‖ε‖ ≤ N^(-(a+1)) := by
    refine uniform_of_sequences bad J ?_ (a+1)
    intro N k ε hε hN ha hz
    have d : Mesh N k := mesh_of_window (fun n => ⟨(hε n).1,(hε n).2.1.1⟩) hN ha hz
    choose z hq hn using (show ∀ i, ∃ x, Q (N i) (k i) x ∧ ¬H (N i) (k i) x (ε i)
      from fun i => (hε i).2.2.2)
    obtain ⟨e,he,hH⟩ := hs N k d z hq
    refine rapid_dom he ?_
    intro i
    rw [Real.norm_of_nonneg (hε i).2.2.1]
    exact (le_of_not_ge fun hh => hn i (hm _ _ _ _ _ (hH i) hh)).trans (le_abs_self _)
  filter_upwards [hbad,eventually_gt_atTop (1:ℝ)] with N hb hN
  intro k hk x hq
  by_contra hn
  have hp : 0 < N := zero_lt_one.trans hN
  have hh := hb k hk (N^(-a)) ⟨by positivity,x,hq,hn⟩
  rw [Real.norm_of_nonneg (by positivity)] at hh
  exact (Real.rpow_lt_rpow_of_exponent_lt hN (by linarith : -(a+1) < -a)).not_ge hh

variable {r p i j : ℕ} {h : LensData r p} {F : ℝ → DiskOp} {δ : ℝ}
    {A : Op ℂ LocalOp} {lee : LeeFlow (Phase ℂ)} {B : ℂ → ℂ} {rev : Bool}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : SphereChart E}

abbrev fromIncident (h : LensData r p) (F : ℝ → DiskOp) (A : Op ℂ LocalOp)
    (δ : ℝ) (rev : Bool) (N k : ℝ) (y : Angle) :=
  incoming r (spacing r) (panels h N)
    (projected (medium h) A (select δ rev) (F k) k⁻¹ y)

abbrev fromResponse (h : LensData r p) (F : ℝ → DiskOp)
    (i : ℕ) (N k : ℝ) (z : GlobalWave) :=
  traceAt r (panels h N) (R (medium h) (F k)) i z

theorem incident_uniform (o : Optics F A lee B) (m : Margin h δ)
    (W : WeylLocal A) (rt : RoundTheory A S) (rev : Bool) (J : ℕ) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ y : Angle, ∀ j, j+1 < 2^r →
      let X := fromIncident h F A δ rev N k y
      DirectedChart S r k rev (X j) (X (j+1)) (N^(-a)) := by
  have hall : ∀ᶠ N : ℝ in atTop, ∀ j : Fin (2^r), j.val+1 < 2^r →
      ∀ k ∈ Icc (N^2) (N^J), ∀ y : Angle,
      let X := fromIncident h F A δ rev N k y
      DirectedChart S r k rev (X j.val) (X (j.val+1)) (N^(-a)) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j.val+1 < 2^r
    · let H := fun N k (y : Angle) ε =>
        let X := fromIncident h F A δ rev N k y
        DirectedChart S r k rev (X j.val) (X (j.val+1)) ε
      have hh := uniform_cost (fun _ _ (_ : Angle) => True) H
        (fun _ _ _ _ _ => directed_mono)
        (fun _ _ d θ _ => observe_incident o W rt d m θ rev hj) J a
      exact hh.mono fun _ hh _ k hk y => hh k hk y trivial
    exact Eventually.of_forall fun _ h' => (hj h').elim
  exact hall.mono fun _ H k hk y j hj => H ⟨j,(Nat.lt_succ_self _).trans hj⟩ hj k hk y

theorem response_uniform (o : Optics F A lee B) (m : Margin h δ)
    (rt : RoundTheory A S) (rev : Bool) (J : ℕ) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ z,
      allSources h F A (select δ) rev N k z → ∀ i < 2^r, ∀ j, j+1 < 2^r →
      i ≠ j → i ≠ j+1 → let X := fromResponse h F i N k z
      DirectedChart S r k rev (X j) (X (j+1)) (N^(-a)) := by
  let Q := allSources h F A (select δ) rev
  let ok := fun i j : ℕ => j+1 < 2^r ∧ i ≠ j ∧ i ≠ j+1
  have hall : ∀ᶠ N : ℝ in atTop, ∀ i j : Fin (2^r), ok i j →
      ∀ k ∈ Icc (N^2) (N^J), ∀ z, Q N k z →
      let X := fromResponse h F i N k z
      DirectedChart S r k rev (X j.val) (X (j.val+1)) (N^(-a)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hh : ok i j
    · let H := fun N k z ε =>
        let X := fromResponse h F i N k z
        DirectedChart S r k rev (X j.val) (X (j.val+1)) ε
      have hH := uniform_cost Q H (fun _ _ _ _ _ => directed_mono)
        (fun _ _ d _ hz => observe_response o rt d m hz i.isLt hh.1 hh.2.1 hh.2.2) J a
      exact hH.mono fun _ hH _ => hH
    exact Eventually.of_forall fun _ h' => (hh h').elim
  exact hall.mono fun _ H k hk z hz i hi j hj he he' =>
    H ⟨i,hi⟩ ⟨j,(Nat.lt_succ_self _).trans hj⟩ ⟨hj,he,he'⟩ k hk z hz

theorem detector_uniform (o : Optics F A lee B) (m : Margin h δ)
    (W : WeylLocal A) (rt : RoundTheory A S) (P : PairingTheory A)
    (rev : Bool) (J : ℕ) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ θ : Angle, ∀ z,
      allSources h F A (select δ) rev N k z →
      ∀ i < 2^r, ∀ j < 2^r, Hop (!rev) i j →
      ReadChart S r k (total (medium h) (F k) k⁻¹ θ) z i j (N^(-a)) := by
  let Q := fun N k (x : Angle × GlobalWave) => allSources h F A (select δ) rev N k x.2
  have hall : ∀ᶠ N : ℝ in atTop, ∀ i j : Fin (2^r), Hop (!rev) i j →
      ∀ k ∈ Icc (N^2) (N^J), ∀ x, Q N k x →
      ReadChart S r k (total (medium h) (F k) k⁻¹ x.1) x.2 i j (N^(-a)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hh : Hop (!rev) i j
    · let H := fun (_ : ℝ) k (x : Angle × GlobalWave) ε =>
        ReadChart S r k (total (medium h) (F k) k⁻¹ x.1) x.2 i j ε
      have hH := uniform_cost Q H (fun _ _ _ _ _ => read_mono)
        (fun _ _ d x hz => observe_detector o W rt P d m (fun n => (x n).1)
          (z:=fun n => (x n).2) hz i.isLt j.isLt hh) J a
      exact hH.mono fun _ hH _ => hH
    exact Eventually.of_forall fun _ h' => (hh h').elim
  exact hall.mono fun _ H k hk θ z hz i hi j hj hh =>
    H ⟨i,hi⟩ ⟨j,hj⟩ hh k hk (θ,z) hz

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
