import Helmholtz.P1Transport
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Positivity

/-! Section 6, lines 2544–2559, C.
Construct the transport hierarchy at every finite order. Locality forces
every correction into the same closed forward incidence set. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Helmholtz.Instability.P1Transport

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth energy strip restricted to the phase space P. Only the derivative
identities and bounds used in the geometric argument are recorded here. -/
structure Rays (P E : Type*) [TopologicalSpace P] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  Φ : ℝ → P → P
  pos : P → E
  mom : P → E
  force : P → E
  id : ∀ x, Φ 0 x = x
  group : ∀ t u x, Φ t (Φ u x) = Φ (u+t) x
  flow : Continuous (fun p : ℝ × P => Φ p.1 p.2)
  coord : Continuous pos
  dz : ∀ x t, HasDerivAt (fun u => pos (Φ u x)) ((2:ℝ) • mom (Φ t x)) t
  dp : ∀ x t, HasDerivAt (fun u => mom (Φ u x)) (force (Φ t x)) t
  escape : ∀ x, 1/2 ≤ inner ℝ (pos x) (force x) + 2 * ‖mom x‖^2
  speed : ∀ x, ‖mom x‖ ≤ 2

namespace Rays
variable (R : Rays P E)

/-- Closed support disk. Enlarging the given compact support to this disk
makes no assumption of a uniform transversal crossing. -/
def reaches : Set P := {x | ∃ t : ℝ, 0 ≤ t ∧ ‖R.pos (R.Φ t x)‖ ≤ 1/2}

theorem time_bound (x : P) {t : ℝ} (ht : 0 ≤ t) (hit : ‖R.pos (R.Φ t x)‖ ≤ 1/2) :
    t ≤ 4 * ‖R.pos x‖ + 2 := by
  have h := radial_growth (R.dz x) (R.dp x) (fun u => R.escape (R.Φ u x)) ht
  simp only [radial, R.id] at h
  have hlo := (abs_real_inner_le_norm (R.pos x) (R.mom x)).trans
    (mul_le_mul_of_nonneg_left (R.speed x) (norm_nonneg _))
  have hhi := (real_inner_le_norm (R.pos (R.Φ t x)) (R.mom (R.Φ t x))).trans
    (mul_le_mul hit (R.speed _) (norm_nonneg _) (by norm_num))
  linarith [(abs_le.mp hlo).1]

theorem closed_reaches : IsClosed R.reaches := by
  let T := fun x => 4 * ‖R.pos x‖ + 2
  have hT : Continuous T := (continuous_const.mul R.coord.norm).add continuous_const
  let F := fun p : P × Set.Icc (0:ℝ) 1 => R.pos (R.Φ ((p.2:ℝ) * T p.1) p.1)
  have hf : Continuous F := R.coord.comp (R.flow.comp
    (((continuous_subtype_val.comp continuous_snd).mul (hT.comp continuous_fst)).prodMk
      continuous_fst))
  have he : R.reaches = Prod.fst '' {p | ‖F p‖ ≤ 1/2} := by
    ext x
    have hp : 0 < T x := by unfold T; positivity
    constructor
    · rintro ⟨t,ht,hit⟩
      have hh : t / T x ≤ 1 := (div_le_one hp).mpr (R.time_bound x ht hit)
      refine ⟨(x,⟨t / T x,div_nonneg ht hp.le,hh⟩),?_,rfl⟩
      change ‖R.pos (R.Φ (t / T x * T x) x)‖ ≤ 1/2
      rwa [div_mul_cancel₀ _ hp.ne']
    · rintro ⟨⟨x,r⟩,hh,rfl⟩
      exact ⟨r.val * T x,mul_nonneg r.property.1 hp.le,hh⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_le hf.norm continuous_const)

theorem strict_sign (x : P) (hx : x ∈ R.reaches)
    (lo : 2 ≤ ‖R.pos x‖) (hi : ‖R.pos x‖ ≤ 4) :
    inner ℝ (R.pos x) (R.mom x) < -(1/20) := by
  obtain ⟨t,ht,hit⟩ := hx
  have h := incoming (R.dz x) (R.dp x) (fun u => R.escape (R.Φ u x))
    (fun u => R.speed (R.Φ u x)) (by simpa only [R.id] using hi)
      (by simpa only [R.id] using lo) ht hit
  simpa only [R.id] using h

theorem earlier (x : P) {t : ℝ} (ht : 0 ≤ t) (hx : R.Φ t x ∈ R.reaches) :
    x ∈ R.reaches := by
  obtain ⟨s,hs,h⟩ := hx
  rw [R.group] at h
  exact ⟨t+s, add_nonneg ht hs,h⟩

theorem after_exit (x : P) (hx : ‖R.pos x‖ ≤ 4) : R.Φ 19 x ∉ R.reaches := by
  rintro ⟨s,hs,h⟩
  rw [R.group] at h
  have ht := R.time_bound x (by linarith : (0:ℝ) ≤ 19 + s) h
  linarith

theorem primitive_zero (s : P → ℂ) (hs : ∀ x ∉ R.reaches, s x = 0)
    {x : P} (hx : x ∉ R.reaches) : primitive R.Φ 19 s x = 0 := by
  have e : EqOn (fun t => s (R.Φ t x)) (fun _ => 0) (uIcc (0:ℝ) 19) := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 19)] at ht
    exact hs _ (fun h => hx (R.earlier x ht.1 h))
  unfold primitive
  rw [intervalIntegral.integral_congr e]
  simp

/-- Re-index the correction of order n by j<n, so the differential
operator has order index n-j. -/
def source (q : P → ℂ) (D : ℕ → (P → ℂ) → P → ℂ) : ℕ → P → ℂ
  | 0 => q
  | n+1 => fun x => -∑ j : Fin (n+1),
      D (n+1-j.val) (primitive R.Φ 19 (source q D j.val)) x
termination_by n => n

variable (q : P → ℂ) (D : ℕ → (P → ℂ) → P → ℂ)
  (hq : ∀ x, 1/2 < ‖R.pos x‖ → q x = 0)
  (localD : ∀ n f x, (∀ᶠ y in 𝓝 x, f y = 0) → D n f x = 0)
include hq localD

theorem source_zero (m : ℕ) : ∀ x ∉ R.reaches, R.source q D m x = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hx
    cases m with
    | zero =>
      rw [source]
      apply hq
      by_contra! he
      exact hx ⟨0,le_rfl,by simpa only [R.id] using he⟩
    | succ m =>
      rw [source]
      apply neg_eq_zero.mpr
      apply Finset.sum_eq_zero
      intro j _
      apply localD
      filter_upwards [R.closed_reaches.isOpen_compl.mem_nhds hx] with y hy
      exact R.primitive_zero _ (ih j.val j.isLt) hy

theorem transport (m : ℕ) (x : P) (hx : ‖R.pos x‖ ≤ 4)
    (cont : Continuous (fun t => R.source q D m (R.Φ t x))) :
    HasDerivAt (fun u => primitive R.Φ 19 (R.source q D m) (R.Φ u x))
      (R.source q D m x) 0 := by
  have h := flow_deriv R.Φ 19 (R.source q D m) x (R.id x) (fun t u => R.group t u x) cont
  rw [R.source_zero q D hq localD m _ (R.after_exit x hx), sub_zero] at h
  exact h

theorem cancel (n : ℕ) (x : P) (hx : ‖R.pos x‖ ≤ 4)
    (cont : Continuous (fun t => R.source q D (n+1) (R.Φ t x))) :
    deriv (fun u => primitive R.Φ 19 (R.source q D (n+1)) (R.Φ u x)) 0 +
      (∑ j : Fin (n+1), D (n+1-j.val) (primitive R.Φ 19 (R.source q D j.val)) x) = 0 := by
  rw [(R.transport q D hq localD _ x hx cont).deriv, source, neg_add_cancel]

theorem annulus (m : ℕ) (x : P) (lo : 2 ≤ ‖R.pos x‖) (hi : ‖R.pos x‖ ≤ 3)
    (h : primitive R.Φ 19 (R.source q D m) x ≠ 0) :
    inner ℝ (R.pos x) (R.mom x) < -(1/20) := by
  apply R.strict_sign x _ lo (by linarith)
  by_contra hn
  exact h (R.primitive_zero _ (R.source_zero q D hq localD m) hn)

#print axioms time_bound
#print axioms closed_reaches
#print axioms strict_sign
#print axioms earlier
#print axioms after_exit
#print axioms primitive_zero
#print axioms source_zero
#print axioms transport
#print axioms cancel
#print axioms annulus
end Rays
end Helmholtz.Instability.P1Transport

