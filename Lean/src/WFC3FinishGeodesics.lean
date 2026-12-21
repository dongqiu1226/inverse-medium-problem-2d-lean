import FinishADirect
import HourDEscape
import HourCommon
import WFC3FinishWitness

/-! Class C, main.tex 298–322 and 337–347. Read the embedding assertion
on the metric velocity bundle of Lemma 2.1. Its Hamiltonian is |P|²/n
so the physical optical momentum is 2P. Derive escape from arbitrary
closed balls, uniformly even with respect to the entry time. -/
noncomputable section
namespace Helmholtz.Main.OpticalAudit
open Set Filter
open scoped ContDiff Topology
open Helmholtz.Data (Medium Plane)
open Helmholtz.HourD (CoreOptics raw_sobolev ray_bound ray_monotone)
open Helmholtz.Concentration.Virial (solves energy energy_conserved)
open Helmholtz.Concentration.Shortening.Rounding.Coarse
  (MetricClass MetricFlow geodesic lift level lift_level)
open Helmholtz.Instability.Strip (UnitRay)
open Helmholtz.Instability.Strip.Band (critical_prior)
open Helmholtz.Critical (small rays)
open Helmholtz.Critical.WFC0 (actual)
set_option maxHeartbeats 1800000

variable {ε : ℝ} {u : Medium} {Z : ℝ → Plane × Plane}

def UnitSpeed (u : Medium) (Z : ℝ → Plane × Plane) :=
  ∀ t, u.n (Z t).1 * ‖(Z t).2‖^2 = 1

theorem conservation (hd : Differentiable ℝ u.n) (hz : geodesic u.n Z)
    (h₀ : u.n (Z 0).1 * ‖(Z 0).2‖^2 = 1) : UnitSpeed u Z := by
  have sol := hz.to_actual u.pos hd
  intro t
  have h := energy_conserved hd u.pos sol 0 t
  change level u.n (lift u.n (Z t)) = level u.n (lift u.n (Z 0)) at h
  rw [lift_level u.pos,lift_level u.pos,h₀] at h
  linarith

theorem physical_ray (hs : small actual ε u) (hz : geodesic u.n Z)
    (he : UnitSpeed u Z) : UnitRay u (fun t => (Z t).1) := by
  let x := fun t => (Z t).1
  let P := fun t => (lift u.n (Z t)).2
  have sol : solves u.n x P :=
    hz.to_actual u.pos (hs.1.differentiable (by simp))
  have normP (t) : ‖P t‖^2 = u.n (x t) / 4 := by
    have eq := lift_level u.pos (Z t)
    rw [he t] at eq
    change ‖P t‖^2 / u.n (x t) = 1/4 at eq
    have hp := u.pos (x t)
    linarith [(div_eq_iff hp.ne').mp eq]
  choose q hq qp using fun t => (sol t).2
  refine ⟨fun t => (2:ℝ) • P t,fun t => (2:ℝ) • q t,?_,?_,?_,?_,?_⟩
  · intro t
    have hx := hs.2.2.1 (x t)
    exact ⟨(one_le_inv₀ (u.pos _)).mpr hx.2.1,
      (inv_le_iff_one_le_mul₀ (u.pos (x t))).mpr (by linarith [hx.1])⟩
  · intro t
    change ‖(2:ℝ) • P t‖ ^ 2 = u.n (x t)
    rw [norm_smul,mul_pow,normP]
    norm_num
    <;> ring
  · intro t
    change HasDerivAt x ((u.n (x t))⁻¹ • ((2:ℝ) • P t)) t
    rw [smul_smul,mul_comm,← div_eq_mul_inv]
    exact (sol t).1
  · intro t
    exact (hq t).const_smul (2:ℝ)
  intro t y
  change inner ℝ y ((2:ℝ) • q t) = ((u.n (x t))⁻¹/2)*fderiv ℝ u.n (x t) y
  rw [real_inner_smul_right,qp,normP]
  have hp := u.pos (x t)
  field_simp
  <;> ring

/-- A return to a ball at two arbitrary times has bounded duration.
Only the radial inequality and the upper bound by one enter the constant. -/
theorem visit_bound (hs : small actual ε u) (hz : geodesic u.n Z) (he : UnitSpeed u Z)
    {R t s : ℝ} (ht : ‖(Z t).1‖ ≤ R) (hv : ‖(Z s).1‖ ≤ R) :
    |t-s| ≤ 8*R := by
  have upper : ∀ x, u.n x ≤ 1 := fun x => (hs.2.2.1 x).2.1
  have mono := ray_monotone (hs.1.of_le (by norm_num)) hz he
    (fun x => (hs.2.2.1 x).2.2) one_pos upper
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp (ray_bound one_pos upper he t ht)
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp (ray_bound one_pos upper he s hv)
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mono h]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [mono h]

/-- Initial data, not merely pre-existing curves, are quantified. -/
structure Geometric (u : Medium) : Prop where
  flow : MetricFlow u.n
  unit : ∀ x v : Plane, u.n x * ‖v‖^2 = 1 →
    ∃! Z : ℝ → Plane × Plane, Z 0 = (x,v) ∧ geodesic u.n Z ∧ UnitSpeed u Z
  embedding : ∀ Z, geodesic u.n Z → UnitSpeed u Z →
    Topology.IsEmbedding (fun t => (Z t).1)
  escape : ∀ R : ℝ, ∀ Z, geodesic u.n Z → UnitSpeed u Z →
    ∀ s t : ℝ, ‖(Z s).1‖ ≤ R → 8*R < |t-s| → R < ‖(Z t).1‖

theorem geometry (o : CoreOptics) (hs : small actual ε u) (hr : rays actual 5 u) :
    Geometric u := by
  have hm : MetricClass u.n ε :=
    Or.inr ⟨u.cont,raw_sobolev (critical_prior hs)⟩
  have hf := (SectionTwo.flow o (by norm_num : (0:ℝ) < 1/2)
    (fun x => (hs.2.2.1 x).1.le) (fun x => (hs.2.2.1 x).2.1)
    (fun x hx => u.exterior x hx.le) hm).1
  refine ⟨hf,?_,fun Z hz he => (hr _ (physical_ray hs hz he)).1,?_⟩
  · intro x v hx
    obtain ⟨Z,⟨hz,hg⟩,hu⟩ := hf.1 x v
    exact ⟨Z,⟨hz,hg,conservation (hs.1.differentiable (by simp)) hg
      (by rw [hz]; exact hx)⟩,fun Y hy => hu Y ⟨hy.1,hy.2.1⟩⟩
  intro R Z hz he s t h₁ h₂
  exact lt_of_not_ge fun h => h₂.not_ge (visit_bound hs hz he h h₁)

theorem compact_escape (K : Set Plane) (hk : IsCompact K) :
    ∃ T : ℝ, 0 < T ∧ ∀ ε : ℝ, ∀ u : Medium, small actual ε u →
      ∀ Z, geodesic u.n Z → UnitSpeed u Z →
      ∀ s t : ℝ, (Z s).1 ∈ K → T ≤ |t-s| → (Z t).1 ∉ K := by
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn (fun x : Plane => x) K from continuous_id.continuousOn)
  refine ⟨8*|R|+1,by positivity,?_⟩
  intro ε u hs Z hz he s t h₁ h₂ h₃
  have h := visit_bound hs hz he (t:=t) (s:=s) (R:=R) (hR _ h₃) (hR _ h₁)
  linarith [le_abs_self R]

#print axioms conservation
#print axioms physical_ray
#print axioms visit_bound
#print axioms geometry
#print axioms compact_escape
end Helmholtz.Main.OpticalAudit
end
