import WFB3FinishForward
import CnIncidentEquation

/-! A fixed physical map for the three measurement problems.
No arbitrary choice of representatives can affect the band errors.
Equality on positive frequencies suffices, even for the means. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open MeasureTheory Set Filter
open scoped ContDiff
open Helmholtz.Data Helmholtz.HourD Helmholtz.Acoustic
open Helmholtz.Direct.Comparison (incident_load)
open Helmholtz.WaveWindow.Control (homogeneous_difference)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
set_option maxHeartbeats 2000000

def differentiableMedia : Set Medium := {a | ContDiff ℝ 1 a.n}

variable {H : Radial.Profile} {F G : Forward} {a b : Medium}
  {S U : Set Medium} {K δ k θ : ℝ}

theorem fixed_unique (c : ClassicalFacts H) (ha : a ∈ differentiableMedia) (hk : 0 < k)
    {u v : Plane → ℂ} (hu : solution a k θ u) (hv : solution a k θ v) : u = v := by
  have h := incident_load c.lippmann c.green (original (n:=a) ha) hk (solution_eq hu)
  have h' := incident_load c.lippmann c.green (original (n:=a) ha) hk (solution_eq hv)
  rw [← incident_eq,add_sub_cancel_left] at h h'
  apply sub_eq_zero.mp
  exact c.unique a.n ha a.pos (fun x hx => a.exterior x (by linarith)) k hk (u-v)
    (hu.2.1.continuous.sub hv.2.1.continuous)
    (homogeneous_difference h.1 h'.1 (Filter.Eventually.of_forall (fun _ => rfl)))
    (h.2.sub h'.2)

def Agrees (S : Set Medium) (F G : Forward) :=
  ∀ a ∈ S, ∀ k : ℝ, 0 < k → F a k = G a k

theorem one_map (d : FixedIncident) (ex : ExteriorExpansion) (c : ClassicalFacts H) :
    ∃ F : Forward, ForwardProblem differentiableMedia F ∧ ∀ S ⊆ differentiableMedia,
      ∀ G : Forward, ForwardProblem S G → Agrees S F G := by
  obtain ⟨T,h⟩ := regular_map (U:=differentiableMedia) d ex c (fun _ ha => ha)
  refine ⟨T,h,?_⟩
  intro S hs G g
  exact forward_unique (F:=T) (fun n hn => h n (hs hn)) g
    (fun _ hn _ hk _ _ _ => fixed_unique c (hs hn) hk)

theorem Agrees.error (h : Agrees S F G) (ha : a ∈ S) (hb : b ∈ S) (hk : 0 < k) :
    mismatch F a b k = mismatch G a b k := by
  rw [mismatch,mismatch,h _ ha _ hk,h _ hb _ hk]

theorem Agrees.average (h : Agrees S F G) (ha : a ∈ S) (hb : b ∈ S) (hK : 0 < K) :
    Data.mean (mismatch F a b) K = Data.mean (mismatch G a b) K := by
  unfold Data.mean
  apply congrArg (2/K * ·)
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  exact h.error ha hb ((half_pos hK).trans_le ht.1)

theorem modulus_eq {test other : Medium → Medium → Prop}
    (h : ∀ a ∈ S, ∀ b ∈ S, test a b ↔ other a b) (J : Medium → Medium → ℝ) :
    Data.modulus S J test = Data.modulus S J other := by
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨a,ha,b,hb,ht,hz⟩
    exact ⟨a,ha,b,hb,(h a ha b hb).mp ht,hz⟩
  rintro ⟨a,ha,b,hb,ht,hz⟩
  exact ⟨a,ha,b,hb,(h a ha b hb).mpr ht,hz⟩

theorem Agrees.omega (h : Agrees S F G) {I : Set ℝ} (hi : I ⊆ Ioi 0)
    (J : Medium → Medium → ℝ) (δ : ℝ) :
    Data.omega S F J I δ = Data.omega S G J I δ := by
  refine modulus_eq (test:=onSet F I δ) (other:=onSet G I δ) ?_ _
  intro a ha b hb
  exact forall_congr' fun k => forall_congr' fun hk => by rw [h.error ha hb (hi hk)]

theorem Agrees.mean_modulus (h : Agrees S F G) (hK : 0 < K)
    (J : Medium → Medium → ℝ) (δ : ℝ) :
    Data.modulus S J (onMean F K δ) = Data.modulus S J (onMean G K δ) := by
  refine modulus_eq ?_ _
  intro a ha b hb
  rw [onMean,onMean,h.average ha hb hK]

theorem regular_inclusion {l : ℕ} {β M : ℝ} (hl : 1 ≤ l)
    (h : S ⊆ regular l β M) : S ⊆ differentiableMedia := by
  intro a ha
  change ContDiff ℝ 1 a.n
  apply (Smoothing.native (h ha)).of_le
  exact_mod_cast hl

#print axioms one_map
#print axioms Agrees.omega
#print axioms Agrees.mean_modulus
end Helmholtz.Simple.Diff.Regularization
end
