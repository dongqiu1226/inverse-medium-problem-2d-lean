import HourEIntegration
import HourDVolume
import CnPlanePair

/-! main.tex 438–440, 494–505, 2117–2123.
Use the single-medium volume representation for each sign. The first
resolvent replacement is paired with the contrast in L²; this yields
the same remainder as two replacements in the difference identity. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data
open Helmholtz.Acoustic Helmholtz.ScatteringPhysical
open Helmholtz.Direct.Cut (Space Resolvent)
open Helmholtz.Direct.Comparison (defect defect_continuous defect_unit incident_load InUnit
  plane_product OriginalMedium)
open Helmholtz.Direct.Acoustic (inc)
open Helmholtz.Paper.SmoothRows (cutResolvent agreesOn)
open Helmholtz.HourD (ClassicalFacts Geometry media original incident_eq solution_eq total_sub)
open Helmholtz.WaveWindow.Control (PointwiseSolvable)
open Helmholtz.P1ChordArea (Pair)
open scoped Real ContDiff
set_option maxHeartbeats 2400000

variable {H : Helmholtz.Radial.Profile} {S : Set Medium} {n : Medium} {k C : ℝ}
  {v : ℝ → Plane → ℂ} {R : Resolvent}

theorem uniformCutE (c : ClassicalFacts H) (g : Geometry S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ∈ S, ContDiff ℝ 1 n.n ∧
      ∀ k : ℝ, 1 ≤ k → ∃ R : Resolvent, cutResolvent R n.n k 7 7 ∧ ‖R‖ ≤ C/k := by
  obtain ⟨a,B,Z,ha,_,hS,hZ,hc⟩ := g
  have hr : ∀ n ∈ media S, OriginalMedium n := by
    rintro _ ⟨n,hn,rfl⟩
    exact original (hS n hn).1
  have hlo : ∀ n ∈ media S, ∀ x, a ≤ n x := by
    rintro _ ⟨n,hn,rfl⟩
    exact (hS n hn).2.1
  have hs : PointwiseSolvable 8 (Z ∪ {n | OriginalMedium n}) := by
    intro m hm
    rcases hm with hm|hm
    · obtain ⟨⟨hd,hl,hf⟩,_⟩ := hZ m hm
      exact c.solvable m hd (fun x => ha.trans_le (hl x)) hf
    change OriginalMedium m at hm
    exact c.solvable m hm.1 hm.2.1 (fun x hx => hm.2.2 x (by linarith))
  obtain ⟨T,_,_,hcut,hbound⟩ := Helmholtz.WFA2.common_cut c.nicholson c.relations c.green
    c.lippmann c.hankel c.integration c.unique ha (by norm_num : (7:ℝ)<8) hr hlo hZ hc hs
  obtain ⟨C,hC,hT⟩ := hbound 1 zero_lt_one
  refine ⟨C,hC,?_⟩
  intro n hn
  have hmem : n.n ∈ media S := ⟨n,hn,rfl⟩
  exact ⟨(hS n hn).1,fun k hk => ⟨T n.n k,hcut n.n hmem k (zero_lt_one.trans_le hk),
    hT n.n hmem k hk⟩⟩

theorem complexE_energy {α : Type*} [MeasurableSpace α] {μ : Measure α} (v : Lp ℂ 2 μ) :
    ‖v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem incidentE_abs (k d : ℝ) (x : Plane) : ‖incident k d x‖ = 1 := by
  simp [incident,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem incidentE_cont (k d : ℝ) : Continuous (incident k d) := by
  unfold incident
  fun_prop

def loadE (n : Medium) (k d : ℝ) (x : Plane) :=
  ((n.n x:ℂ)-1) * incident k d x

theorem loadE_unit (n : Medium) (k d : ℝ) : InUnit (loadE n k d) := by
  intro x hx
  simp [loadE,n.exterior x hx]

theorem loadE_mem (n : Medium) (k d : ℝ) : MemLp (loadE n k d) 2 volume :=
  (loadE_unit n k d).square (((Complex.continuous_ofReal.comp n.cont).sub
    continuous_const).mul (incidentE_cont k d))

def vectorE (n : Medium) (k d : ℝ) : Space :=
  (loadE_mem n k d).toLp _

theorem vectorE_ae (n : Medium) (k d : ℝ) :
    ∀ᵐ x : Plane, vectorE n k d x = loadE n k d x :=
  (loadE_mem n k d).coeFn_toLp

theorem vectorE_norm (n : Medium) (k d : ℝ) : ‖vectorE n k d‖ = ‖n.l2‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [complexE_energy,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vectorE_ae n k d,n.l2_ae] with x hx hy
  rw [hx,hy,real_inner_self_eq_norm_sq,loadE,norm_mul,incidentE_abs,mul_one,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real]

theorem scatteredE_cut (c : ClassicalFacts H) (hn : ContDiff ℝ 1 n.n) (hk : 0 < k)
    (hR : cutResolvent R n.n k 7 7) (hv : ∀ d, solution n k d (v d)) (d : ℝ) :
    agreesOn (v d) (R ((k:ℂ)^2 • vectorE n k d)) 7 := by
  have hw : Helmholtz.Direct.Acoustic.OutgoingSolution n.n k d (field k v d) :=
    solution_eq (hv d)
  have ha := incident_load c.lippmann c.green (original hn) hk hw
  rw [total_sub] at ha
  have hs : tsupport (defect n.n k (inc k d)) ⊆ Metric.closedBall (0:Plane) 7 := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! hh
    exact hx (defect_unit (original hn) k _ x (by linarith))
  apply hR _ _ _ (hv d).2.1.continuous hs _ ha.1 ha.2
  filter_upwards [Lp.coeFn_smul ((k:ℂ)^2) (vectorE n k d),vectorE_ae n k d] with x hx hy
  rw [hx,Pi.smul_apply,hy,loadE,smul_eq_mul,defect,incident_eq,mul_assoc]

def incidentMomentE (n : Medium) (k t d : ℝ) :=
  ∫ x : Plane, incident k (t+π) x * loadE n k d x

theorem singleE_remainder (c : ClassicalFacts H) (hn : ContDiff ℝ 1 n.n) (hk : 0 < k)
    (hc : 0 ≤ C) (hR : cutResolvent R n.n k 7 7) (hr : ‖R‖ ≤ C/k)
    (hv : ∀ d, solution n k d (v d)) (t d : ℝ) :
    ‖single k n v t d-incidentMomentE n k t d‖ ≤ C*k*‖n.l2‖^2 := by
  let w := R ((k:ℂ)^2 • vectorE n k d)
  have hw := scatteredE_cut c hn hk hR hv d
  have hbound : ‖w‖ ≤ C*k*‖n.l2‖ := by
    refine (R.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans_eq ?_)
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le,vectorE_norm]
    field_simp
  have hunit : InUnit (fun x => incident k (t+π) x * loadE n k d x) :=
    fun x hx => by simp only [loadE_unit n k d x hx,mul_zero]
  have hi := (incidentE_cont k (t+π)).mul (show Continuous (loadE n k d) from
    ((Complex.continuous_ofReal.comp n.cont).sub continuous_const).mul (incidentE_cont k d))
  have hj : Integrable (fun x => incident k (t+π) x * loadE n k d x) volume :=
    hi.integrable_of_hasCompactSupport hunit.compact
  have hsingle : InUnit (fun x => incident k (t+π) x * source k n v d x) :=
    fun x hx => by simp [source,n.exterior x hx]
  have hs := hsingle.lift (single_integrable hv t d)
  unfold single incidentMomentE
  erw [← hsingle.integral,← integral_sub hs hj]
  obtain ⟨hprod,hsize⟩ := plane_product (vectorE n k d) w
  refine (norm_integral_le_of_norm_le hprod ?_).trans (hsize.trans ?_)
  · filter_upwards [vectorE_ae n k d,hw] with x hx hy
    have he : incident k (t+π) x * source k n v d x -
        incident k (t+π) x * loadE n k d x =
        incident k (t+π) x * (((n.n x:ℂ)-1) * v d x) := by
      simp only [source,field,Pi.add_apply,loadE]
      ring
    rw [he,hx,loadE,norm_mul,norm_mul,norm_mul,incidentE_abs,incidentE_abs,one_mul,mul_one]
    by_cases h : ‖x‖ ≤ 7
    · exact le_of_eq (by rw [show w x = v d x from hy h])
    · simp [n.exterior x (by linarith)]
  · rw [vectorE_norm]
    exact (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_eq (by ring)

end Helmholtz.P1S5Flow.Perturb
end
