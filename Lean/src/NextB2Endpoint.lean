import NextB1Angular
import NextB2Back

/-! Endpoint change on the entire incoming cylinder. Only values
on the closed square enter the bound. Extending the Jacobian by
zero removes dependence on a choice of lift outside that square. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Rigidity (Traces circulation)
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open MeasureTheory Filter Set
set_option maxHeartbeats 1600000

variable {s : Survey} {a : Medium} {U ρ : Traces} {A B : ℝ}

def makeEndpoint (h : LapChart s.b a U) (r : LapRate s.b a ρ)
    (hb : ∀ z ∈ boxK s.b, ρ z.1 z.2 ≤ A^2) : EndpointE s A where
  pt := endpoint s.b U
  jac := (boxK s.b).indicator (Function.uncurry ρ)
  pt_meas := h.measurable
  jac_meas := r.incoming.1.measurable.indicator (compact_box _).measurableSet
  range := (ae_window s.b).mono (fun _ hx => endpoint_mem h hx)
  size z := by
    by_cases hz : z ∈ boxK s.b
    · rw [indicator_of_mem hz]
      exact ⟨r.incoming.2.1 _ _,hb z hz⟩
    rw [indicator_of_notMem hz]
    exact ⟨le_rfl,sq_nonneg _⟩
  law f hf := by
    rw [h.continuous_change r hf]
    apply integral_congr_ae
    unfold boundaryMeasure
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with z hz
    rw [indicator_of_mem (show z ∈ boxK s.b from
      ⟨Ico_subset_Icc_self hz.1,Ico_subset_Icc_self hz.2⟩)]
    rfl

theorem endpoint_exists (h : LapChart s.b a U) (r : LapRate s.b a ρ) :
    ∃ A : ℝ, 0 < A ∧ ∃ e : EndpointE s A, e.pt = endpoint s.b U := by
  obtain ⟨M,hM⟩ := (compact_box s.b).exists_bound_of_continuousOn r.incoming.1.continuousOn
  have hb (z : EndsE) (hz : z ∈ boxK s.b) : ρ z.1 z.2 ≤ (1+|M|)^2 := by
    have h₀ : ρ z.1 z.2 ≤ M := (le_abs_self _).trans (hM z hz)
    nlinarith [le_abs_self M,abs_nonneg M,sq_nonneg |M|]
  exact ⟨1+|M|,by positivity,makeEndpoint h r hb,rfl⟩

def raiseEndpoint (e : EndpointE s A) (ha : 0 ≤ A) (hab : A ≤ B) : EndpointE s B where
  pt := e.pt
  jac := e.jac
  pt_meas := e.pt_meas
  jac_meas := e.jac_meas
  range := e.range
  size z := ⟨(e.size z).1,(e.size z).2.trans (pow_le_pow_left₀ ha hab _)⟩
  law := e.law

theorem raise_read (e : EndpointE s A) (ha : 0 ≤ A) (hab : A ≤ B)
    {w : Phase} (hw : Joint w) :
    (raiseEndpoint e ha hab).read w = e.read w := by
  apply Lp.ext
  filter_upwards [(raiseEndpoint e ha hab).values hw,e.values hw] with q hx hy
  exact hx.trans hy.symm

theorem chord_grow {γ : ℝ → Plane} {T : ℝ} (h : ChordE γ T A) (hab : A ≤ B) :
    ChordE γ T B :=
  ⟨h.pos,h.cont,fun _ ht _ hu => (h.chord _ ht _ hu).trans
    (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩

end Helmholtz.Simple.Upper.HalfOrder
end
