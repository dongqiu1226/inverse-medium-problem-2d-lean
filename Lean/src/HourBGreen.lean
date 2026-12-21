import HourBModal

/-! Lemmas 5.1 and 5.7. Only one cutoff budget is chosen for the family.
The measurement estimate applies at all positive frequencies above one,
even if the interior optical expansion is available only at large k. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Paper.Stationary Helmholtz.Data
open Helmholtz.Optimality.AngularParity.Disk.Wide (CutAt pointSourcesE observed starValue
  all_cuts trace_integrable disk_columns modal_transfer)
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Radial (Profile)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple.ContinuousBand (endpoints)
open Helmholtz.Simple.PhaseLift.Single (nearObservation sigSq measureCost)
open Helmholtz.Simple.OpticalComparison (period)
open MeasureTheory Set Filter
open scoped Real
set_option maxHeartbeats 1800000

variable {s : Survey} {o : Observation} {a b : Medium} {S : Set Medium} {F : Forward}
  {k A B C D E : ℝ} {H : Profile} {v : VolumeSettings s}

theorem row_absorb {P : Probe} {M : ℝ} (hp : BoundedProbe P M) (ha : rowCost s M ≤ A) :
    Columns.rowBudget (perimeter s) P A := by
  have hm := (norm_nonneg _).trans (hp.2 0 0)
  have h := mul_nonneg (Real.sqrt_nonneg ((perimeter s).real univ)) hm
  exact fun x ↦ (row_of_sup hp x).trans (pow_le_pow_left₀ h ha 2)

def greenPrice (v : VolumeSettings s) (B C D E : ℝ) :=
  max (B+v.error) (max (rowCost s v.cap) (max (rowCost s (2*jetCost s.A))
    (max (rowCost s (C*v.cap)) (D+E))))

theorem green_from_modal (hk : 1 ≤ k) (ha : a ∈ S) (hb : b ∈ S) (hv : s.Valid S)
    (hs : pointSourcesE H s o S k) (h₁ : v.At o a k) (h₂ : v.At o b k)
    (hB : 0 < B) (hc : 0 ≤ C) (hA : greenPrice v B C D E ≤ A)
    {R : Helmholtz.Optimality.AngularParity.Disk.Wide.WholeMap} (hr : CutAt H a k C R)
    (hop : Columns.op (interior 1) (perimeter s) (bulk s o a k) (B*Real.sqrt (k⁻¹)))
    {t : ℝ} (ht : 0 ≤ t)
    (hstar : starValue s o a b k ≤ (D+E)*
      (k⁻¹*Real.sqrt (k⁻¹)*t+(k⁻¹)^3*energyError a b)) :
    GreenBounds s o a b k t A := by
  letI := observation_disk_finite 1
  letI : IsFiniteMeasure (perimeter s) := observation_edge_finite _
  have hk' := zero_lt_one.trans_le hk
  have hE := v.error_nonneg
  have hX : 0 ≤ energyError a b := norm_nonneg _
  obtain ⟨hBE,h₃,h₄,h₅,h₆⟩ : B + v.error ≤ A ∧ rowCost s v.cap ≤ A ∧
      rowCost s (2*jetCost s.A) ≤ A ∧ rowCost s (C*v.cap) ≤ A ∧ D+E ≤ A := by
    obtain ⟨h₁',hr⟩ := max_le_iff.mp hA
    obtain ⟨h₂',hr⟩ := max_le_iff.mp hr
    obtain ⟨h₃',hr⟩ := max_le_iff.mp hr
    exact ⟨h₁',h₂',h₃',max_le_iff.mp hr⟩
  obtain ⟨hP,hPE⟩ := volume_data hk (hv.jets a ha) h₁
  obtain ⟨hQ,_⟩ := volume_data hk (hv.jets b hb) h₂
  have hW : BoundedProbe (corrected s a k) (2*jetCost s.A) :=
    (hv.jets a ha).field_bound hk false
  have hf : Columns.finite (bulk s o a k) := ⟨_,hP⟩
  have hg := Columns.recover_op hk hf (show Columns.finite (corrected s a k) from ⟨_,hW⟩)
    hB.le hE hop hPE
  have hd := difference_hs hk' hc hs.sources ha hb hr.small hr.norm hf hQ
  have hb' : B ≤ A := le_trans (le_add_of_nonneg_right hE) hBE
  have he : v.error ≤ A := le_trans (le_add_of_nonneg_left hB.le) hBE
  exact ⟨hf,⟨_,hQ⟩,
    Columns.op.grow (by positivity) hop (mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg _)),
    Columns.op.grow (by positivity) hg (mul_le_mul_of_nonneg_right hBE (Real.sqrt_nonneg _)),
    row_absorb hP h₃,row_absorb hW h₄,
    hd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₅ hX) (by positivity)),
    hPE.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (by positivity)) (Real.sqrt_nonneg _)),
    hstar.trans (mul_le_mul_of_nonneg_right h₆ (by positivity))⟩

def nearBound (s : Survey) (o : Observation) (F : Forward)
    (a b : Medium) (k D E : ℝ) :=
  let U := nearObservation o.green a s.b k
  let V := nearObservation o.green b s.b k
  Integrable (sigSq (U-V)) (endpoints (period s.b)) ∧
  measureCost (period s.b) U V ≤ (D*mismatch F a b k + E/k*energyError a b)^2

theorem physical_green (c : ClassicalFacts H) (hJ : BesselNormalization H)
    (g : Geometry S) (hf : ForwardProblem S F) (hv : s.Valid S) (v : VolumeSettings s) :
    ∃ D E L : ℝ, 0 < D ∧ 0 < E ∧ ∀ (o : Observation) (k : ℝ), 1 ≤ k →
      pointSourcesE H s o S k → ∀ a ∈ S, ∀ b ∈ S,
        nearBound s o F a b k D E ∧ (v.At o a k → v.At o b k →
          ∀ A : ℝ, L ≤ A → GreenBounds s o a b k (mismatch F a b k) A) := by
  obtain ⟨M,C,hm,hc,hu⟩ := all_cuts c g
  obtain ⟨B,hB,hcol⟩ := disk_columns (S:=S) c hJ s hm hc
  obtain ⟨D,E,hD,hE,hmodal⟩ := modal_transfer c hJ s hf hm hc
  refine ⟨D,E,greenPrice v B C D E,hD,hE,?_⟩
  intro o k hk hs a ha b hb
  obtain ⟨hn,hd,h₁⟩ := hu a ha
  obtain ⟨ht,hd',h₂⟩ := hu b hb
  obtain ⟨R,hr⟩ := h₁ k hk
  obtain ⟨T,hq⟩ := h₂ k hk
  have hP := hcol k hk o hs a ha hn R hr
  obtain ⟨hu',hstar⟩ := hmodal k hk o hs a ha b hb hn ht hd hd' R T hr hq
  have hm' : 0 ≤ mismatch F a b k := norm_nonneg _
  refine ⟨⟨trace_integrable c hm hk hs ha hb hn ht hr hq,?_⟩,
    fun h₃ h₄ A hA => green_from_modal hk ha hb hv hs h₃ h₄ hB hc hA hr hP hm' hstar⟩
  have h₅ : 0 ≤ observed s o a b k := integral_nonneg (fun _ ↦ sq_nonneg _)
  exact (Real.sq_sqrt h₅).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu' 2)

#print axioms green_from_modal
#print axioms physical_green
end Helmholtz.Simple.Upper
end
