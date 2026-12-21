import HourDSynthesis
import CnPhysicalRows

/-!
Regularized coefficients have no measured far-field datum. Construct
their total fields from the outgoing cut operator and its volume identity.
The field is global and continuous after testing with any angular L²
vector. No assumption on a physical forward map for these coefficients
is needed.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology ComplexConjugate
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.WaveWindow.Control
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Paper.SmoothRows (anglesOf evalRow RowFamily Total totalSolution planeWaves
  rawForced agreesOn)
namespace Helmholtz.HourD

variable {k S a : ℝ} {R G P : Resolvent} {H : Profile} {n : Medium} {W V : Synthesis}

theorem total_volume (hd : DiskUnique) (hr : Canonical R n k S)
    (hg : Canonical G 1 k S) (hp : Contrast n 1 P) (hv : TotalCorrection R (strength k P) V W)
    (g : CircleL2) : V g = W g + G (strength k P (V g)) := by
  have he := exchange_resolvent hd hr hg hp zero_lt_one unit_eligible (strength k P (W g))
  rw [hv g, map_add (strength k P),← he]

theorem total_global (hf : FreeGreen H) (hd : DiskUnique)
    (hk : 0 < k) (hS : 3/2 < S) (hr : Canonical R n k S)
    (hg : Canonical G 1 k S) (hp : Contrast n 1 P) (hw : FreeSynthesis W k S)
    (hv : TotalCorrection R (strength k P) V W)
    {U : Total} (hu : ∀ g x, synthesisValue U g x = planeWaves k g x +
      freeField H k (ballSource S (strength k P (V g))) x) :
    CutTotal V U S := by
  intro g
  have he := total_volume hd hr hg hp hv g
  let f := strength k P (V g)
  have hsum : ∀ᵐ x : Plane, V g x = W g x + G f x := by
    rw [show V g = W g + G f from he]
    exact Lp.coeFn_add _ _
  filter_upwards [hsum,hw g,free_representation hd hf hg hk hS f] with x hx hy hz
  rw [hx,hy,hz]
  by_cases h : x ∈ ball S
  · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h,hu]
  simp [h]

theorem total_equation (hf : FreeGreen H) (hk : 0 < k) (hS : 3/2 < S) (hn : Eligible a n)
    (hp : Contrast n 1 P) {U : Total} (hv : CutTotal V U S)
    (hu : ∀ g x, synthesisValue U g x = planeWaves k g x +
      freeField H k (ballSource S (strength k P (V g))) x) :
    totalSolution n k U := by
  intro g
  let f := strength k P (V g)
  let w := freeField H k (ballSource S f)
  have hresp := free_outgoing hf hk hS f
  have he : synthesisValue U g = planeWaves k g + w := funext (hu g)
  have hdiff : synthesisValue U g - planeWaves k g = w := by rw [he,add_sub_cancel_left]
  have hsrc : ballSource S f =ᵐ[volume] defect n k (synthesisValue U g) := by
    filter_upwards [contrast_action hp k (V g),hv g] with x hx hy
    change (ball S).indicator (fun y => strength k P (V g) y) x = _
    by_cases hb : x ∈ ball S
    · rw [indicator_of_mem hb] at hy ⊢
      simp only [hx,hy,defect,Pi.one_apply,Complex.ofReal_one]
    have ho := hn.2.2 x (hS.trans_le (le_of_not_gt (mt mem_ball.mpr hb)))
    simp [hb,defect,ho]
  have hraw : rawForced k 1 (synthesisValue U g - planeWaves k g)
      (defect n k (synthesisValue U g)) := by
    rw [hdiff]
    intro φ hφ hs
    apply zeroTest.change (hresp.weak φ hφ hs)
    filter_upwards [hsrc] with x hx
    rw [hx]
  refine ⟨?_,equation_scale hk (add_incident hraw (herglotz _ hk g).2),?_⟩
  · rw [he]
    exact (herglotz _ hk g).1.add hresp.continuousU
  rw [hdiff]
  exact hresp.outgoing

theorem realized_total (c : ClassicalFacts H) (hk : 0 < k) (hS : 3/2 < S) (hn : Eligible a n)
    (hr : Canonical R n k S) :
    ∃ (V : Synthesis) (U : Total) (r : RowFamily),
      totalSolution n k U ∧ (∀ x, anglesOf U r x) ∧ CutTotal V U S := by
  obtain ⟨E,hE⟩ := plane_evaluation k
  obtain ⟨T,hT⟩ := green_evaluation c.nicholson c.relations (show 0 < S by linarith) hk
  obtain ⟨W,hw⟩ := free_synthesis hk S
  obtain ⟨P,hp⟩ := WFA2.contrast_exists hn.1.continuous hn.2.2 (by norm_num)
  obtain ⟨G,hg⟩ := canonical_free c.nicholson c.relations c.green hk hS
  let V := W + R.comp ((strength k P).comp W)
  have hv : TotalCorrection R (strength k P) V W := fun _ => rfl
  let D (x : Plane) := E x + (T x).comp ((strength k P).comp V)
  obtain ⟨U,r,hr',hu⟩ := represent_rows D
  have he (g : CircleL2) (x : Plane) : synthesisValue U g x = planeWaves k g x +
      freeField H k (ballSource S (strength k P (V g))) x := by
    rw [hu,(show D x g = E x g + T x (strength k P (V g)) by rfl),(hE x g).1,hT]
  have hc := total_global c.green (disk_unique c.unique) hk hS hr hg hp hw hv he
  exact ⟨V,U,r,total_equation c.green hk hS hn hp hc he,hr',hc⟩

theorem cut_agrees {U : Total} (h : CutTotal V U S) {L : ℝ} (hl : L < S) (g : CircleL2) :
    agreesOn (synthesisValue U g) (V g) L := by
  filter_upwards [h g] with x hx hy
  exact hx.trans (indicator_of_mem (mem_ball.mpr (hy.trans_lt hl)) _)

#print axioms total_equation
#print axioms realized_total
end Helmholtz.HourD
end
