import HourBMatched

/-! Restrict the actual stitched parametrix to the two observation
angles. On the transition strip the unsmoothed free approximation is
common. Smoothing leaves a real secondary coefficient, supported with
the same cutoff. No equality of the two smoothed secondary fields is
required. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Set Filter MeasureTheory Metric
open scoped Real ContDiff Topology
open Helmholtz.Data (Medium Plane)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Radial (Profile zero_measurable)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift
open Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalWKB (rayWeight rayCorrection)
open Helmholtz.P1S5Flow.Perturb (rayAmplitudeE)
set_option maxHeartbeats 2800000

variable {s : Survey} {d : Transport} {a : Settings s} {o : Observation} {n : Medium}
  {p : ℝ → Beam} {χ : ScalarField} {η : ℝ → ScalarField} {v : VolumeSettings s}
  {H : Profile} {k : ℝ}

def radE (s : Survey) (z : Pair) := ‖pole s z.1 - pole s z.2‖

structure BoundaryRaysE (s : Survey) (o : Observation) (n : Medium) (p : ℝ → Beam) : Prop where
  sign : 0 ≤ o.B
  base : Measurable (fun z : Pair => (p z.2).a (pole s z.1))
  correction : Measurable (fun z : Pair => (p z.2).b (pole s z.1))
  rays : ∀ z ∈ separated s.b o.ρ,
    (p z.2).φ (pole s z.1) = times s n z.1 z.2 ∧
    o.c ≤ (p z.2).a (pole s z.1) ∧ |(p z.2).b (pole s z.1)| ≤ o.B ∧
    rayAmplitudeE n (times s n z.1 z.2) ((p z.2).a (pole s z.1))

def commonE (s : Survey) (d : Transport) (η : ℝ → ScalarField) (H : Profile)
    (k : ℝ) : Signal := fun x y =>
  if 2*d.r ≤ radE s (x,y) then 0 else
    let w := freesource H (pole s y) k (pole s x)
    w + (η y (pole s x):ℂ)*(flatRay k (radE s (x,y))-w)

def baseE (s : Survey) (d : Transport) (p : ℝ → Beam) : Phase := fun x y =>
  if 2*d.r ≤ radE s (x,y) then (p y).a (pole s x) else 0

def secondaryE (s : Survey) (d : Transport) (p : ℝ → Beam) : Phase := fun x y =>
  if 2*d.r ≤ radE s (x,y) then (p y).b (pole s x) else 0

def smoothE (s : Survey) (d : Transport) (η : ℝ → ScalarField) (p : ℝ → Beam)
    (k : ℝ) : Phase := fun x y =>
  if 2*d.r ≤ radE s (x,y) then (p y).smoothed d k (pole s x)
  else η y (pole s x)*((p y).smoothed d k (pole s x)-(p y).b (pole s x))

theorem radE_cont (s : Survey) : Continuous (radE s) :=
  (((boundary_continuous s.b).comp continuous_fst).sub
    ((boundary_continuous s.b).comp continuous_snd)).norm

theorem radE_sep (hρ : o.ρ = 2*d.r) (z : Pair) :
    z ∈ separated s.b o.ρ ↔ 2*d.r ≤ radE s z := by
  change (o.ρ ≤ dist (pole s z.1) (pole s z.2)) ↔ _
  rw [hρ,dist_eq_norm] <;> rfl

theorem radE_free (c : ClassicalFacts H) (hk : 0 < k) (s : Survey) :
    Measurable (fun z : Pair => freesource H (pole s z.2) k (pole s z.1)) := by
  have hx : Measurable (fun _ : Pair => k) := measurable_const
  have hd := (zero_measurable c.relations).comp (hx.mul (radE_cont s).measurable)
  have he (z : Pair) : |k*radE s z| = k*radE s z :=
    abs_of_nonneg (mul_nonneg hk.le (norm_nonneg _))
  simp only [Function.comp_def,Pi.mul_apply,he] at hd
  exact measurable_const.mul hd

theorem commonE_meas (c : ClassicalFacts H) (hk : 0 < k) (d : Transport)
    (hη : Measurable (fun z : Pair => η z.2 (pole s z.1))) :
    Measurable (Function.uncurry (commonE s d η H k)) := by
  have hd := (radE_cont s).measurable
  have he : Measurable (fun z : Pair => flatRay k (radE s z)) := by
    unfold flatRay wkb Helmholtz.Simple.PhaseLift.wave flatPrincipal flatSecondary rayCorrection rayWeight
    fun_prop
  have hF := radE_free c hk s
  exact Measurable.ite (measurableSet_le measurable_const hd) measurable_const
    (hF.add ((Complex.continuous_ofReal.measurable.comp hη).mul (he.sub hF)))

theorem boundary_smoothE (hk : 0 < k) (ha : s.b < a.L) (hD : d.M ≤ v.D)
    (hχ : ReceiverCut χ a.L)
    (h : ∀ t, Gluing d (p t) n χ (η t) k (pole s t)) (z : Pair) :
    |smoothE s d η p k z.1 z.2 - secondaryE s d p z.1 z.2| ≤ v.D*(Real.sqrt k)⁻¹ := by
  let x := pole s z.1
  let y := pole s z.2
  have hc : χ x = 1 := hχ.inside _ ((pole_norm s z.1).trans_lt ha)
  have he (hd : d.r ≤ ‖x-y‖) :
      |(p z.2).smoothed d k x - (p z.2).b x| ≤ v.D*(Real.sqrt k)⁻¹ :=
    (((h z.2).equations x (by simp [hc]) hd).replacement hk).trans
      (mul_le_mul_of_nonneg_right hD (ε_pos hk).le)
  by_cases h₀ : 2*d.r ≤ radE s z
  · rw [smoothE,secondaryE,if_pos h₀,if_pos h₀]
    exact he ((show d.r ≤ 2*d.r by linarith [d.hr]).trans h₀)
  rw [smoothE,secondaryE,if_neg h₀,if_neg h₀,sub_zero,abs_mul]
  by_cases h₁ : d.r ≤ ‖x-y‖
  · have h₂ := ((h z.2).transition x h₁ (not_le.mp h₀).le).2.1
    exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans (he h₁)
  have hz := (h z.2).inner x (not_le.mp h₁)
  have hD' := v.hd
  rw [hz,abs_zero,zero_mul]
  positivity

theorem collarE_identity (k t a b c r : ℝ) (w : ℂ) :
    w + (r:ℂ)*(wkb k t a c - w) =
      w + (r:ℂ)*(wkb k t a b - w) + wkb k t 0 (r*(c-b)) := by
  unfold wkb
  push_cast
  ring

theorem trialE_value (ha : s.b < a.L) (hρ : o.ρ = 2*d.r)
    (hχ : ReceiverCut χ a.L)
    (h : ∀ t, Gluing d (p t) n χ (η t) k (pole s t))
    (hf : freeShort (boundaryPoint s.b) o.ρ (times s n))
    (hr : BoundaryRaysE s o n p) (H : Profile) (z : Pair) :
    trial s d (p z.2) χ (η z.2) H k z.2 (boundaryPoint s.b z.1) =
      commonE s d η H k z.1 z.2 + wkb k (times s n z.1 z.2)
        (baseE s d p z.1 z.2) (smoothE s d η p k z.1 z.2) := by
  let x := pole s z.1
  let y := pole s z.2
  have hc : χ x = 1 := hχ.inside _ ((pole_norm s z.1).trans_lt ha)
  change (χ x:ℂ)*stitched d (p z.2) (η z.2) H y k x = _
  rw [hc,Complex.ofReal_one,one_mul]
  by_cases h₀ : 2*d.r ≤ radE s z
  · rw [commonE,baseE,smoothE,if_pos h₀,if_pos h₀,if_pos h₀,zero_add,stitched]
    rw [patch_one _ _ ((h z.2).outer x h₀),Beam.field,ansatz]
    rw [(hr.rays z ((radE_sep (s:=s) hρ z).mpr h₀)).1]
  rw [commonE,baseE,smoothE,if_neg h₀,if_neg h₀,if_neg h₀]
  have hshort : times s n z.1 z.2 = radE s z := by
    have hd : dist (boundaryPoint s.b z.1) (boundaryPoint s.b z.2) = radE s z :=
      dist_eq_norm _ _
    exact (hf _ _ (by rw [hd,hρ]; linarith [d.hr])).trans hd
  by_cases h₁ : d.r ≤ radE s z
  · obtain ⟨hφ,ha',hb⟩ := ((h z.2).transition x h₁ (not_le.mp h₀).le).1.self_of_nhds
    rw [stitched,patch,cutWave,Beam.field,ansatz,hφ,ha',hshort]
    change freesource H y k x + (η z.2 x:ℂ)*(wkb k ‖x-y‖ (flatPrincipal ‖x-y‖)
        ((p z.2).smoothed d k x) - freesource H y k x) =
      freesource H y k x + (η z.2 x:ℂ)*(flatRay k ‖x-y‖-freesource H y k x) +
        wkb k ‖x-y‖ 0 (η z.2 x*((p z.2).smoothed d k x-(p z.2).b x))
    rw [hb,flatRay]
    exact collarE_identity _ _ _ _ _ _ _
  have hη := (h z.2).inner x (not_le.mp h₁)
  rw [stitched,patch_zero _ _ hη]
  change η z.2 (pole s z.1) = 0 at hη
  simp only [hη,Complex.ofReal_zero,zero_mul,wkb,zero_div,add_zero,mul_zero]
  <;> rfl

theorem trial_boundaryE (c : ClassicalFacts H) (hk : 0 < k) (ha : s.b < a.L)
    (hρ : o.ρ = 2*d.r) (hD : d.M ≤ v.D) (hχ : ReceiverCut χ a.L)
    (h : ∀ t, Gluing d (p t) n χ (η t) k (pole s t))
    (hf : freeShort (boundaryPoint s.b) o.ρ (times s n))
    (hm : Measurable (Function.uncurry (nearObservation o.green n s.b k)))
    (hη : Measurable (fun z : Pair => η z.2 (pole s z.1)))
    (hr : BoundaryRaysE s o n p) :
    BoundarySettingsE.At v o n k (commonE s d η H k)
      (fun t => trial s d (p t) χ (η t) H k t) := by
  have hsep := radE_sep (s:=s) hρ
  have hset : MeasurableSet {z : Pair | 2*d.r ≤ radE s z} :=
    measurableSet_le measurable_const (radE_cont s).measurable
  refine ⟨?_,hm.sub (commonE_meas c hk d hη),baseE s d p,secondaryE s d p,smoothE s d η p k,
    Measurable.ite hset hr.base measurable_const,Measurable.ite hset hr.correction measurable_const,
    ?_,?_,?_⟩
  · intro z hz
    rw [commonE,if_pos ((hsep z).mp hz)]
  · intro z hz
    rw [baseE,if_pos ((hsep z).mp hz)]
    exact ⟨(hr.rays z hz).2.1,(hr.rays z hz).2.2.2⟩
  · intro z hz
    rw [baseE,if_neg (mt (hsep z).mpr hz)]
  intro z
  refine ⟨?_,boundary_smoothE hk ha hD hχ h z,trialE_value ha hρ hχ h hf hr H z⟩
  by_cases hz : z ∈ separated s.b o.ρ
  · rw [secondaryE,if_pos ((hsep z).mp hz)]
    exact (hr.rays z hz).2.2.1
  rw [secondaryE,if_neg (mt (hsep z).mpr hz),abs_zero]
  exact hr.sign

end Helmholtz.Simple.Upper.Defect
end
