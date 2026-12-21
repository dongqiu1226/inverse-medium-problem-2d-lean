import NextB2Jet

/-! Pointwise lifts of periodic endpoint jets and the true spatial
density for a derivative row. The local changes of lift in either
boundary coordinate do not affect any term. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput)
open MeasureTheory Filter Set Metric
open scoped Real
set_option maxHeartbeats 2200000

variable {s : Survey} {a : Medium} {w : Phase} {k : Coefficients} {A L : ℝ}

private theorem deriv_periodic {f : ℝ → ℝ} (h : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro x
  rw [← deriv_comp_add_const f L x, show (fun t => f (t + L)) = f from funext h]

theorem part_period (h : periodic2 w L) (i : PartE) : periodic2 (i.op w) L := by
  cases i
  · exact h
  · refine ⟨fun y => deriv_periodic (h.1 y),?_⟩
    intro x y
    have he : (fun u => w u (y+L)) = (fun u => w u y) := funext fun u => h.2 u y
    change deriv (fun u => w u (y+L)) x = deriv (fun u => w u y) x
    rw [he]
  refine ⟨?_,fun x => deriv_periodic (h.2 x)⟩
  intro y x
  have he : w (x+L) = w x := funext fun z => h.1 z x
  change deriv (w (x+L)) y = deriv (w x) y
  rw [he]

theorem wrap (hl : 0 < L) (x : ℝ) : ∃ t ∈ Icc 0 L, ∃ m : ℤ, x = t + m • L := by
  let m : ℤ := ⌊x/L⌋
  have h₁ : (m:ℝ) ≤ x/L := Int.floor_le _
  have h₂ : x/L < (m:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨x-(m:ℝ)*L,⟨sub_nonneg.mpr ((le_div_iff₀ hl).mp h₁),
    by linarith [(div_lt_iff₀ hl).mp h₂]⟩,m,?_⟩
  rw [zsmul_eq_mul]
  ring

theorem periodic_bound (hl : 0 < L) (hw : Joint w) (ht : periodic2 w L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, |w x y| ≤ M := by
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a:=0) (b:=L)).prod
    (isCompact_Icc (a:=0) (b:=L))).exists_bound_of_continuousOn hw.continuousOn
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro x y
  obtain ⟨u,hu,m,rfl⟩ := wrap hl x
  obtain ⟨v,hv,n,rfl⟩ := wrap hl y
  have h₁ := (ht.1 (v+n • L)).zsmul m u
  have h₂ := (ht.2 u).zsmul n v
  exact (congrArg abs (h₁.trans h₂)).trans_le
    ((hB (u,v) ⟨hu,hv⟩).trans (le_abs_self _))

theorem jets_bound (hl : 0 < L) (hw : firstRegular w) (ht : periodic2 w L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : PartE, ∀ x y, |i.op w x y| ≤ M := by
  obtain ⟨X,hx,Hx⟩ := periodic_bound hl hw.1 ht
  obtain ⟨Y,hy,Hy⟩ := periodic_bound hl hw.2.1 (part_period ht .left)
  obtain ⟨Z,hz,Hz⟩ := periodic_bound hl hw.2.2.1 (part_period ht .right)
  refine ⟨X+Y+Z,by positivity,?_⟩
  intro i x y
  cases i
  · exact (Hx x y).trans (by linarith)
  · exact (Hy x y).trans (by linarith)
  exact (Hz x y).trans (by linarith)

def density (s : Survey) (e : EndpointE s A) (k : Coefficients) (w : Phase)
    (j : Fin 2) (q : EndsE) (x : Plane) :=
  cut s x*jetPairE w (e.pt q) (fun i => k j i q x)

def row (s : Survey) (a : Medium) (e : EndpointE s A) (k : Coefficients)
    (w : Phase) (j : Fin 2) (x : Plane) (θ : ℝ) :=
  density s e k w j (s.entry a x θ) x

theorem density_meas (e : EndpointE s A) (hk : ∀ j i, Amplitude (k j i) L)
    (hw : firstRegular w) (j : Fin 2) :
    Measurable (Function.uncurry (density s e k w j)) := by
  have hp (i : PartE) := (hk j i).meas.mul
    ((joint_part hw i).measurable.comp (e.pt_meas.comp measurable_fst))
  exact ((cut_smooth s).continuous.measurable.comp measurable_snd).mul
    (((hp .value).add (hp .left)).add (hp .right))

theorem row_meas (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (e : EndpointE s A)
    (hk : ∀ j i, Amplitude (k j i) L) (hw : firstRegular w) (j : Fin 2) :
    Measurable (Function.uncurry (row s a e k w j)) :=
  (density_meas e hk hw j).comp (h.flow.phase.fst.prodMk measurable_fst)

theorem density_bound (e : EndpointE s A) (hk : ∀ j i, Amplitude (k j i) L)
    (hw : firstRegular w) (ht : periodic2 w (period s.b)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ j q x, |density s e k w j q x| ≤ N := by
  obtain ⟨M,hm,hb⟩ := jets_bound (survey_periodE s) hw ht
  let D := ∫ z, envelope3 L z
  have hd : 0 ≤ D := integral_nonneg (envelope3_nonneg (hk 0 .value).budget)
  refine ⟨D*M+D*M+D*M,by positivity,?_⟩
  intro j q x
  have hp (i : PartE) : |k j i q x * i.op w (e.pt q).1 (e.pt q).2| ≤ D*M := by
    rw [abs_mul]
    exact mul_le_mul ((hk j i).size q x) (hb i _ _) (abs_nonneg _) hd
  rw [density,abs_mul,abs_of_nonneg (cut_nonneg _ _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _)).trans ?_
  unfold jetPairE
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hp .value) (hp .left))) (hp .right))

theorem part_integrable (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (e : EndpointE s A)
    (hk : ∀ j i, Amplitude (k j i) L) (hw : firstRegular w)
    (ht : periodic2 w (period s.b)) (j : Fin 2) (i : PartE) (x : Plane) :
    Integrable (fun θ => k j i (s.entry a x θ) x *
      Function.uncurry (i.op w) (e.pt (s.entry a x θ))) circle := by
  have he : Measurable (s.entry a x) :=
    h.flow.phase.fst.comp (measurable_const.prodMk measurable_id)
  have hm := ((hk j i).meas.comp (he.prodMk (measurable_const (a:=x)))).mul
    ((joint_part hw i).measurable.comp (e.pt_meas.comp he))
  obtain ⟨M,hm',hb⟩ := jets_bound (survey_periodE s) hw ht
  refine (integrable_const ((∫ z, envelope3 L z)*M)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with θ
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul ((hk j i).size _ _) (hb i _ _) (abs_nonneg _)
    (integral_nonneg (envelope3_nonneg (hk j i).budget))

theorem jet_row (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (e : EndpointE s A)
    (hk : ∀ j i, Amplitude (k j i) L) (hw : firstRegular w)
    (ht : periodic2 w (period s.b)) (j : Fin 2) :
    ∀ᵐ x ∂volume, (jetField s a e k w j x).re = ∫ θ, row s a e k w j x θ ∂circle := by
  have hp (i : PartE) := synth_read h e (k j i) (joint_part hw i)
  filter_upwards [hp .value,hp .left,hp .right] with x hx hy hz
  have hi (i : PartE) := part_integrable h e hk hw ht j i x
  simp only [jetField,partField,synthC,Pi.add_apply,Complex.add_re,Complex.ofReal_re]
  rw [hx,hy,hz,← mul_add,← mul_add,← integral_add (hi .value) (hi .left),
    ← integral_add ((hi .value).fun_add (hi .left)) (hi .right),← integral_const_mul]
  rfl

end Helmholtz.Simple.Upper.HalfOrder
end
