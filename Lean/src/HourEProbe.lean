import HourEAssembly
import InxCompress
import InxStar
import DiskPairing

/-! Main 1444–1456. Construct the common bilinear probe from a cutoff
resolvent. On incident plane waves identify its far measurement with
the chosen acoustic forward map, including the angular sign. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Real ComplexConjugate
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.AngularHS
open Helmholtz.Data (Medium Forward arcPair mismatch)
open Helmholtz.Acoustic (incident solution ForwardProblem coefficient_unique)
open Helmholtz.HourD (ClassicalFacts incident_eq physical_volume far_constant)
open Helmholtz.Paper.SmoothRows (cutResolvent)
open Helmholtz.P1S5Flow.Perturb (vectorE vectorE_ae loadE loadE_unit scatteredE_cut complexE_energy)
open Helmholtz.ScatteringPhysical (field antipodal single coeff)
set_option maxHeartbeats 2500000

def coreE (k : ℝ) (T : MapB) : Bulk →ₗ[ℂ] Bulk →L[ℂ] ℂ where
  toFun g := (k:ℂ)^2 • ((innerSL ℂ (barField g)).comp T)
  map_add' := by
    intro x y
    apply ContinuousLinearMap.ext
    intro w
    change (k:ℂ)^2 * inner ℂ (barField (x+y)) (T w) =
      (k:ℂ)^2 * inner ℂ (barField x) (T w) +
        (k:ℂ)^2 * inner ℂ (barField y) (T w)
    rw [bar_add,inner_add_left,mul_add]
  map_smul' := by
    intro c x
    apply ContinuousLinearMap.ext
    intro w
    change (k:ℂ)^2 * inner ℂ (barField (c • x)) (T w) =
      c * ((k:ℂ)^2 * inner ℂ (barField x) (T w))
    rw [bar_scale,inner_smul_left]
    simp
    <;> ring

theorem coreE_norm (k : ℝ) (T : MapB) (g : Bulk) :
    ‖coreE k T g‖ ≤ k^2 * ‖T‖ * ‖g‖ := by
  refine (coreE k T g).opNorm_le_bound (by positivity) ?_
  intro x
  change ‖(k:ℂ)^2 * inner ℂ (barField g) (T x)‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ k^2 * (‖barField g‖ * (‖T‖*‖x‖)) :=
      mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))) (sq_nonneg _)
    _ = _ := by rw [bar_norm]; ring

def responseE (k : ℝ) (T : MapB) : Response Bulk :=
  (coreE k T).mkContinuous (k^2 * ‖T‖) (coreE_norm k T)


variable {n : Medium} {k M B : ℝ} {R : WholeMap} {H : Profile}
  {S : Set Medium} {F : Forward}

def volumeE (hm : 0 ≤ M) (hn : MaterialBound M n.n) (k : ℝ) (R : WholeMap) :=
  responseE k ((multiply hm hn).comp (1+correction k (compress R) (multiply hm hn)))

theorem farE_measure (hm : 0 ≤ M) (hn : MaterialBound M n.n) (k : ℝ) (R : WholeMap) :
    far hm hn k (compress R) =
      measurement (volumeE (n:=n) hm hn k R) (outgoing unitDisk k) (incoming unitDisk k)
        (farPrefactor k) := by
  rw [far_represents] <;> rfl

theorem nearE_measure (hm : 0 ≤ M) (hn : MaterialBound M n.n) (H : Profile)
    (k B : ℝ) (R : WholeMap) {p : ℝ → Bulk}
    (hp : ∀ β, ∀ᵐ z ∂unitDisk, p β z = pointKernel H k B β z) (β α : ℝ) :
    near hm hn H k B (compress R) p β α = freeTrace H k B β α +
      measurement (volumeE (n:=n) hm hn k R) p p 1 β α := by
  rw [near_represents hm hn H k B (compress R) hp, measurement,one_mul] <;> rfl

theorem incomingE (k α : ℝ) :
    ∀ᵐ z ∂unitDisk, incoming unitDisk k α z = Helmholtz.Acoustic.incident k α z := by
  rw [incident_eq]
  exact incoming_value unitDisk k α

theorem extendedE (hm : 0 ≤ M) (hn : MaterialBound M n.n) (k α : ℝ) :
    extended (multiply hm hn (incoming unitDisk k α)) = vectorE n k α := by
  obtain ⟨ha,_,hA,_⟩ := density_spec hm hn
  apply Lp.ext
  filter_upwards [extended_value (multiply hm hn (incoming unitDisk k α)), vectorE_ae n k α,
    on_disk ha, on_disk (hA (incoming unitDisk k α)), on_disk (incomingE k α)]
    with z hz hv ht hw hi
  rw [hz,hv]
  by_cases hx : z ∈ ballOne
  · rw [indicator_of_mem hx,hw hx,ht hx,hi hx,material,loadE]
    push_cast
    <;> rfl
  · rw [indicator_of_notMem hx, loadE_unit n k α z (le_of_not_gt fun h => hx (inside.mpr h))]

theorem solveE (c : ClassicalFacts H) (hm : 0 ≤ M) (hn : MaterialBound M n.n)
    (hd : ContDiff ℝ 1 n.n) (hk : 0 < k) (hR : cutResolvent R n.n k 7 7)
    {v : ℝ → Plane → ℂ} (hv : ∀ d, solution n k d (v d)) (α : ℝ) :
    ∀ᵐ z ∂unitDisk,
      incidentSolve hm hn k (compress R) (incoming unitDisk k α) z = field k v α z := by
  let f := incoming unitDisk k α
  let g := multiply hm hn f
  have he : extended g = vectorE n k α := extendedE (n:=n) hm hn k α
  have hs : ∀ᵐ z ∂unitDisk, ‖z‖ ≤ 7 →
      ((k:ℂ)^2 • R (vectorE n k α)) z = v α z := by
    have h := scatteredE_cut c hd hk hR hv α
    rw [map_smul] at h
    exact ae_restrict_of_ae h
  have hl : ∀ᵐ z ∂unitDisk, ((k:ℂ)^2 • R (vectorE n k α)) z =
      (k:ℂ)^2 • R (vectorE n k α) z := ae_restrict_of_ae
        (Lp.coeFn_smul ((k:ℂ)^2) (R (vectorE n k α)))
  filter_upwards [Lp.coeFn_add f ((k:ℂ)^2 • compress R g),
    Lp.coeFn_smul ((k:ℂ)^2) (compress R g),compress_value R g,incomingE k α,
    hs,hl,unit_ae] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change (f + (k:ℂ)^2 • compress R g) z = Helmholtz.Acoustic.incident k α z + v α z
  change f z = _ at h₄
  rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,he,h₄,← h₆,h₅ (by linarith)]

theorem outgoingE (k β : ℝ) (z : Plane) :
    turn (-k*projection β z) = Helmholtz.Acoustic.incident k (β+π) z := by
  rw [Helmholtz.Acoustic.incident,Helmholtz.ScatteringPhysical.antipodal,inner_neg_right,Helmholtz.HourD.projection_eq,turn]
  push_cast
  congr 1
  ring

theorem farE_ae (c : ClassicalFacts H) (h : ForwardProblem S F) (hs : n ∈ S)
    (hm : 0 ≤ M) (hn : MaterialBound M n.n)
    (hd : ContDiff ℝ 1 n.n) (hk : 0 < k) (hR : cutResolvent R n.n k 7 7) :
    ∀ᵐ z ∂arcPair, far hm hn k (compress R) z.1 z.2 = F n k z := by
  obtain ⟨v,hv,hp⟩ := h n hs k hk
  have hw := physical_volume c hd hk hv hp
  obtain ⟨P,hP,hp'⟩ := hp
  filter_upwards [hp'] with z hz
  have he : P z = coeff k * single k n v z.1 z.2 :=
    congrFun (coefficient_unique (hP z.2) (hw.far z.2)) z.1
  rw [← hz,he,far,← far_factor,far_constant hk,single]
  apply congrArg (fun a : ℂ => coeff k * a)
  refine integral_congr_ae ?_
  filter_upwards [solveE c hm hn hd hk hR hv z.2] with x hx
  rw [hx,outgoingE,Helmholtz.ScatteringPhysical.source,material,mul_assoc]
  push_cast
  <;> rfl

theorem arcE_eq : arcPair = angularArea := by
  rw [Helmholtz.Data.arcPair, Helmholtz.Data.angles, Measure.volume_eq_prod,
    ← Measure.prod_restrict, restrict_Ico_eq_restrict_Ioc] <;> rfl

theorem mismatchE_sq {u v : Medium} {f g : ℝ → ℝ → ℂ}
    (hu : ∀ᵐ z ∂arcPair, f z.1 z.2 = F u k z)
    (hv : ∀ᵐ z ∂arcPair, g z.1 z.2 = F v k z) :
    mismatch F u v k ^ 2 = arcError (pairData f g)^2 := by
  rw [mismatch,complexE_energy,arc_sq,areaEnergy,← arcE_eq]
  refine integral_congr_ae ?_
  filter_upwards [hu,hv,Lp.coeFn_sub (F u k) (F v k)] with z hz hw he
  simp only [he,Pi.sub_apply,pairData,Bool.false_eq_true,↓reduceIte,hz,hw]

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
