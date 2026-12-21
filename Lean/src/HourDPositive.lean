import HourDEvaluation
import ScPositiveRows

/-!
The row selected by a physical cut is unique and jointly continuous.
We use two distinct facts. Uniqueness first identifies the global
tested solution with the volume construction. Norm continuity of the
two evaluation maps then gives strong continuity in the angular L²
space, including points outside the disk used for the resolvent.
-/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Real Topology ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control
open Helmholtz.Paper.SmoothRows (Total totalSolution anglesOf planeWaves)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (positiveRows angle_value)
namespace Helmholtz.HourD

variable {H : Profile} {G : Set Medium} {D : Operators} {n : Medium} {S k a : ℝ}

theorem total_unique (hu : HomogeneousUnique) (ha : 0 < a)
    (he : Eligible a n) (hk : 0 < k) {U V : Total}
    (hU : totalSolution n k U) (hV : totalSolution n k V) (g : CircleL2) :
    synthesisValue U g = synthesisValue V g := by
  apply sub_eq_zero.mp
  apply hu n he.1 (fun x => ha.trans_le (he.2.1 x)) he.2.2 k hk _
    ((hU g).1.sub (hV g).1)
  · exact homogeneous_difference (zero_forcing hk (hU g).2.1)
      (zero_forcing hk (hV g).2.1) EventuallyEq.rfl
  have ht := (hU g).2.2.sub (hV g).2.2
  rwa [sub_sub_sub_cancel_right] at ht

theorem volume_evaluation (c : ClassicalFacts H) (ha : 0 < a) (hS : 3/2 < S)
    (hp : PhysicalCuts D G S) (hn : n ∈ G) (he : Eligible a n) (hk : 0 < k)
    {W : Synthesis} (hw : FreeSynthesis W k S)
    {P : Resolvent} (hP : Contrast n 1 P) (g : CircleL2) (x : Plane) :
    synthesisValue (D.U n k) g x = planeWaves k g x + freeImage H S k (P (D.V n k g)) x := by
  obtain ⟨E,hE⟩ := plane_evaluation k
  obtain ⟨T,hT⟩ := green_evaluation c.nicholson c.relations (show 0 < S by linarith) hk
  obtain ⟨J,hJ⟩ := canonical_free c.nicholson c.relations c.green hk hS
  let Z (x : Plane) := E x + (T x).comp ((strength k P).comp (D.V n k))
  obtain ⟨U,r,_,hu⟩ := represent_rows Z
  have heq (v : CircleL2) (y : Plane) : synthesisValue U v y = planeWaves k v y +
      freeField H k (ballSource S (strength k P (D.V n k v))) y := by
    rw [hu,show Z y v = E y v + T y (strength k P (D.V n k v)) by rfl,(hE y v).1,hT]
  have hR := hp.inverse n hn k hk
  have hV := scattered_formula (disk_unique c.unique) herglotz hk hS ha he
    (hp.total n hn k hk) hw (hp.cut n hn k hk) hP hR
  have hc := total_global c.green (disk_unique c.unique) hk hS hR hJ hP hw hV heq
  have hsol := total_equation c.green hk hS he hP hc heq
  rw [total_unique c.unique ha he hk (hp.total n hn k hk) hsol g,heq,free_image_eq,
    ← hT,← hT,strength,ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul]

theorem positive_rows (c : ClassicalFacts H) (ha : 0 < a) (hS : 3/2 < S)
    (hp : PhysicalCuts D G S) (hn : n ∈ G) (he : Eligible a n) :
    positiveRows (D.r n) := by
  obtain ⟨P,hP⟩ := WFA2.contrast_exists he.1.continuous he.2.2 (by norm_num)
  have hsol : PointwiseSolvable S {1} := solvable_family c zero_lt_one hS
    (by rintro m hm; rw [mem_singleton_iff] at hm; subst m; exact unit_eligible)
  obtain ⟨J,hJ⟩ := free_cut c.nicholson c.relations c.green (disk_unique c.unique) hS hsol
  obtain ⟨W,hw,hcw⟩ := free_family S
  obtain ⟨E,hce,hE⟩ := incident_functionals
  obtain ⟨T,hct,hT⟩ := green_functionals c (show 0 < S by linarith)
  have hv (k) (hk : 0 < k) :
      D.V n k = W k + (D.R n k).comp ((strength k P).comp (W k)) := by
    apply ContinuousLinearMap.ext
    exact scattered_formula (disk_unique c.unique) herglotz hk hS ha he
      (hp.total n hn k hk) (hw k hk) (hp.cut n hn k hk) hP (hp.inverse n hn k hk)
  have hcv (k) (hk : 0 < k) : ContinuousAt (D.V n) k := by
    have hr := WFA2.canonical_continuous (disk_unique c.unique) ha he hJ hP
      (hp.inverse n hn) hk
    have hstr : ContinuousAt (fun t => strength t P) k :=
      (Complex.continuous_ofReal.pow 2).continuousAt.smul continuousAt_const
    unfold ContinuousAt
    rw [hv k hk]
    apply ((hcw _ hk).add (hr.clm_comp (hstr.clm_comp (hcw _ hk)))).tendsto.congr'
    filter_upwards [Ioi_mem_nhds hk] with s hs
    exact (hv s hs).symm
  let Z (q : Plane × ℝ) := E q + (T q).comp (P.comp (D.V n q.2))
  let b := ((2*π:ℝ):ℂ)
  have hr (q : Plane × ℝ) (hq : 0 < q.2) :
      D.r n q.2 q.1 = (toDual ℂ CircleL2).symm (b • Z q) := by
    apply (toDual ℂ CircleL2).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply ContinuousLinearMap.ext
    intro g
    change inner ℂ (D.r n q.2 q.1) g = b*(E q g + T q (P (D.V n q.2 g)))
    rw [angle_value (hp.angular n hn _ hq _),volume_evaluation c ha hS hp hn he hq
      (hw _ hq) hP,hE,hT q hq]
  intro q hq
  have hc : ContinuousAt Z q := hce.continuousAt.add ((hct q hq).clm_comp
    (continuousAt_const.clm_comp ((hcv _ hq).comp continuousAt_snd)))
  unfold ContinuousAt
  simp only [hr q hq]
  apply ((toDual ℂ CircleL2).symm.continuous.continuousAt.comp
    ((continuousAt_const (y := b)).smul hc)).tendsto.congr'
  filter_upwards [continuousAt_snd.eventually (Ioi_mem_nhds hq)] with z hz
  exact (hr z hz).symm

#print axioms total_unique
#print axioms volume_evaluation
#print axioms positive_rows
end Helmholtz.HourD
end
