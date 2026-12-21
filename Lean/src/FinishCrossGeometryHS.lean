import FinishCrossSharpArcs
import Helmholtz.P1Raw
import WFA2Period
import HourBColumns
import InxKernelHS

/-!
Class C, main.tex 1721–1729, 1852–1864. Reconcile the kernel formula
for Z with the operator convention used in Lemma 5.1. The contrast is
only in L², so multiplication by v alone need not define an operator
on all of disk L². The composite P_c* v P_c is defined on every
boundary vector and is Hilbert–Schmidt.
-/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open Helmholtz.Interfaces (negativeHalf)
open Helmholtz.Simple.PhaseLift (edgeMeasure)
open Helmholtz.AngularHS
open Helmholtz.Instability.FirstBorn.Kernels (complex_pair)
open Helmholtz.Simple.Upper.Columns (bounded_L2 energy_id energy_repr)
open MeasureTheory Set Filter Metric
open scoped ContDiff Real ComplexConjugate Topology
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

abbrev ArcSpace (ν : Edge) := Lp ℂ 2 ν
abbrev ArcOperator (ν : Edge) := ArcSpace ν →L[ℂ] ArcSpace ν

section Kernel
variable {ν : Edge} [IsFiniteMeasure ν] {K : PairY → ℂ} {A : ℝ}

omit [IsFiniteMeasure ν] in
theorem kernel_columns_lower (T : ArcOperator ν) (h : FiniteHS T)
    {ι : Type} (b : HilbertBasis ι ℂ (ArcSpace ν)) {E : ℝ}
    (hs : HasSum (fun i => ‖T (b i)‖^2) E) : E ≤ hsNorm T ^ 2 := by
  classical
  apply le_of_tendsto hs
  apply Eventually.of_forall
  intro u
  let e := (Fintype.equivFin ↥u).symm
  let w := fun j => b (e j).val
  have hw : UnitFamily w := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [w,inner_self_eq_norm_sq_to_K,b.orthonormal.1]
    rw [if_neg hij]
    exact b.orthonormal.inner_eq_zero (fun he => hij (e.injective (Subtype.ext he)))
  refine le_trans (le_of_eq ?_) (column_bound h hw)
  symm
  unfold columnMass
  refine Finset.sum_bij (fun i _ => (e i).val) (fun i _ => (e i).property)
    (fun _ _ _ _ h => e.injective (Subtype.ext h)) ?_ (fun _ _ => rfl)
  intro i hi
  exact ⟨e.symm ⟨i,hi⟩,Finset.mem_univ _,by simp⟩

/-- Arclength is used in both variables. Equality with the finite-family
definition follows from Bessel in one direction and Parseval in the other. -/
theorem bounded_arc_kernel (ν : Edge) [IsFiniteMeasure ν] (hm : Measurable K)
    (hb : ∀ p, ‖K p‖ ≤ A) :
    ∃ T : ArcOperator ν, FiniteHS T ∧
      hsNorm T = Real.sqrt (∫ p, ‖K p‖^2 ∂ν.prod ν) ∧
      ∀ f : ArcSpace ν, ∀ᵐ s ∂ν, T f s = ∫ t, f t * K (s,t) ∂ν := by
  classical
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hK : MemLp K 2 (ν.prod ν) := bounded_L2 hm hb
  have hi := hK.norm.integrable_sq
  let E := ∫ p, ‖K p‖^2 ∂ν.prod ν
  have hE : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  have hr (s : ℝ) : MemLp (fun t => conj (K (s,t))) 2 ν :=
    bounded_L2 (conj_meas (hm.comp (measurable_const.prodMk measurable_id)))
      (fun t => by rw [Complex.norm_conj]; exact hb _)
  let r := fun s => (hr s).toLp _
  have row (s : ℝ) (f : ArcSpace ν) :
      inner ℂ (r s) f = ∫ t, f t * K (s,t) ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hr s).coeFn_toLp] with t ht
    change r s t = conj (K (s,t)) at ht
    rw [complex_pair,ht,starRingEnd_self_apply,mul_comm]
  have hrow (s : ℝ) : ‖r s‖^2 = ∫ t, ‖K (s,t)‖^2 ∂ν := by
    simpa only [r,Complex.norm_conj] using energy_repr (hr s)
  have hrInt : Integrable (fun s => ‖r s‖^2) ν := by
    simp_rw [hrow]
    exact hi.integral_prod_left
  have hmass : E = ∫ s, ‖r s‖^2 ∂ν := by
    simp_rw [hrow]
    exact integral_prod _ hi
  let a := fun (f : ArcSpace ν) (s : ℝ) => inner ℂ (r s) f
  have ha (f : ArcSpace ν) : Measurable (a f) := by
    unfold a
    simp_rw [row]
    have h := (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).mul hm)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hle (f : ArcSpace ν) (s : ℝ) : ‖a f s‖^2 ≤ ‖r s‖^2 * ‖f‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
  have hu (f : ArcSpace ν) : MemLp (a f) 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm (ha f).aestronglyMeasurable).mpr
    refine (hrInt.mul_const (‖f‖^2)).mono'
      ((ha f).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hle f s
  let U := fun f => (hu f).toLp _
  have val (f : ArcSpace ν) : ∀ᵐ s ∂ν, U f s = inner ℂ (r s) f := (hu f).coeFn_toLp
  let L : ArcSpace ν →ₗ[ℂ] ArcSpace ν :=
    { toFun := U
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [val (f+g),val f,val g,Lp.coeFn_add (U f) (U g)] with s hx hy hz hw
        rw [hw,Pi.add_apply,hx,hy,hz,inner_add_right]
      map_smul' := by
        intro c f
        change U (c • f) = c • U f
        apply Lp.ext
        filter_upwards [val (c • f),val f,Lp.coeFn_smul c (U f)] with s hx hy hz
        rw [hz,Pi.smul_apply,hx,hy,smul_eq_mul,inner_smul_right] }
  have hL (f : ArcSpace ν) : ‖L f‖ ≤ Real.sqrt E * ‖f‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    change ‖(hu f).toLp _‖^2 ≤ _
    rw [energy_repr,mul_pow,Real.sq_sqrt hE,hmass,← integral_mul_const]
    exact integral_mono (hu f).norm.integrable_sq (hrInt.mul_const _) (hle f)
  let T := L.mkContinuous _ hL
  have ht (f : ArcSpace ν) : ∀ᵐ s ∂ν, T f s = ∫ t, f t * K (s,t) ∂ν :=
    (val f).mono (fun s hs => hs.trans (row s f))
  have hf : FiniteHS T ∧ hsNorm T ≤ Real.sqrt E := by
    apply bound_of_columns
    intro n e he
    have hi' (i : Fin n) : Integrable (fun s => ‖T (e i) s‖^2) ν :=
      (Lp.memLp _).norm.integrable_sq
    have hpoint : ∀ᵐ s ∂ν, ∀ i, T (e i) s = inner ℂ (r s) (e i) :=
      ae_all_iff.mpr (fun i => val (e i))
    rw [columnMass]
    simp_rw [energy_id]
    rw [hmass,← integral_finsetSum _ (fun i _ => hi' i)]
    refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hi' i)) hrInt ?_
    filter_upwards [hpoint] with s hs
    simp_rw [hs]
    exact bessel_right he (r s)
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (ArcSpace ν)
  letI := Helmholtz.WFA2.countable_coordinates b
  have hs : HasSum (fun i => ‖T (b i)‖^2) E :=
    Helmholtz.P1Raw.kernel_mass K hK b (fun i => T (b i)) (fun i => ht (b i))
  refine ⟨T,hf.1,le_antisymm hf.2 ?_,ht⟩
  exact (Real.sqrt_le_sqrt (kernel_columns_lower T hf.1 b hs)).trans_eq
    (Real.sqrt_sq (hs_nonneg T))

end Kernel

def productAction (μ : Space) (ν : Edge) (P : Probe) (v : Scalar)
    (f : ArcSpace ν) (s : ℝ) :=
  ∫ x, conj (P x s)*(v x : ℂ)*(∫ t, P x t*f t ∂ν) ∂μ

/-- Fubini with a product L¹ majorant, valid even when v is unbounded. -/
theorem response_action {P : Probe} {A : ℝ} {μ : Space} {ν : Edge}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {v : Scalar}
    (hp : BoundedProbe P A) (hv : Test μ v) (f : ArcSpace ν) (s : ℝ) :
    (∫ t, f t * response μ P v (s,t) ∂ν) = productAction μ ν P v f s := by
  let H := fun (t : ℝ) (x : Plane) => f t * columnProduct P v (s,t) x
  have hm : Measurable (Function.uncurry H) :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul
      (hp.column hv measurable_snd measurable_const measurable_fst)
  have hf := (Lp.memLp f).integrable (by norm_num)
  have hi : Integrable (Function.uncurry H) (ν.prod μ) := by
    refine (hf.norm.mul_prod (hv.2.abs.mul_const (A^2))).mono' hm.aestronglyMeasurable ?_
    filter_upwards with p
    change ‖f p.1 * columnProduct P v (s,p.1) p.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (column_estimate hp v _ _) (norm_nonneg _)
  calc
    _ = ∫ t, ∫ x, H t x ∂μ ∂ν := by simp only [H,response,integral_const_mul]
    _ = ∫ x, ∫ t, H t x ∂ν ∂μ := integral_integral_swap hi
    _ = _ := by
      unfold productAction
      apply integral_congr_ae
      filter_upwards with x
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      unfold H columnProduct
      ring

abbrev edgeOf (s : Survey) := edgeMeasure (arclength s.b)

def IsSandwich (s : Survey) (n : Medium) (k : ℝ) (v : DiskContrast)
    (T : ArcOperator (edgeOf s)) :=
  FiniteHS T ∧ ∀ f : ArcSpace (edgeOf s), ∀ᵐ t ∂edgeOf s,
    T f t = productAction diskLebesgue (edgeOf s) ((s.model n).field s.D k false) v f t

variable {s : Survey} {S : Set Medium} {n : Medium} {k : ℝ}

theorem disk_observation_hs (h : s.Valid S) (hn : n ∈ S) (hk : 1 ≤ k) (v : DiskContrast) :
    ∃ T : ArcOperator (edgeOf s), IsSandwich s n k v T ∧
      diskObservation s n k v = Real.sqrt k * hsNorm T := by
  letI : IsFiniteMeasure (edgeOf s) := observation_edge_finite _
  letI : IsFiniteMeasure diskLebesgue := observation_disk_finite 1
  have hv : Test diskLebesgue v :=
    ⟨(Lp.stronglyMeasurable v).measurable,(Lp.memLp v).integrable (by norm_num)⟩
  have hp := (h.jets n hn).field_bound hk false
  obtain ⟨T,ht,he,ha⟩ := bounded_arc_kernel (edgeOf s)
    (response_meas hp hv) (response_bound hp hv)
  refine ⟨T,⟨ht,fun f => (ha f).mono fun t h => h.trans (response_action hp hv f t)⟩,?_⟩
  rw [he] <;> rfl

def HilbertSchmidtEstimate (s : Survey) (S : Set Medium) :=
    ∃ D : ℝ, 0 < D ∧ ∀ n ∈ S, ∀ k : ℝ, 1 ≤ k → ∀ v : DiskContrast,
      ∃ T : ArcOperator (edgeOf s), IsSandwich s n k v T ∧
        negativeHalf (diskExtension v) ≤ D*(Real.sqrt k*hsNorm T+k^(-(1/2:ℝ))*‖v‖) ∧
        (MemLp (fun x => v x) ⊤ diskLebesgue →
          ∀ g : Scalar, ContDiff ℝ ∞ g → tsupport g ⊆ ball (0:Plane) s.D →
            |∫ x : Plane, (∫ z : Plane, (2/s.j n x z)*v z ∂diskLebesgue)*g x| ≤
              D*(Real.sqrt k*hsNorm T)*Real.sqrt (testRiesz g)+D*k⁻¹*
                (eLpNorm (fun z => v z) ⊤ diskLebesgue).toReal*(∫ x, |g x|))

theorem lemma_5_7_hilbert_schmidt (h : s.Valid S) : HilbertSchmidtEstimate s S := by
  obtain ⟨D,hD,hd⟩ := (lemma_5_7 h).disk
  refine ⟨D,hD,?_⟩
  intro n hn k hk v
  obtain ⟨T,hT,he⟩ := disk_observation_hs h hn hk v
  refine ⟨T,hT,?_⟩
  rw [← he]
  exact hd n hn k hk v

#print axioms kernel_columns_lower
#print axioms bounded_arc_kernel
#print axioms response_action
#print axioms disk_observation_hs
#print axioms lemma_5_7_hilbert_schmidt
end Helmholtz.Simple.Upper.Uniform
end
