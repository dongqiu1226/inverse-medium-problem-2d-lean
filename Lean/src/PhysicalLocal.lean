import BandsMain
import LaplaceCore
import DiskScale
import PeanoGlobal
import FinishAPropagation
import NextD1Motion







/-! The standard product and adjoint estimates of ordinary left quantization.
There are no media, samples or coefficient tables in BinaryTaylor. The
zeroth adjoint estimate implies the finite-seminorm bound at every scale.
All jet and support assertions in Products are proved from the formulas. -/
noncomputable section
open Filter Set Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open scoped ContDiff InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {Q : Quantizer} {d j k N n : ℕ} {F G : Symbol} {B C ε : ℝ}

def rawAxes (x : Bool) : List (Fin 2) → Symbol → Symbol
  | [], f => f
  | i::s, f => fun y => fderiv ℝ (rawAxes x s f) y (direction (x,i))

def rawProduct (r : ℕ) (f g : Symbol) : Symbol :=
  scale r • ∑ t : Fin r → Fin 2,
    rawAxes false (List.ofFn t) f * rawAxes true (List.ofFn t) g

def rawAdjoint (r : ℕ) (f : Symbol) : Symbol :=
  scale r • ∑ t : Fin r → Fin 2,
    rawAxes true (List.ofFn t) (rawAxes false (List.ofFn t) (Complex.conjLIE ∘ f))

/-- Ordinary left product and adjoint. The ordered lists of coordinate
derivatives replace multi-indices, with scale r = (-i)^r/r!. For fixed n
one can take the maximum over the n+1 product bounds. -/
def BinaryTaylor (Q : Quantizer) (d : ℕ) :=
  ∀ n : ℕ, ∀ B > (0:ℝ), ∃ D > (0:ℝ), ∀ ε, InRange ε →
  (∀ r ≤ n, ∀ f g : Symbol, Seminorm (d+r+8) B f → Seminorm (d+r+8) B g →
    ‖Q ε f * Q ε g - poly ε (fun k => Q ε (rawProduct k f g)) r‖ ≤ D*ε^r) ∧
  (∀ f : Symbol, Seminorm (d+2*n+8) B f →
    ‖(Q ε f)† - poly ε (fun k => Q ε (rawAdjoint k f)) n‖ ≤ D*ε^n)

theorem axes_eval (b : Bool) (s : List (Fin 2)) (f : Expr) (x : Sample) :
    axes b s f x = rawAxes b s (f x) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change (fun y => fderiv ℝ (axes b s f x) y (direction (b,i))) =
      fun y => fderiv ℝ (rawAxes b s (f x)) y (direction (b,i))
    rw [ih]

theorem raw_product_eq (r : ℕ) (f g : Expr) (x : Sample) :
    productCoefficient r f g x = rawProduct r (f x) (g x) := by
  simp only [productCoefficient,rawProduct,Pi.smul_apply,Finset.sum_apply,Pi.mul_apply,
    axes_eval]

theorem raw_adjoint_eq (side : Bool) (r : ℕ) (x : Sample) :
    adjointCoefficient side r x = rawAdjoint r (testSymbol side x) := by
  have hh : Complex.conjLIE ∘ testSymbol side x = testSymbol side x := by
    funext y
    simp [testSymbol,Complex.conjLIE_apply]
  simp only [adjointCoefficient,rawAdjoint,Pi.smul_apply,Finset.sum_apply,axes_eval,hh]

theorem BinaryTaylor.left (t : BinaryTaylor Q d) : LeftTaylor Q d := by
  intro n B hB
  obtain ⟨D,hD,h⟩ := t n B hB
  refine ⟨D,hD,?_⟩
  intro ε he
  constructor
  · intro r hr f g x hf hg
    simp only [raw_product_eq]
    exact (h ε he).1 r hr _ _ hf hg
  intro side x hf _
  simp only [raw_adjoint_eq]
  exact (h ε he).2 _ hf

theorem rawAxes_support (x : Bool) (s : List (Fin 2)) (f : Symbol) :
    tsupport (rawAxes x s f) ⊆ tsupport f := by
  induction s with
  | nil => exact Set.Subset.rfl
  | cons i s ih =>
    exact (tsupport_fderiv_apply_subset ℝ (direction (x,i))).trans ih

theorem rawAdjoint_zero (r : ℕ) {z : Pair} (hz : z ∉ tsupport F) :
    rawAdjoint r F z = 0 := by
  have hc : tsupport (Complex.conjLIE ∘ F) ⊆ tsupport F :=
    tsupport_comp_subset (g:=Complex.conjLIE) (map_zero _) _
  rw [rawAdjoint,Pi.smul_apply,Finset.sum_apply]
  rw [smul_eq_mul]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro t _
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hz (hc (rawAxes_support false (List.ofFn t) _
    (rawAxes_support true (List.ofFn t) _ h)))

theorem rawProduct_zero (r : ℕ) {z : Pair} (hz : z ∉ tsupport F ∩ tsupport G) :
    rawProduct r F G z = 0 := by
  rw [rawProduct,Pi.smul_apply,Finset.sum_apply]
  rw [smul_eq_mul]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro t _
  rw [Pi.mul_apply]
  by_cases hf : z ∈ tsupport F
  · apply mul_eq_zero_of_right
    exact image_eq_zero_of_notMem_tsupport (fun h => hz ⟨hf,rawAxes_support true (List.ofFn t) G h⟩)
  apply mul_eq_zero_of_left
  exact image_eq_zero_of_notMem_tsupport (fun h => hf (rawAxes_support false (List.ofFn t) F h))

theorem rawAxes_seminorm (x : Bool) (s : List (Fin 2))
    (hf : Seminorm j B F) (hj : N+s.length ≤ j) :
    Seminorm N B (rawAxes x s F) := by
  induction s generalizing N with
  | nil => exact lower_seminorm hf (by simpa using hj) le_rfl
  | cons i s ih =>
    rw [List.length_cons] at hj
    have h := ih (N:=N+1) (by omega)
    have hs := (contDiff_infty_iff_fderiv.mp h.smooth).2
    have hu : ‖direction (x,i)‖ = 1 := by
      cases x <;> simp [direction,axis,Prod.norm_def,PiLp.norm_single]
    refine ⟨hs.clm_apply contDiff_const,?_⟩
    intro k hk y
    refine (norm_iteratedFDeriv_clm_apply_const (c:=direction (x,i))
      (contDiff_infty.mp hs k).contDiffAt (n:=k) le_rfl).trans ?_
    rw [hu,one_mul,norm_iteratedFDeriv_fderiv]
    exact h.jets _ (by omega) y

theorem rawConj_seminorm (hf : Seminorm N B F) :
    Seminorm N B (Complex.conjLIE ∘ F) := by
  refine ⟨Complex.conjCLE.contDiff.comp hf.smooth,?_⟩
  intro k hk y
  rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
  exact hf.jets k hk y

theorem rawMul_seminorm (hf : Seminorm N B F) (hg : Seminorm N B G) (hB : 0 ≤ B) :
    Seminorm N (2^N*(B*B)) (F*G) := by
  refine ⟨hf.smooth.mul hg.smooth,?_⟩
  intro i hi y
  refine (norm_iteratedFDeriv_mul_le (contDiff_infty.mp hf.smooth i)
    (contDiff_infty.mp hg.smooth i) y (n:=i) le_rfl).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (i+1), (i.choose k:ℝ)*(B*B) := by
      apply Finset.sum_le_sum
      intro k hk
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hf.jets k (h.trans hi) y) (by positivity))
        (hg.jets (i-k) ((Nat.sub_le _ _).trans hi) y) (norm_nonneg _) (by positivity)).trans_eq
          (mul_assoc _ _ _)
    _ = (2:ℝ)^i*(B*B) := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)

theorem finite_seminorm {ι : Type*} (s : Finset ι) (u : ι → Symbol)
    (h : ∀ t, Seminorm N B (u t)) : Seminorm N ((s.card:ℝ)*B) (∑ t ∈ s, u t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    refine ⟨contDiff_const,?_⟩
    intro i _ y
    change ‖iteratedFDeriv ℝ i (fun _ : Pair => (0:ℂ)) y‖ ≤ 0
    by_cases hi : i = 0
    · simp [hi]
    rw [iteratedFDeriv_const_of_ne hi]
    simp
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht,Finset.card_insert_of_notMem ht,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm _ B]
    exact seminorm_add (h t) ih

def rawPrice (k : ℕ) (B : ℝ) : ℝ :=
  ‖scale k‖ * (((Finset.univ : Finset (Fin k → Fin 2)).card:ℝ)*B)

theorem rawPrice_nonneg (k : ℕ) (hB : 0 ≤ B) : 0 ≤ rawPrice k B := by
  unfold rawPrice
  positivity

theorem rawPrice_le (hB : 0 ≤ B) (hk : k < n) :
    rawPrice k B ≤ ∑ r ∈ Finset.range n, rawPrice r B :=
  Finset.single_le_sum (fun i _ => rawPrice_nonneg i hB) (Finset.mem_range.mpr hk)

theorem rawAdjoint_seminorm (hf : Seminorm j B F) (hB : 0 ≤ B) (hj : N+k+k ≤ j) :
    Seminorm N (rawPrice k B) (rawAdjoint k F) := by
  unfold rawPrice rawAdjoint
  refine seminorm_scalar (z:=scale k) ?_ (by positivity) le_rfl
  apply finite_seminorm
  intro t
  refine rawAxes_seminorm true _ (j:=N+k) ?_ (by simp)
  exact rawAxes_seminorm false _ (rawConj_seminorm hf) (by simpa using hj)

theorem rawProduct_seminorm (hf : Seminorm j B F) (hg : Seminorm j B G)
    (hB : 0 ≤ B) (hj : N+k ≤ j) :
    Seminorm N (rawPrice k (2^N*(B*B))) (rawProduct k F G) := by
  unfold rawPrice rawProduct
  refine seminorm_scalar (z:=scale k) ?_ (by positivity) le_rfl
  apply finite_seminorm
  intro t
  exact rawMul_seminorm (rawAxes_seminorm _ _ hf (by simpa using hj))
    (rawAxes_seminorm _ _ hg (by simpa using hj)) hB

theorem BinaryTaylor.cv (t : BinaryTaylor Q d) (linear : Linear Q) :
    ∃ D > (0:ℝ), ∀ ε, InRange ε → ∀ B ≥ (0:ℝ),
      ∀ f, Seminorm (d+8) B f → ‖Q ε f‖ ≤ D*B := by
  obtain ⟨D,hD,h⟩ := t 0 1 one_pos
  refine ⟨D,hD,?_⟩
  intro ε he B hB f hf
  obtain ⟨A,hA⟩ := linear ε he.1
  rcases hB.eq_or_lt with rfl|hB
  · have hz : f = 0 := by
      funext y
      have hv := hf.jets 0 (Nat.zero_le _) y
      rw [norm_iteratedFDeriv_zero] at hv
      exact norm_eq_zero.mp (le_antisymm hv (norm_nonneg _))
    rw [hz,hA,map_zero,norm_zero,mul_zero]
  have hi : Seminorm (d+8) 1 (B⁻¹ • f) := by
    simpa only [Complex.coe_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hB).le,
      inv_mul_cancel₀ hB.ne'] using seminorm_scalar hf hB.le (z:=((B⁻¹:ℝ):ℂ)) le_rfl
  have hv : ‖Q ε (B⁻¹ • f)‖ ≤ D := by
    have g := (h ε he).2 _ hi
    rw [poly,Finset.range_zero,Finset.sum_empty,sub_zero,ContinuousLinearMap.adjoint.norm_map,
      pow_zero,mul_one] at g
    exact g
  rw [hA,map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hB).le,
    inv_mul_le_iff₀ hB] at hv
  rw [hA,mul_comm D]
  exact hv

theorem BinaryTaylor.products (t : BinaryTaylor Q d) (linear : Linear Q) : Products Q where
  linear := linear
  cv := ⟨d+8,t.cv linear⟩
  adjoint := by
    intro n N
    refine ⟨d+2*n+8+N,?_⟩
    intro B hB
    obtain ⟨D,hD,h⟩ := t n B hB
    let A := ∑ r ∈ Finset.range n, rawPrice r B
    refine ⟨max D A,hD.trans_le (le_max_left _ _),?_⟩
    intro ε he f hf
    refine ⟨fun k => rawAdjoint k f,?_,?_⟩
    · intro k hk
      exact ⟨lower_seminorm (rawAdjoint_seminorm (N:=N) (k:=k) hf hB.le (by omega)) le_rfl
        ((rawPrice_le hB.le hk).trans (le_max_right _ _)),fun _ hz => rawAdjoint_zero _ hz⟩
    exact ((h ε he).2 _ (lower_seminorm hf (by omega) le_rfl)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg he.1.le _))
  product := by
    intro n N
    refine ⟨d+n+8+N,?_⟩
    intro B hB
    obtain ⟨D,hD,h⟩ := t n B hB
    let A := ∑ r ∈ Finset.range n, rawPrice r (2^N*(B*B))
    refine ⟨max D A,hD.trans_le (le_max_left _ _),?_⟩
    intro ε he f g hf hg
    refine ⟨fun k => rawProduct k f g,?_,?_⟩
    · intro k hk
      have ha : 0 ≤ 2^N*(B*B) := by positivity
      exact ⟨lower_seminorm (rawProduct_seminorm (N:=N) (k:=k) hf hg hB.le (by omega)) le_rfl
        ((rawPrice_le ha hk).trans (le_max_right _ _)),fun _ hz => rawProduct_zero _ hz⟩
    exact ((h ε he).1 n le_rfl _ _ (lower_seminorm hf (by omega) le_rfl)
      (lower_seminorm hg (by omega) le_rfl)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg he.1.le _))

#print axioms BinaryTaylor.cv
#print axioms BinaryTaylor.products
#print axioms BinaryTaylor.left
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end


/-! The Cauchy–Green operator calculation uses only scalar integrals
against Schwartz probes for the noncompact intermediate symbols. -/
noncomputable section
open Set MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Mode
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff SchwartzMap Real InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {R C D ε : ℝ} {E d j n : ℕ} {J : Op} {μ : Measure (Zone R)}
  {f : 𝓢(ℝ,ℂ)} {wei : Zone R → ℂ} {x : Sample} {Q : Quantizer}

def WeakFourier (Q : Quantizer) (d : ℕ) :=
  ∀ ε, InRange ε → ∀ u v : 𝓢(Plane,ℂ), ∀ B : ℝ, ∀ a, Seminorm d B a →
    probeOp u v (Q ε a) = ∫ y : Pair, probe u v y * a (probePoint ε y)

theorem read_of_seminorm {B : ℝ} {a : Symbol} (hQ : WeakFourier Q d) (he : InRange ε) (h : Seminorm d B a) :
    Reads ε a (Q ε a) := by
  refine ⟨h.smooth,⟨B,?_⟩,fun u v => hQ ε he u v B a h⟩
  intro y
  simpa only [norm_iteratedFDeriv_zero] using h.jets 0 (Nat.zero_le _) y

def average (μ : Measure (Zone R)) (u : Zone R → ℂ) (v : ℂ) : Prop :=
  Integrable u μ ∧ (∫ z, u z ∂μ) = v

theorem average.add {u v : Zone R → ℂ} {a b : ℂ}
    (hu : average μ u a) (hv : average μ v b) :
    average μ (fun z => u z + v z) (a+b) :=
  ⟨hu.1.add hv.1,by rw [integral_add hu.1 hv.1,hu.2,hv.2]⟩

theorem average.right {u : Zone R → ℂ} {a : ℂ} (hu : average μ u a) (b : ℂ) :
    average μ (fun z => u z * b) (a*b) :=
  ⟨hu.1.mul_const b,by rw [integral_mul_const,hu.2]⟩

theorem average.congr {u v : Zone R → ℂ} {a b : ℂ}
    (hu : average μ u a) (he : ∀ z, v z = u z) (ha : b = a) :
    average μ v b := by rw [funext he,ha]; exact hu

theorem transfer_integral [IsFiniteMeasure μ] (K : Pair → ℂ)
    (hk : Continuous K) (hi : Integrable K)
    (a : Zone R → Pair → ℂ) (b : Pair → ℂ)
    (ha : Continuous (Function.uncurry a))
    (hb : ∀ z y, ‖a z y‖ ≤ D)
    (ht : ∀ y, (∫ z, a z y ∂μ) = b y) :
    average μ (fun z => ∫ y, K y * a z y) (∫ y, K y * b y) := by
  have h₀ : Integrable (fun t : Zone R × Pair => ‖K t.2‖) (μ.prod volume) := by
    have hm : Measurable (fun t : Zone R × Pair => ‖K t.2‖) :=
      (hk.comp continuous_snd).norm.measurable
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall (fun _ => hi.norm),?_⟩
    exact integrable_const (μ:=μ) (∫ y : Pair, ‖‖K y‖‖)
  have h₁ : Integrable (fun t : Zone R × Pair => K t.2 * a t.1 t.2) (μ.prod volume) := by
    refine (h₀.mul_const D).mono' (((hk.comp continuous_snd).mul ha).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)
  refine ⟨h₁.integral_prod_left,?_⟩
  rw [integral_integral_swap h₁]
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_const_mul,ht]

theorem weak_transfer [IsFiniteMeasure μ] (hQ : WeakFourier Q d) (he : InRange ε)
    (u v : 𝓢(Plane,ℂ)) (a : Zone R → Symbol) (b : Symbol) (g : Zone R → ℂ)
    (ha : ∀ z, ∃ A, Seminorm d A (a z)) (hb : ∃ A, Seminorm d A b)
    (hc : Continuous (fun t : Zone R × Pair => g t.1 * a t.1 t.2))
    (hm : ∀ z y, ‖g z * a z y‖ ≤ D)
    (ht : ∀ y, (∫ z, g z * a z y ∂μ) = b y) :
    average μ (fun z => g z * probeOp u v (Q ε (a z))) (probeOp u v (Q ε b)) := by
  have hp : Continuous (probePoint ε) := by unfold probePoint; fun_prop
  have hk : Continuous (fun t : Zone R × Pair => g t.1 * a t.1 (probePoint ε t.2)) :=
    hc.comp (continuous_fst.prodMk (hp.comp continuous_snd))
  have h := transfer_integral (μ:=μ) (probe u v) (probe_continuous u v) (probe_integrable u v)
    (fun z y => g z * a z (probePoint ε y)) (fun y => b (probePoint ε y))
    hk (fun z y => hm z (probePoint ε y)) (fun y => ht (probePoint ε y))
  refine h.congr ?_ ?_
  · intro z
    obtain ⟨A,hA⟩ := ha z
    rw [hQ ε he u v _ _ hA,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  obtain ⟨A,hA⟩ := hb
  exact hQ ε he u v _ _ hA

def residues (μ : Measure (Zone R)) (wei : Zone R → ℂ) (f : 𝓢(ℝ,ℂ)) (E : ℕ) :=
  ∀ l p : ℕ, p < E → ∀ t : ℝ,
    (∫ z, wei z * poleKernel (z:ℂ) l p (t:ℂ) ∂μ) =
      iteratedDeriv p (fun s : ℝ => (s:ℂ)^l*f s) t / (p.factorial : ℂ)

theorem zone_ne (z : Zone R) : (z:ℂ) ≠ 0 := by
  intro h
  exact (abs_pos.mp z.2.2.1) (by rw [h,Complex.zero_im])

theorem average_pole [IsFiniteMeasure μ] (hR : 1 ≤ R) (hc : 0 < C) (hw : Continuous wei)
    (hb : ∀ z, ‖wei z‖ ≤ C * |(z:ℂ).im|^E) (hg : residues μ wei f E)
    (l p : ℕ) (hp : p < E) (y : Chart) :
    average μ (fun z => wei z * poleKernel (z:ℂ) l p (qchart y))
      (iteratedDeriv p (fun s : ℝ => (s:ℂ)^l*f s) (parameter y) / (p.factorial : ℂ)) := by
  refine ⟨?_,hg l p hp _⟩
  have h : Continuous (fun z : Zone R => poleKernel (z:ℂ) l p (qchart y)) :=
    (continuous_subtype_val.pow _).div ((continuous_subtype_val.sub continuous_const).pow _)
      (fun z => pow_ne_zero _ (qchart_nonreal (abs_pos.mp z.2.2.1) y))
  refine (integrable_const (C*R^l)).mono' (hw.mul h).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weighted_pole hR z.2 _ _ _ _ hp) hc.le

theorem average_band [IsFiniteMeasure μ] (hR : 1 ≤ R) (hc : 0 < C) (hw : Continuous wei)
    (hb : ∀ z, ‖wei z‖ ≤ C * |(z:ℂ).im|^E) (hg : residues μ wei f E)
    {b : Band} (hv : valid j 0 b) (hj : 0 < j) (hp : 2*j < E) (x : Sample) (y : Pair) :
    average μ (fun z => (wei z * (z:ℂ)⁻¹) *
        (scalar (tPower (j+2)) x y * bandValue b (z:ℂ) x y))
      ((b.map (Pole.integrated f j)).sum x y) := by
  induction b with
  | nil =>
    simp [average,bandValue]
  | cons r b ih =>
    have hgood := hv r (by simp)
    have hpos := hgood.2.2.1 hj
    have hidx : r.index < E := hgood.2.2.2.trans_lt hp
    have h₀ := average_pole hR hc hw hb hg (r.power-1) r.index hidx (base x y)
    have h₁ := h₀.right (scalar (tPower (j+2)) x y * r.coeff x y)
    have h₂ := ih (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    refine (h₁.add h₂).congr ?_ ?_
    · intro z
      change _ * (_ * (r.value (z:ℂ) x y + bandValue b (z:ℂ) x y)) = _
      have he : (z:ℂ)^r.power = (z:ℂ)^(r.power-1) * (z:ℂ) := by
        rw [← pow_succ,Nat.sub_add_cancel hpos]
      simp only [Pole.value,poleKernel,he]
      have hn := zone_ne z
      field_simp <;> ring
    change r.integrated f j x y + (b.map (Pole.integrated f j)).sum x y = _
    simp only [Pole.integrated,Pole.profile,Pi.mul_apply,scalar,Function.comp_apply,tPower]
    ring

def adjusted (z : ℂ) (x : Sample) (j : ℕ) : Symbol :=
  if j = 0 then 1 + inverseSym z x j else inverseSym z x j

theorem average_adjusted [IsFiniteMeasure μ] (hR : 1 ≤ R) (hc : 0 < C) (hw : Continuous wei)
    (hb : ∀ z, ‖wei z‖ ≤ C * |(z:ℂ).im|^E) (hg : residues μ wei f E)
    (hp : 2*j < E) (x : Sample) (y : Pair) :
    (∫ z, (wei z * (z:ℂ)⁻¹) * adjusted (z:ℂ) x j y ∂μ) =
      spectralCoefficient f j x y := by
  cases j with
  | zero =>
    have ht := average_pole hR hc hw hb hg 0 0 (by omega) (base x y)
    have he (z : Zone R) : (wei z * (z:ℂ)⁻¹) * adjusted (z:ℂ) x 0 y =
        wei z * poleKernel (z:ℂ) 0 0 (qchart (base x y)) := by
      have hn := zone_ne z
      have hq := qchart_nonreal (abs_pos.mp z.2.2.1) (base x y)
      have hd := parameter_quotient (base x y)
      rw [adjusted,if_pos rfl,Pi.add_apply,Pi.one_apply,inverseSym,Pi.mul_apply,
        bands,initial,bandValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      simp only [Pole.value,poleKernel,scalar,Function.comp_apply,tPower,pow_zero,Nat.zero_add,pow_one]
      rw [← hd] at hq ⊢
      field_simp <;> ring
    rw [funext he]
    simpa [spectralCoefficient,scalar,Function.comp_apply,chartProfile] using ht.2
  | succ j =>
    simp only [adjusted,Nat.succ_ne_zero,if_false,spectralCoefficient]
    exact (average_band hR hc hw hb hg (valid_bands (j+1)) (by omega) hp x y).2

theorem joint_band {b : Band} (hv : valid j 0 b) (hx : admissible x) :
    Continuous (fun t : Zone R × Pair => bandValue b (t.1:ℂ) x t.2) := by
  induction b with
  | nil => exact continuous_const
  | cons r b ih =>
    have hr := hv r (by simp)
    have h₀ : Continuous (fun t : Zone R × Pair => (t.1:ℂ)) :=
      continuous_subtype_val.comp continuous_fst
    have hq : Continuous (fun t : Zone R × Pair => qchart (base x t.2)) :=
      (qchart_regular.smooth x hx).continuous.comp continuous_snd
    have h := ih (fun a ha => hv a (List.mem_cons_of_mem _ ha))
    have hd := (h₀.pow r.power).div ((h₀.sub hq).pow (r.index+1))
      (fun t => pow_ne_zero _ (qchart_nonreal (abs_pos.mp t.1.2.2.1) _))
    exact (hd.mul ((hr.1.smooth x hx).continuous.comp continuous_snd)).add h

theorem joint_adjusted (hx : admissible x) (hw : Continuous wei) (j : ℕ) :
    Continuous (fun t : Zone R × Pair =>
      (wei t.1 * (t.1:ℂ)⁻¹) * adjusted (t.1:ℂ) x j t.2) := by
  have h₀ : Continuous (fun t : Zone R × Pair => inverseSym (t.1:ℂ) x j t.2) :=
    (((tPower_regular (j+2)).smooth x hx).continuous.comp continuous_snd).mul
      (joint_band (valid_bands j) hx)
  apply Continuous.mul ((hw.comp continuous_fst).mul
    ((continuous_subtype_val.comp continuous_fst).inv₀ fun t => zone_ne t.1))
  unfold adjusted
  split
  · exact continuous_const.add h₀
  exact h₀

theorem one_seminorm (d : ℕ) : Seminorm d 1 1 := by
  refine ⟨contDiff_const,?_⟩
  intro i _ y
  change ‖iteratedFDeriv ℝ i (fun _ : Pair => (1:ℂ)) y‖ ≤ 1
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    simp
  | succ i =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]
    simp

theorem adjusted_estimate {m : ℕ} {c F B : ℝ}
    (hc : 0 < c) (hB : 0 < B) (hR : 1 ≤ R)
    (hx : controlled c F B m x) (hd : 2*j+d ≤ m) (hp : 2*j+d+2 ≤ E) :
    ∃ A ≥ (0:ℝ), ∀ z : Zone R,
      Seminorm d (A / |(z:ℂ).im|^(E-1)) (adjusted (z:ℂ) x j) := by
  obtain ⟨M,hM,hu⟩ := band_scaled_seminorm d (valid_bands j) (tPower_regular (j+2))
    (E:=E-1) (by omega) hd hc hB hR F
  refine ⟨1+M,by positivity,?_⟩
  intro z
  have ha : Seminorm d (M / |(z:ℂ).im|^(E-1)) (inverseSym (z:ℂ) x j) :=
    hu _ z.2 x hx
  have h₁ := z.2.2.1
  unfold adjusted
  split
  · apply lower_seminorm (seminorm_add (one_seminorm d) ha) le_rfl
    rw [add_div]
    exact add_le_add ((le_div_iff₀ (pow_pos h₁ _)).mpr
      (by rw [one_mul]; exact pow_le_one₀ h₁.le z.2.2.2)) le_rfl
  exact lower_seminorm ha le_rfl
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))

theorem weighted_adjusted {A : ℝ} (hA : 0 ≤ A) (hc : 0 < C) (he : 0 < E)
    (hb : ∀ z, ‖wei z‖ ≤ C * |(z:ℂ).im|^E)
    (ha : ∀ z : Zone R, Seminorm d (A / |(z:ℂ).im|^(E-1)) (adjusted (z:ℂ) x j))
    (z : Zone R) (y : Pair) :
    ‖(wei z * (z:ℂ)⁻¹) * adjusted (z:ℂ) x j y‖ ≤ C*A := by
  have h := (ha z).jets 0 (Nat.zero_le _) y
  rw [norm_iteratedFDeriv_zero] at h
  rw [norm_mul,norm_mul,norm_inv]
  have hi := z.2.2.1
  have hinv : ‖(z:ℂ)‖⁻¹ ≤ |(z:ℂ).im|⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hi (Complex.abs_im_le_norm _)
  refine (mul_le_mul (mul_le_mul (hb z) hinv (by positivity) (by positivity))
    h (norm_nonneg _) (by positivity)).trans ?_
  have ht : |(z:ℂ).im|^E = |(z:ℂ).im|^(E-1) * |(z:ℂ).im| := by
    rw [← pow_succ,Nat.sub_add_cancel he]
  rw [ht]
  exact le_of_eq (by field_simp)

theorem average_quantized [IsFiniteMeasure μ] {m : ℕ} {c F B : ℝ}
    (hQ : WeakFourier Q d) (he : InRange ε)
    (hR : 1 ≤ R) (hC : 0 < C) (hw : Continuous wei)
    (hb : ∀ z, ‖wei z‖ ≤ C * |(z:ℂ).im|^E) (hg : residues μ wei f E)
    (hc : 0 < c) (hB : 0 < B)
    (hx : controlled c F B m x) (hd : 2*j+d ≤ m) (hp : 2*j+d+2 ≤ E)
    (u v : 𝓢(Plane,ℂ)) :
    average μ (fun z => (wei z * (z:ℂ)⁻¹) * probeOp u v (Q ε (adjusted (z:ℂ) x j)))
      (probeOp u v (Q ε (spectralCoefficient f j x))) := by
  obtain ⟨A,hA,ha⟩ := adjusted_estimate hc hB hR hx hd hp
  obtain ⟨G,hG,hg'⟩ := (spectral_span f.smooth' j).jets.uniform hd hc hB F
  exact weak_transfer hQ he u v (fun z => adjusted (z:ℂ) x j) _
    (fun z => wei z * (z:ℂ)⁻¹) (fun z => ⟨_,ha z⟩) ⟨G,hg' x hx⟩
    (joint_adjusted hx.1 hw j) (weighted_adjusted hA hC (by omega) hb ha)
    (average_adjusted hR hC hw hb hg (by omega) x)

theorem average_poly (A : Zone R → ℕ → Op) (B : ℕ → Op)
    (u v : 𝓢(Plane,ℂ)) (g : Zone R → ℂ) (n : ℕ) (ε : ℝ)
    (h : ∀ j < n, average μ (fun z => g z * probeOp u v (A z j)) (probeOp u v (B j))) :
    average μ (fun z => g z * probeOp u v (poly ε (A z) n)) (probeOp u v (poly ε B n)) := by
  induction n with
  | zero => simp [poly,probeOp,average]
  | succ n ih =>
    have h₁ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h₂ := (h n (Nat.lt_succ_self _)).right (ε^n:ℝ)
    refine (h₁.add h₂).congr ?_ ?_
    · intro z
      rw [poly,Finset.sum_range_succ]
      simp only [poly,probeOp,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        inner_add_right,← Complex.coe_smul,inner_smul_right]
      ring
    rw [poly,Finset.sum_range_succ]
    simp only [poly,probeOp,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      inner_add_right,← Complex.coe_smul,inner_smul_right]
    ring

theorem adjusted_poly (hQ : Products Q) (hL : Left Q) (he : InRange ε)
    (n : ℕ) (z : ℂ) (x : Sample) :
    poly ε (fun j => Q ε (adjusted z x j)) (n+1) =
      (1:Op) + poly ε (Bop Q ε z x) (n+1) := by
  obtain ⟨A,hA⟩ := hQ.linear ε he.1
  have h₁ : A 1 = 1 := (hA 1).symm.trans (hL.one he.1)
  induction n with
  | zero => simp [poly,adjusted,Bop,hA,map_add,h₁]
  | succ n ih =>
    unfold poly at ih ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ (f:=fun j => ε^j • Bop Q ε z x j),ih]
    simp [adjusted,Bop,add_assoc]

#print axioms average_quantized
#print axioms adjusted_poly
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end

noncomputable section
open Set MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff SchwartzMap Real InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {R C D ε : ℝ} {E d j n : ℕ} {J : Op} {μ : Measure (Zone R)}
  {f : 𝓢(ℝ,ℂ)} {wei : Zone R → ℂ} {x : Sample} {Q : Quantizer}

theorem norm_from_probes {T : Op} (hD : 0 ≤ D)
    (h : ∀ u v : 𝓢(Plane,ℂ), ‖probeOp u v T‖ ≤
      ‖(u.toLp 2 volume : State)‖ * (D * ‖(v.toLp 2 volume : State)‖)) : ‖T‖ ≤ D := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Plane)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have h₀ (u v : State) : ‖inner ℂ u (T v)‖ ≤ ‖u‖ * (D * ‖v‖) := by
    refine hd.induction_on₂ (p:=fun u v => ‖inner ℂ u (T v)‖ ≤ ‖u‖ * (D * ‖v‖))
      ?_ h u v
    exact isClosed_le (by fun_prop) (by fun_prop)
  apply ContinuousLinearMap.opNorm_le_bound _ hD
  intro v
  by_cases hv : T v = 0
  · rw [hv,norm_zero]
    exact mul_nonneg hD (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  rw [← sq,show ‖T v‖^2 = ‖inner ℂ (T v) (T v)‖ by rw [inner_self_eq_norm_sq_to_K]; simp]
  exact h₀ _ _

theorem probe_integral (u v : 𝓢(Plane,ℂ)) (H : Zone R → Op) (hi : Integrable H μ) :
    average μ (fun z => probeOp u v (H z)) (probeOp u v (∫ z, H z ∂μ)) := by
  let L : Op →L[ℂ] ℂ := (innerSL ℂ (u.toLp 2 volume : State)).comp
    (ContinuousLinearMap.apply ℂ State (v.toLp 2 volume : State))
  exact ⟨L.integrable_comp hi,L.integral_comp_comm hi⟩

theorem error_from_probes [IsFiniteMeasure μ] (hD : 0 ≤ D)
    (S T : Op) (A B : Zone R → Op)
    (ha : ∀ u v : 𝓢(Plane,ℂ), average μ (fun z => probeOp u v (A z)) (probeOp u v S))
    (hb : ∀ u v : 𝓢(Plane,ℂ), average μ (fun z => probeOp u v (B z)) (probeOp u v T))
    (h : ∀ z, ‖A z - B z‖ ≤ D) :
    ‖S-T‖ ≤ D * μ.real univ := by
  apply norm_from_probes (mul_nonneg hD measureReal_nonneg)
  intro u v
  have h₁ := ha u v
  have h₂ := hb u v
  have he (X Y : Op) : probeOp u v (X-Y) = probeOp u v X - probeOp u v Y := by
    simp only [probeOp,ContinuousLinearMap.sub_apply,inner_sub_right]
  rw [he,← h₁.2,← h₂.2,← integral_sub h₁.1 h₂.1]
  have hn : ∀ᵐ z ∂μ, ‖probeOp u v (A z)-probeOp u v (B z)‖ ≤
      ‖(u.toLp 2 volume : State)‖ * (D * ‖(v.toLp 2 volume : State)‖) := by
    filter_upwards with z
    rw [← he]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((A z-B z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)))
      (norm_nonneg _))
  exact (norm_integral_le_of_norm_le_const hn).trans (le_of_eq (by ring))

theorem green_average [IsFiniteMeasure μ] (hs : IsSelfAdjoint J) (he : 0 < E)
    (hw : Continuous wei) (hc : 0 < C) (hb : ∀ z, ‖wei z‖ ≤ C * |(z:ℂ).im|^E)
    (hg : residues μ wei f E) (u v : 𝓢(Plane,ℂ)) :
    average μ (fun z => probeOp u v (wei z • cauchy J (z:ℂ))) (probeOp u v (smooth J f)) := by
  obtain ⟨hi,h⟩ := green_formula hs he hw hc hb hg
  rw [h]
  exact probe_integral u v _ hi

def lifted (Q : Quantizer) (ε : ℝ) (x : Sample) (n : ℕ)
    (wei : Zone R → ℂ) (z : Zone R) :=
  wei z • ((z:ℂ)⁻¹ • ((1:Op) + poly ε (Bop Q ε (z:ℂ) x) (n+1)))

theorem lifted_average [IsFiniteMeasure μ] {m : ℕ} {c F B : ℝ}
    (hq : Products Q) (hl : Left Q) (hQ : WeakFourier Q d) (he : InRange ε)
    (hR : 1 ≤ R) (hC : 0 < C) (hw : Continuous wei)
    (hb : ∀ z, ‖wei z‖ ≤ C * |(z:ℂ).im|^E) (hg : residues μ wei f E)
    (hc : 0 < c) (hB : 0 < B)
    (hx : controlled c F B m x) (hd : 2*n+d ≤ m) (hp : 2*n+d+2 ≤ E)
    (u v : 𝓢(Plane,ℂ)) :
    average μ (fun z => probeOp u v (lifted Q ε x n wei z))
      (probeOp u v (poly ε (fun j => Q ε (spectralCoefficient f j x)) (n+1))) := by
  have h := average_poly (fun z j => Q ε (adjusted (z:ℂ) x j))
    (fun j => Q ε (spectralCoefficient f j x)) u v (fun z : Zone R => wei z * (z:ℂ)⁻¹)
    (n+1) ε (μ:=μ) (fun j hj =>
      average_quantized hQ he hR hC hw hb hg hc hB hx (j:=j) (by omega) (by omega) u v)
  refine h.congr ?_ rfl
  intro z
  rw [adjusted_poly hq hl he]
  simp only [lifted,probeOp,ContinuousLinearMap.smul_apply,inner_smul_right,mul_assoc]

/-- Resolve the profile error with a derivative budget independent
of the particular medium. The graph step is proved separately. -/
theorem profile_from_graph {k : ℕ} (hG : ScalarGreen) (hq : Products Q) (hl : Left Q)
    (hQ : WeakFourier Q d) (f : 𝓢(ℝ,ℂ)) (hf : HasCompactSupport (f : ℝ → ℂ)) (n : ℕ)
    (hr : ∀ c F B : ℝ, 0 < c → 0 < F → 0 < B → ∀ ε, InRange ε →
      ∀ R ≥ (1:ℝ), ∀ z : ℂ, strip R z → ∀ x, controlled c F B k x →
      ∀ j < n+1, rowGraph Q ε z x j) :
    ∃ m, profileError Q f (n+1) m := by
  obtain ⟨N,h⟩ := terminal_error hq hl
  let m := max k (2*n+4+N+d)
  let P := 2*n+5+N+d
  have hp : 0 < P+2 := by omega
  obtain ⟨R,hR,μ,hμ,wei,hw,C,hC,hb,hg⟩ := hG f hf (P+2) hp
  letI : IsFiniteMeasure μ := hμ
  refine ⟨m,?_⟩
  intro c F B hc hF hB
  obtain ⟨D,hD,ht⟩ := h n m P (by unfold P; omega) (by unfold m; omega) c F B R hc hB hR
  have hv := measureReal_nonneg (μ:=μ) (s:=Set.univ)
  refine ⟨C*D*μ.real univ+1,by positivity,?_⟩
  intro ε he x hx J hJ hs
  have hε := he.1
  have h₀ := green_average hs hp hw hC hb (f:=f) (μ:=μ) hg
  have h₁ := lifted_average hq hl hQ he hR hC hw hb (f:=f) (μ:=μ) hg hc hB hx
    (n:=n) (by unfold m; omega) (by unfold P; omega)
  have h₂ (z : Zone R) : ‖wei z • cauchy J (z:ℂ) - lifted Q ε x n wei z‖ ≤
      C * D * ε^(n+1) := by
    have h₃ := ht ε he _ z.2 x hx J hJ hs
      (hr c F B hc hF hB ε he R hR _ z.2 x (hx.lower (le_max_left _ _)))
    rw [lifted,← smul_sub,norm_smul,norm_sub_rev]
    refine (mul_le_mul (hb z) h₃ (norm_nonneg _) (by positivity)).trans ?_
    have hi := z.2.2.1
    exact le_of_eq (by field_simp <;> ring)
  exact (error_from_probes (D:=C*D*ε^(n+1)) (by positivity) _ _ _ _ h₀ h₁ h₂).trans
    (by rw [mul_comm (C*D*ε^(n+1)),← mul_assoc,mul_comm (μ.real univ)];
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

theorem spectral_of_errors (h : ∀ f : 𝓢(ℝ,ℂ), HasCompactSupport (f : ℝ → ℂ) →
    ∀ n : ℕ, 0 < n → ∃ j, profileError Q f n j) : Spectral Q := by
  apply spectral_of_compact
  intro f hk n N
  by_cases hn : n = 0
  · subst n
    obtain ⟨A,hA,ha⟩ := f.decay 0 0
    refine ⟨0,?_⟩
    intro c F B _ _ _
    refine ⟨A+1,by positivity,?_⟩
    intro ε _ m _ J _ _ 
    refine ⟨fun _ => 0,fun _ h => False.elim (by omega),?_⟩
    rw [Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one]
    unfold smooth
    apply norm_cfc_le (by positivity)
    intro t _
    have hu := ha t.re
    simp only [norm_iteratedFDeriv_zero,pow_zero,one_mul] at hu
    exact hu.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨k,hk'⟩ := h f hk n (Nat.pos_of_ne_zero hn)
  let j := max k (2*n+N)
  refine ⟨j,?_⟩
  intro c F B hc hF hB
  obtain ⟨D,hD,hd⟩ := hk' c F B hc hF hB
  obtain ⟨A,hA,ha⟩ := uniform_spectrum f n N j (le_max_right _ _) c F B hc hB
  refine ⟨max A D,hD.trans_le (le_max_right _ _),?_⟩
  intro ε he m hm J hJ hs
  let x : Sample := (m,0,0)
  have hzero : FixedJets j B 0 := by
    intro i _ y
    simpa using hB.le
  have hx : controlled c F B j x :=
    ⟨⟨hm.smooth,fun t => hc.trans_le (hm.values t).1,contDiff_const,contDiff_const⟩,
      hm,hzero,hzero⟩
  refine ⟨fun i => spectralCoefficient f i x,?_,?_⟩
  · intro i hi
    obtain ⟨hu,hv⟩ := ha x hx i hi
    exact ⟨lower_seminorm hu le_rfl (le_max_left _ _),hv⟩
  exact (hd ε he x (hx.lower (le_max_left _ _)) J hJ hs).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg he.1.le _))

theorem spectral_and_six (hG : ScalarGreen) (hq : Products Q) (hl : Left Q)
    (hQ : WeakFourier Q d) (ht : LeftTaylor Q j)
    (hr : ∀ n : ℕ, ∃ k, ∀ c F B : ℝ, 0 < c → 0 < F → 0 < B → ∀ ε, InRange ε →
        ∀ R ≥ (1:ℝ), ∀ z : ℂ, strip R z → ∀ x, controlled c F B k x →
        ∀ i < n+1, rowGraph Q ε z x i) : Spectral Q ∧ OrderedFormula := by
  have h (f : 𝓢(ℝ,ℂ)) (hf : HasCompactSupport (f : ℝ → ℂ)) (n : ℕ) (hn : 0 < n) :
      ∃ k, profileError Q f n k := by
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨k,hk⟩ := hr n
      exact profile_from_graph hG hq hl hQ f hf n hk
  exact ⟨spectral_of_errors h,six_of_profile_error hq hl ht h⟩

#print axioms spectral_and_six
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end


/-! Differentiate the true half-density and the Fourier plane wave
along each axis. All profiles are unscaled here. -/
noncomputable section
open Set MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Mode
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff SchwartzMap Real InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {ε : ℝ} {m : Plane → ℝ} {φ ψ : Plane → ℂ} {x : Sample} {z : ℂ} {f : Expr}


def slice (f : Expr) (x : Sample) (p : Plane) : Plane → ℂ := fun y => f x (y,p)

theorem slice_smooth (h : ContDiff ℝ ∞ (f x)) (p : Plane) :
    ContDiff ℝ ∞ (slice f x p) := h.comp (contDiff_id.prodMk contDiff_const)

theorem slice_along (h : ContDiff ℝ ∞ (f x)) (p : Plane) (i : Fin 2) :
    along i (slice f x p) = slice (diff (true,i) f) x p := by
  funext y
  have hu := ((h.differentiable (by simp) (y,p)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) y p))
  exact congrArg (fun L : Plane →L[ℝ] ℂ => L (axis i)) hu.fderiv

theorem medium_along (hx : admissible x) (p : Plane) (i : Fin 2) :
    along i (medium x.1) = slice (atom (firstLetter i)) x p := by
  funext y
  have h := Complex.ofRealCLM.hasFDerivAt.comp y
    ((hx.1.differentiable (by simp) y).hasFDerivAt)
  rw [along,medium,h.fderiv,slice,firstLetter_eq]
  rfl

theorem medium_twice (hx : admissible x) (p : Plane) (i : Fin 2) :
    along i (along i (medium x.1)) = slice (atom (raise i (firstLetter i))) x p := by
  rw [medium_along hx p i,slice_along (atom_smooth _ x hx)]
  funext y
  rw [slice,atom_x _ hx]
  rfl

variable {j k : ℕ} {b : Band}
theorem band_smooth (h : valid j k b) (hz : z.im ≠ 0) (hx : admissible x) :
    ContDiff ℝ ∞ (bandValue b z x) := by
  induction b with
  | nil => exact contDiff_const
  | cons r b ih =>
    exact (Pole.smooth (h r (by simp)).1 hz hx).add
      (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))

theorem band_along (h : valid j k b) (hz : z.im ≠ 0) (hx : admissible x)
    (p : Plane) (i : Fin 2) :
    along i (slice (bandValue b z) x p) = slice (bandValue (spatialBand i b) z) x p := by
  rw [slice_along (band_smooth h hz hx)]
  funext y
  exact (congrFun (band_spatial h hz hx i) (y,p)).symm

def freq (ε : ℝ) (ξ : Plane) := (2*π*ε) • ξ

theorem rate_scaled (ε : ℝ) (ξ : Plane) (i : Fin 2) :
    (ε:ℂ) * rate ξ i = Complex.I * (freq ε ξ i:ℂ) := by
  simp only [rate,freq,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  ring

theorem momentum_sq (p : Plane) :
    (‖p‖:ℂ)^2 = (p 0:ℂ)^2 + (p 1:ℂ)^2 := by
  rw [← Complex.ofReal_pow,← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_two]
  simp only [Real.inner_apply,Complex.ofReal_add,Complex.ofReal_mul,pow_two]

def termOne (s u p a b : ℂ) := Complex.I*p * (u*a/s^2 - 2*b/s)
def termTwo (s u v a b c : ℂ) :=
  (v/(2*s^2) - 3*u^2/(4*s^3))*a + u*b/s^2 - c/s

private theorem single_algebra (e w p s r u v h a b c : ℂ)
    (hr : r ≠ 0) (hs : r^2 = s) (he₀ : e ≠ 0) (he : e*w = Complex.I*p) :
    -e^2 * ((r⁻¹ * (3*u^2/(4*s^2)-v/(2*s))) * (h*a)
        + 2*(-r⁻¹*u/(2*s)) * (w*h*a+h*b)
        + r⁻¹*(w^2*h*a+2*(w*h)*b+h*c)) =
      r*h*(p^2*a/s + e*termOne s u p a b + e^2*termTwo s u v a b c) := by
  subst s
  unfold termOne termTwo
  have hw : w = Complex.I*p/e := (eq_div_iff he₀).mpr ((mul_comm _ _).trans he)
  rw [hw,div_pow,mul_pow,Complex.I_sq]
  field_simp <;> ring

theorem single_coordinate (hx : admissible x) (hz : z.im ≠ 0)
    (h : valid j 0 b) (he : InRange ε) (ξ : Plane) (i : Fin 2) (y : Plane) :
    let p := freq ε ξ
    let a := bandValue b z x (y,p)
    let a₁ := bandValue (spatialBand i b) z x (y,p)
    let a₂ := bandValue (spatialBand i (spatialBand i b)) z x (y,p)
    let s := medium x.1 y
    let u := atom (firstLetter i) x (y,p)
    let v := atom (raise i (firstLetter i)) x (y,p);
    -(ε:ℂ)^2 * along i (along i
      (mu x.1 * (planeMode ξ * slice (bandValue b z) x p))) y =
      mass x.1 y * mode y ξ *
      ((p i:ℂ)^2*a/s + (ε:ℂ)*termOne s u (p i:ℂ) a a₁ + (ε:ℂ)^2*termTwo s u v a a₁ a₂) := by
  let p := freq ε ξ
  have ht := planeMode_smooth ξ
  have ha := slice_smooth (band_smooth h hz hx) p
  have hm := mu_smooth hx.1 hx.2.1
  dsimp only
  rw [along_twice (ψ:=planeMode ξ * slice (bandValue b z) x p) hm (ht.mul ha),
    along_twice ht ha,along_mul ht ha,
    mu_first hx.1 hx.2.1,mu_second hx.1 hx.2.1,planeMode_twice,planeMode_along,
    medium_twice hx p,medium_along hx p,band_along h hz hx,band_along (h.spatial i) hz hx]
  exact single_algebra (ε:ℂ) (rate ξ i) (p i:ℂ) (medium x.1 y) (mass x.1 y)
    (atom (firstLetter i) x (y,p)) (atom (raise i (firstLetter i)) x (y,p)) (mode y ξ)
    (bandValue b z x (y,p)) (bandValue (spatialBand i b) z x (y,p))
    (bandValue (spatialBand i (spatialBand i b)) z x (y,p)) (mass_ne hx.2.1 y)
    (mass_sq hx.2.1 y) (by exact_mod_cast he.1.ne') (rate_scaled ε ξ i)

#print axioms single_coordinate
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end

noncomputable section
open Set MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Mode
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff SchwartzMap Real InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {x : Sample} {ε : ℝ} {z : ℂ}

def radialPower (j : ℕ) (p : Plane) : ℂ := (((Real.sqrt (1+‖p‖^2))⁻¹:ℝ):ℂ)^j

theorem quotient_nonzero (hx : admissible x) (y : Pair) :
    quotient (base x y) ≠ 0 := quotient_ne (hx.2.1 y.1)
      (chart_mem (show x.1 y.1 ∈ Icc (x.1 y.1) (x.1 y.1) from ⟨le_rfl,le_rfl⟩) y.2)

theorem principal_action (hx : admissible x) (z : ℂ) (j : ℕ) (y : Pair) :
    mainSym z x j y = (z*(1 + (‖y.2‖:ℂ)^2 / medium x.1 y.1) - 1) *
      radialPower (j+2) y.2 * bandValue (bands j) z x y := by
  have hs := medium_ne hx.2.1 y.1
  have hp : medium x.1 y.1 + (‖y.2‖:ℂ)^2 ≠ 0 := by
    change (x.1 y.1:ℂ) + (‖y.2‖:ℂ)^2 ≠ 0
    rw [← Complex.ofReal_pow,← Complex.ofReal_add]
    exact_mod_cast (add_pos_of_pos_of_nonneg (hx.2.1 y.1) (sq_nonneg _)).ne'
  have h : (1+(‖y.2‖:ℂ)^2 / medium x.1 y.1) * qchart (base x y) = 1 := by
    have hq : qchart (base x y) = medium x.1 y.1 / (medium x.1 y.1 + (‖y.2‖:ℂ)^2) := by
      rw [qchart,base,parameter_eq _ _ (hx.2.1 y.1),reciprocal,Complex.ofReal_div,
        Complex.ofReal_add,Complex.ofReal_pow]
      rfl
    rw [hq]
    field_simp
  have ht : radialPower (j+2) y.2 =
      tPower j (base x y) * ((base x y).2.1:ℂ)^2 := pow_add _ j 2
  rw [mainSym,recovered_apply,invFactor,ht]
  have hn := quotient_nonzero hx y
  rw [← parameter_quotient] at h ⊢
  congr 1
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff hn).mpr
  linear_combination -z * tPower j (base x y) * h

def firstTerm (x : Sample) (z : ℂ) (b : Band) (i : Fin 2) (y : Pair) :=
  termOne (medium x.1 y.1) (atom (firstLetter i) x y) (y.2 i:ℂ)
    (bandValue b z x y) (bandValue (spatialBand i b) z x y)

def secondTerm (x : Sample) (z : ℂ) (b : Band) (i : Fin 2) (y : Pair) :=
  termTwo (medium x.1 y.1) (atom (firstLetter i) x y)
    (atom (raise i (firstLetter i)) x y) (bandValue b z x y)
    (bandValue (spatialBand i b) z x y)
    (bandValue (spatialBand i (spatialBand i b)) z x y)

theorem first_action (hx : admissible x) (hz : z.im ≠ 0)
    (j : ℕ) (i : Fin 2) (b : Band) (y : Pair) :
    -recovered (j+1) (firstBand i b) z x y =
      z*radialPower (j+2) y.2 * firstTerm x z b i y := by
  have ht : radialPower (j+2) y.2 =
      tPower (j+1) (base x y) * ((base x y).2.1:ℂ) := pow_succ _ (j+1)
  have hv : ((base x y).2.2 i:ℂ) = ((base x y).2.1:ℂ) * (y.2 i:ℂ) := by
    simp only [base,chart,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  have hs : ((base x y).1:ℂ) = medium x.1 y.1 := rfl
  rw [recovered_apply,ht,firstBand,band_append]
  simp only [Pi.add_apply,raised_value,letters,Pi.mul_apply,Pi.one_apply,mul_one,one_mul]
  simp only [invFactor,scalar,Function.comp_apply,velocity,kernel,hv,hs,firstTerm,termOne]
  have hq := qchart_nonreal hz (base x y)
  have hn := quotient_nonzero hx y
  have hm := medium_ne hx.2.1 y.1
  field_simp <;> ring

theorem second_action (hx : admissible x) (hz : z.im ≠ 0)
    (j : ℕ) (i : Fin 2) (b : Band) (y : Pair) :
    -recovered (j+2) (secondBand i b) z x y =
      z*radialPower (j+2) y.2 * secondTerm x z b i y := by
  have ht : radialPower (j+2) y.2 = tPower (j+2) (base x y) := rfl
  have hs : ((base x y).1:ℂ) = medium x.1 y.1 := rfl
  rw [recovered_apply,ht,secondBand]
  simp only [band_append,Pi.add_apply,raised_value,letters,Pi.mul_apply,Pi.one_apply,
    mul_one,one_mul]
  simp only [invFactor,scalar,Function.comp_apply,kernel,hs,secondTerm,termTwo]
  have hq := qchart_nonreal hz (base x y)
  have hn := quotient_nonzero hx y
  have hm := medium_ne hx.2.1 y.1
  field_simp <;> ring

theorem recovered_append (j : ℕ) (b c : Band) (z : ℂ) (x : Sample) (y : Pair) :
    -recovered j (b++c) z x y = -recovered j b z x y + -recovered j c z x y := by
  rw [recovered_apply,recovered_apply,recovered_apply,band_append,Pi.add_apply,Pi.add_apply]
  ring

theorem first_both (hx : admissible x) (hz : z.im ≠ 0) (j : ℕ) (y : Pair) :
    firstSym z x j y = z*radialPower (j+2) y.2 *
      (firstTerm x z (bands j) 0 y + firstTerm x z (bands j) 1 y) := by
  rw [firstSym,Pi.neg_apply,firstBoth,recovered_append,first_action hx hz,first_action hx hz,
    mul_add]

theorem second_both (hx : admissible x) (hz : z.im ≠ 0) (j : ℕ) (y : Pair) :
    secondSym z x j y = z*radialPower (j+2) y.2 *
      (secondTerm x z (bands j) 0 y + secondTerm x z (bands j) 1 y) := by
  rw [secondSym,Pi.neg_apply,secondBoth,recovered_append,second_action hx hz,second_action hx hz,
    mul_add]

def outputSym (ε : ℝ) (z : ℂ) (x : Sample) (j : ℕ) : Symbol :=
  z⁻¹ • ((mainSym z x j + ε • (firstSym z x j + ε • secondSym z x j)) +
    inverseSym z x j) - inverseSym z x j

theorem output_symbol (hx : admissible x) (hz : z.im ≠ 0)
    (ε : ℝ) (j : ℕ) (y : Pair) :
    outputSym ε z x j y = radialPower (j+2) y.2 *
      ((‖y.2‖:ℂ)^2 * bandValue (bands j) z x y / medium x.1 y.1 +
        (ε:ℂ) * (firstTerm x z (bands j) 0 y + firstTerm x z (bands j) 1 y) +
        (ε:ℂ)^2 * (secondTerm x z (bands j) 0 y + secondTerm x z (bands j) 1 y)) := by
  have hn : z ≠ 0 := fun h => hz (by rw [h,Complex.zero_im])
  have hm := medium_ne hx.2.1 y.1
  have h : inverseSym z x j y = radialPower (j+2) y.2 * bandValue (bands j) z x y := rfl
  simp only [outputSym,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Complex.real_smul,
    principal_action hx,first_both hx hz,second_both hx hz,h]
  field_simp <;> ring

theorem coordinate_action (hx : admissible x) (hz : z.im ≠ 0)
    (he : InRange ε) (j : ℕ) (ξ : Plane) (i : Fin 2) (y : Plane) :
    let p := freq ε ξ
    let t := (y,p);
    -(ε:ℂ)^2 * along i (along i (mu x.1 * field ε (inverseSym z x j) ξ)) y =
      mass x.1 y * mode y ξ * radialPower (j+2) p *
      ((p i:ℂ)^2 * bandValue (bands j) z x t / medium x.1 y +
        (ε:ℂ)*firstTerm x z (bands j) i t + (ε:ℂ)^2*secondTerm x z (bands j) i t) := by
  let p := freq ε ξ
  let f := mu x.1 * (planeMode ξ * slice (bandValue (bands j) z) x p)
  have h : mu x.1 * field ε (inverseSym z x j) ξ = radialPower (j+2) p • f := by
    funext u
    change mu x.1 u * (mode u ξ * (radialPower (j+2) p * bandValue (bands j) z x (u,p))) =
      radialPower (j+2) p * (mu x.1 u * (mode u ξ * bandValue (bands j) z x (u,p)))
    ring
  have hf : ContDiff ℝ ∞ f := (mu_smooth hx.1 hx.2.1).mul
    ((planeMode_smooth ξ).mul (slice_smooth (band_smooth (valid_bands j) hz hx) p))
  dsimp only
  rw [h,along_scale hf,along_scale (along_smooth hf i),Pi.smul_apply,smul_eq_mul,
    mul_left_comm (-(ε:ℂ)^2)]
  have hu := single_coordinate hx hz (valid_bands j) he ξ i y
  dsimp only at hu
  unfold f
  rw [hu]
  simp only [firstTerm,secondTerm,p]
  ring

theorem field_action (hx : admissible x) (hz : z.im ≠ 0)
    (he : InRange ε) (j : ℕ) (ξ : Plane) :
    minusLap ε (mu x.1 * field ε (inverseSym z x j) ξ) =
      mass x.1 * field ε (outputSym ε z x j) ξ := by
  funext y
  have h₀ := coordinate_action hx hz he j ξ 0 y
  have h₁ := coordinate_action hx hz he j ξ 1 y
  dsimp only at h₀ h₁
  rw [minusLap,mul_add,h₀,h₁,Pi.mul_apply,field,output_symbol hx hz,momentum_sq]
  change _ = mass x.1 y * (mode y ξ * (radialPower (j+2) (freq ε ξ) * _))
  simp only [probePoint,freq]
  ring

#print axioms field_action
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end


/-! Recover every graph row of the differential inverse from the
ordinary weak Fourier action. Then integrate the parametrix and apply
the left product calculus to the six prescribed tests. -/
noncomputable section
open Set MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff SchwartzMap Real InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {x : Sample} {Q : Quantizer} {ε c C B R : ℝ} {z : ℂ} {j n d k : ℕ}

theorem inverse_reads (hQ : WeakFourier Q d) (he : InRange ε) (hz : strip R z)
    (hR : 1 ≤ R) (hc : 0 < c) (hB : 0 < B) (hx : controlled c C B k x)
    (hd : 2*j+d ≤ k) : Reads ε (inverseSym z x j) (Bop Q ε z x j) := by
  obtain ⟨A,_,h⟩ := band_scaled_seminorm d (valid_bands j) (tPower_regular (j+2))
    (E:=2*j+1+d) le_rfl hd hc hB hR C
  exact read_of_seminorm hQ he (h z hz x hx)

theorem recovered_reads {b : Band} (hQ : WeakFourier Q d) (he : InRange ε) (hz : strip R z)
    (hR : 1 ≤ R) (hc : 0 < c) (hB : 0 < B) (hx : controlled c C B k x)
    (hd : 2*j+d ≤ k) (hv : valid j 0 b) :
    Reads ε (recovered j b z x) (Q ε (recovered j b z x)) := by
  obtain ⟨A,_,h⟩ := recovered_seminorm d hv (E:=2*j+1+d) le_rfl hd hc hB hR C
  exact read_of_seminorm hQ he (h z hz x hx)

theorem Reads.flip {a : Symbol} (hl : Linear Q) (he : InRange ε)
    (h : Reads ε a (Q ε a)) : Reads ε (-a) (Q ε (-a)) := by
  obtain ⟨A,hA⟩ := hl ε he.1
  rw [hA,map_neg,← hA]
  simpa only [neg_one_smul] using h.smul (-1)

theorem graph_combination {m : Plane → ℝ} {a f g t : Symbol} {A F G T : Op}
    (hL : WeakLaplace) (he : InRange ε) (ha : Reads ε a A)
    (hf : Reads ε f F) (hg : Reads ε g G) (ht : Reads ε t T)
    (hm : ContDiff ℝ ∞ m) (hv : ∀ y, c ≤ m y ∧ m y ≤ C)
    (hc : 0 < c) (hC : 0 < C)
    (h : ∀ ξ, minusLap ε (mu m * field ε a ξ) =
      mass m * field ε (z⁻¹ • ((f + ε • (g + ε • t)) + a) - a) ξ) :
    ∀ v, Graph m ε (A v) (z⁻¹ • ((F + ε • (G + ε • T)) v + A v) - A v) := by
  have hb := ((((hf.add ((hg.add (ht.real ε)).real ε)).add ha).smul z⁻¹).sub ha)
  intro v
  have hv' := graph_from_pairing hL he ha hb hm hv hc hC h v
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply] at hv'
  exact hv'

theorem all_rows (hL : WeakLaplace) (hq : Products Q) (hQ : WeakFourier Q d)
    (he : InRange ε) (hz : strip R z)
    (hR : 1 ≤ R) (hc : 0 < c) (hC : 0 < C) (hB : 0 < B) (hx : controlled c C B k x)
    (hd : 2*(j+2)+d ≤ k) : rowGraph Q ε z x j := by
  have h := valid_bands j
  have ha := inverse_reads hQ he hz hR hc hB hx (j:=j) (by omega)
  have hf : Reads ε (mainSym z x j) (Fop Q ε z x j) :=
    recovered_reads hQ he hz hR hc hB hx (by omega) h
  have hg : Reads ε (firstSym z x j) (Gop Q ε z x j) :=
    Reads.flip hq.linear he (recovered_reads hQ he hz hR hc hB hx (j:=j+1)
      (b:=firstBoth (bands j)) (by omega) ((h.first 0).add (h.first 1)))
  have ht : Reads ε (secondSym z x j) (Hop Q ε z x j) :=
    Reads.flip hq.linear he (recovered_reads hQ he hz hR hc hB hx (j:=j+2)
      (b:=secondBoth (bands j)) hd ((h.second 0).add (h.second 1)))
  exact graph_combination (z:=z) hL he ha hf hg ht hx.2.1.smooth hx.2.1.values hc hC
    (field_action hx.1 (abs_pos.mp hz.2.1) he j)

theorem physical_six (hG : ScalarGreen) (lq : Linear Q)
    (hl : Left Q) (hQ : WeakFourier Q d) (ht : BinaryTaylor Q j) :
    Spectral Q ∧ OrderedFormula := by
  have hq := ht.products lq
  apply spectral_and_six hG hq hl hQ ht.left
  intro n
  refine ⟨2*(n+2)+d,?_⟩
  intro c C B hc hC hB ε he R hR z hz x hx i hi
  exact all_rows weak_laplace hq hQ he hz hR hc hC hB hx (by omega)

theorem physical_static (hG : ScalarGreen) (lq : Linear Q)
    (hl : Left Q) (hQ : WeakFourier Q d) (ht : BinaryTaylor Q j) (g : Positive Q) :
    StaticFacts := by
  obtain ⟨hs,ho⟩ := physical_six hG lq hl hQ ht
  exact six_static hl (ht.products lq) hs ho.six g

theorem physical_rules (hG : ScalarGreen) (lq : Linear Q)
    (hl : Left Q) (hQ : WeakFourier Q d) (ht : BinaryTaylor Q j) (g : Positive Q) :
    Euclidean.Rules Q := by
  obtain ⟨hs,ho⟩ := physical_six hG lq hl hQ ht
  exact ⟨hl,ht.products lq,hs,ho.local_rules,g⟩

#print axioms physical_rules
#print axioms physical_six
#print axioms physical_static
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end

noncomputable section
open Filter Set
open scoped Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (Pair Kernel Op Cutoff Smoothing LimitUniqueness Trajectory
  PropagationInput RapidOn separatedAt separated_flow_rapid)
open Helmholtz.P1S4Resolvent (operator)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.StaticConstruction.Standard.Fixed (Left)
open Helmholtz.StaticConstruction.Standard.Fixed.Euclidean
open Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
open Helmholtz.Nontrapping.ShellGain.Arc (motion_of_smooth)
open Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano (linearPeano)
namespace Helmholtz.Main.Evaluation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2048

/-- Lemma 4.2. A single actual flow works for all cutoffs and every
time schedule. Only uniqueness for limiting positive-energy rays is
assumed, precisely as in the statement of the propagation lemma. -/
theorem physical_propagation {Q : Quantizer} {d j : ℕ}
    (hG : ScalarGreen) (lq : Linear Q) (hl : Left Q)
    (hQ : WeakFourier Q d) (ht : BinaryTaylor Q j) (g : Positive Q)
    (H : DiskScale.LaplaceInterior) (E : DiskScale.LocalEmbedding)
    {m : ℝ → Plane → ℝ} (hs : Smoothing m) (hu : LimitUniqueness m) :
    ∃ Ψ : ℝ → ℝ → Pair → Pair,
      (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z)) ∧
      ∀ (b d : Kernel) (B D : ℝ → Op), Cutoff b B → Cutoff d D →
      ∀ χ : ℝ → ℝ, Profile χ → ∀ S : Set Pair, IsCompact S →
      ∀ T ε : ℝ, 0 < T → 0 < ε →
      ∃ U W, PropagationInput m Ψ (operator m χ) U W b d B D χ S T ε ∧
        ∀ t : ℝ → ℝ, (∀ᶠ h in 𝓝[>] (0:ℝ), |t h| ≤ T ∧ separatedAt m Ψ b d χ ε h (t h)) →
          RapidOn (fun h => W h (t h)) S := by
  obtain ⟨motion⟩ := motion_of_smooth linearPeano hs hu
  refine ⟨motion.flow,motion.solves,?_⟩
  intro b d B D hb hd χ hχ S hS T ε hT he
  obtain ⟨U,W,h⟩ := lemma_4_2 (physical_static hG lq hl hQ ht g)
    (DiskScale.physical_interior H E).1 hs hu motion.flow motion.solves hb hd hχ hS hT he
  refine ⟨U,W,h,?_⟩
  intro t ht
  exact separated_flow_rapid h.2.2.2.2.2.2.2.2.2.2.2.2 ht

#print axioms physical_propagation
end Helmholtz.Main.Evaluation
end

