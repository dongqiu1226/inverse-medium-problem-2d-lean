import CompactInterior
import B8Interior
import HourFEnergy
import HourFWeakShift
import HourFReadout

/-! Quantitative disk jets. The local Poisson estimate is already a
field of ClassicalFacts. Its disk and the comap disk use the same L² norm.
Only a polynomial bound on weak derivatives is needed for localization. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
open Helmholtz.HourD Helmholtz.Direct.Comparison
open Helmholtz.Concentration (basisVec)
open Helmholtz.Nontrapping (chart)
open Helmholtz.Direct.Cut (Space)
namespace Helmholtz.Instability.P1HS.Cone.PhysicalPropagation
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace
open WFC1.RigidStrip
set_option maxHeartbeats 3200000
local notation "X" => Waves area

variable {t : ℕ → ℝ} {u g : ℕ → X} {M : Model ℂ}

/-- The scale need not be bounded by one during the initial segment. -/
theorem add_growth {E : Type} [NormedAddCommGroup E] {x y : ℕ → E}
    (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop (𝓝 0))
    (hx : Moderate t x) (hy : Moderate t y) : Moderate t (fun i => x i + y i) := by
  obtain ⟨m,C,hC,h₁⟩ := hx
  obtain ⟨n,D,hD,h₂⟩ := hy
  refine ⟨m+n,C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h₁,h₂,ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hj hs
  have h := hp i
  have hb (j : ℕ) (hj : j ≤ m+n) : (t i ^ j)⁻¹ ≤ (t i^(m+n))⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_of_le_one h.le hs.le hj)
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (hi.trans (mul_le_mul_of_nonneg_left (hb m (by omega)) hC))
    (hj.trans (mul_le_mul_of_nonneg_left (hb n (by omega)) hD)))

theorem two_growth (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop (𝓝 0))
    (hx : Moderate t u) : Moderate t (fun i => -(((t i)^2:ℝ):ℂ) • u i) := by
  obtain ⟨m,C,hC,H⟩ := hx
  refine ⟨m,C,hC,?_⟩
  filter_upwards [H,ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hs
  rw [norm_smul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hp i).le hs.le)).trans hi

theorem inv_growth (hp : ∀ i, 0 < t i) (hx : Moderate t u) :
    Moderate t (fun i => ((t i:ℂ)^2)⁻¹ • u i) := by
  obtain ⟨m,C,hC,H⟩ := hx
  refine ⟨m+2,C,hC,?_⟩
  filter_upwards [H] with i hi
  rw [norm_smul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hp i).le]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ((t i)^2)⁻¹)).trans_eq ?_
  rw [pow_add,mul_inv_rev]
  ring

open Source
theorem lift_norm (v : X) : ‖Source.LocalGraph.lift v‖ = ‖v‖ := by
  have h : ‖Source.LocalGraph.lift v‖^2 = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← plane_energy v]
    apply integral_congr_ae
    filter_upwards [(extend_plane_mem v).coeFn_toLp] with z hz
    rw [real_inner_self_eq_norm_sq]
    exact congrArg (fun a : ℂ => ‖a‖^2) hz
  nlinarith [norm_nonneg (Source.LocalGraph.lift v),norm_nonneg v]

theorem pull_norm (v : Space) : ‖Source.LocalGraph.pull v‖ ≤ ‖v‖ := by
  have hr : ∀ᵐ z : Helmholtz.Data.Plane, ‖z‖ ≤ 4 →
      extendPlane (Source.LocalGraph.pull v) z = v z := by
    apply lift_ae_disk
    filter_upwards [(Source.LocalGraph.pull_mem v).coeFn_toLp] with z hz
    rw [extend_plane_val]
    exact hz
  rw [← lift_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hr,(extend_plane_mem (Source.LocalGraph.pull v)).coeFn_toLp] with z hz he
  change ‖Source.LocalGraph.lift (Source.LocalGraph.pull v) z‖ ≤ ‖v z‖
  rw [show Source.LocalGraph.lift (Source.LocalGraph.pull v) z =
      extendPlane (Source.LocalGraph.pull v) z from he]
  rcases le_or_gt ‖z‖ 4 with h|h
  · rw [hz h]
  rw [extend_plane_zero _ h,norm_zero]
  exact norm_nonneg _

theorem jet_pair {ρ : ℝ} {v w : X} {s A : ℝ} (hs : 0 < s)
    (hw : Weak insertTest (freeDifferential s) (baseOp area coordinates M) v w)
    (hr : ρ < 4)
    (estimate : ∀ f g : Space, InGraph 4 f g → WeakTwo ρ f (A*(‖f‖+‖g‖))) :
    ∃ a b : X, DerivativeOn (Metric.ball (0:ℂ) ρ) v a 1 ∧
      DerivativeOn (Metric.ball (0:ℂ) ρ) v b Complex.I ∧
      ‖a‖ + ‖b‖ ≤ A * (‖v‖ + ‖((s:ℂ)^2)⁻¹ • (v + baseOp area coordinates M v + w)‖) := by
  obtain ⟨_,D,Q,hD,_,bound⟩ := estimate _ _ (Source.LocalGraph.lifted_graph hs hw)
  have h₀ : chart (basisVec 0) = 1 := by
    apply chart.symm.injective
    rw [chart.symm_apply_apply]
    ext i
    fin_cases i
    · change (1:ℝ) = (1:ℂ).re
      simp
    · change (0:ℝ) = (1:ℂ).im
      simp
  have h₁ : chart (basisVec 1) = Complex.I := by
    apply chart.symm.injective
    rw [chart.symm_apply_apply]
    ext i
    fin_cases i
    · change (0:ℝ) = Complex.I.re
      simp
    · change (1:ℝ) = Complex.I.im
      simp
  have hd (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) ρ) : ‖z‖ < ρ := by simpa using hz
  refine ⟨Source.LocalGraph.pull (D 0),Source.LocalGraph.pull (D 1),?_,?_,?_⟩
  · rw [← h₀]
    exact Source.LocalGraph.derivative_back hr hd 0 (V:=D 0) (hD 0)
  · rw [← h₁]
    exact Source.LocalGraph.derivative_back hr hd 1 (V:=D 1) (hD 1)
  rw [norm_smul,lift_norm,lift_norm] at bound
  rw [norm_smul]
  refine (add_le_add (pull_norm _) (pull_norm _)).trans (le_trans ?_ bound)
  unfold jetNorm
  linarith only [disk_nonneg ρ (Source.LocalGraph.lift v),
    norm_nonneg (Q 0 0),norm_nonneg (Q 0 1),norm_nonneg (Q 1 0),norm_nonneg (Q 1 1)]

theorem disk_jets (poisson : PoissonInteriorL2) {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 4)
    (ht : ∀ i, 0 < t i) (hz : Tendsto t atTop (𝓝 0))
    (hu : Moderate t u) (hg : Moderate t g)
    (hw : ∀ i, Weak insertTest (freeDifferential (t i)) (baseOp area coordinates M)
      (u i) (g i)) :
    ∃ a b : ℕ → X, (∀ i, DerivativeOn (Metric.ball (0:ℂ) ρ) (u i) (a i) 1) ∧
      (∀ i, DerivativeOn (Metric.ball (0:ℂ) ρ) (u i) (b i) Complex.I) ∧
      Moderate t a ∧ Moderate t b := by
  obtain ⟨A,hA,hs⟩ := poisson ρ 4 hp hr
  choose a b ha hb hd using fun i => jet_pair (ht i) (hw i) hr hs
  have hdata := add_growth ht hz (add_growth ht hz hu (mod_op ht hu (baseOp area coordinates M))) hg
  have hbnd := add_growth ht hz (mod_norm hu) (mod_norm (inv_growth ht hdata))
  obtain ⟨l,C,hC,h⟩ := hbnd
  refine ⟨a,b,ha,hb,⟨l,A*C,by positivity,?_⟩,⟨l,A*C,by positivity,?_⟩⟩
  · filter_upwards [h] with i hi
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hi
    rw [mul_assoc]
    exact (le_add_of_nonneg_right (norm_nonneg (b i))).trans
      ((hd i).trans (mul_le_mul_of_nonneg_left hi hA.le))
  filter_upwards [h] with i hi
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hi
  rw [mul_assoc]
  exact (le_add_of_nonneg_left (norm_nonneg (a i))).trans
    ((hd i).trans (mul_le_mul_of_nonneg_left hi hA.le))

#print axioms lift_norm
#print axioms pull_norm
#print axioms disk_jets

/- HourFWeakCut works on the fixed disk of radius 3. Here the
trajectory can approach radius 4, so localize on an arbitrary open
subdisk instead. Use the same weak product identity and forcing. -/
namespace Subdisk
open InnerProductSpace Laplacian
variable {V : Set ℂ} (hd : V ⊆ Metric.ball (0:ℂ) 4)
    {φ : C(ℂ,ℝ)}

def test (hd : V ⊆ Metric.ball (0:ℂ) 4) (hs : ContDiff ℝ ∞ φ)
    (hh : tsupport φ ⊆ V) (g : SmoothPlane) : CompactTest :=
  ⟨⟨cplx φ * (g.val : ℂ → ℂ),(cplx_smooth hs).continuous.mul g.val.continuous⟩,
    (cplx_smooth hs).mul g.property,by
      intro z hz
      have h : φ z = 0 := by
        by_contra hn
        have he := hd (hh (subset_tsupport _ hn))
        rw [Metric.mem_ball,dist_zero_right] at he
        exact hz.not_ge he.le
      change (φ z:ℂ) * g.val z = 0
      rw [h,Complex.ofReal_zero,zero_mul]⟩

theorem support (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ V) (g : SmoothPlane) :
    tsupport (test hd hs hh g).val ⊆ V := by
  apply Subset.trans _ hh
  apply closure_mono
  intro z hz
  change (φ z:ℂ) * g.val z ≠ 0 at hz
  exact fun he => hz (by rw [he,Complex.ofReal_zero,zero_mul])

theorem insert (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ V) (g : SmoothPlane) :
    insertTest (test hd hs hh g) = spatial φ (projectSmooth g) := by
  rw [spatial,projectSmooth,pointwise_embed]
  rfl

def side (hd : V ⊆ Metric.ball (0:ℂ) 4) (hs : ContDiff ℝ ∞ φ)
    (hh : tsupport φ ⊆ V) (g : SmoothPlane) (e : ℂ) :=
  test hd (dcut_smooth hs e) ((tsupport_fderiv_apply_subset ℝ e).trans hh) g

theorem product (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ V)
    (g : SmoothPlane) (s : ℝ) :
    freeDifferential s (test hd hs hh g) = spatial φ (freeTrace s g) +
      ((s^2:ℝ):ℂ) • (spatial (lapCut φ hs) (projectSmooth g) -
        (2:ℂ) • (testDiff (side hd hs hh g 1) 1 +
          testDiff (side hd hs hh g Complex.I) Complex.I)) := by
  unfold freeDifferential freeTrace spatial projectSmooth testDiff
  rw [pointwise_embed,pointwise_embed,← map_add,← map_smul,← map_sub,← map_smul,← map_add]
  apply congrArg (embed area)
  apply ContinuousMap.ext
  intro z
  let x := coordinates z
  change kinetic s (cplx φ * (g.val : ℂ → ℂ)) x =
    cplx φ x * kinetic s g.val x + ((s^2:ℝ):ℂ) •
      (cplx (lapCut φ hs) x * g.val x - (2:ℂ) •
        (diff 1 (cplx (derivCut φ hs 1) * (g.val : ℂ → ℂ)) x +
          diff Complex.I (cplx (derivCut φ hs Complex.I) * (g.val : ℂ → ℂ)) x))
  rw [kinetic_product (cplx_smooth hs) g.property,lap_cplx hs,diff_cplx hs,diff_cplx hs,
    Complex.real_smul]
  rfl

theorem by_parts (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ V)
    (f : SmoothPlane) {e : ℂ} {u a : X} (ha : DerivativeOn V u a e) :
    inner ℂ (testDiff (side hd hs hh f e) e) u =
      -inner ℂ (projectSmooth f) (spatial (derivCut φ hs e) a) := by
  have he := ha (side hd hs hh f e)
    (support hd (dcut_smooth hs e) ((tsupport_fderiv_apply_subset ℝ e).trans hh) f)
  have hi : insertTest (side hd hs hh f e) = spatial (derivCut φ hs e) (projectSmooth f) :=
    insert hd (dcut_smooth hs e) ((tsupport_fderiv_apply_subset ℝ e).trans hh) f
  rw [hi,← adjoint_inner_right,spatial_self] at he
  exact neg_eq_iff_eq_neg.mp he.symm

include hd in
theorem test_equation {s : ℝ} {u g a b : X}
    (hw : Weak insertTest (freeDifferential s) (baseOp area coordinates M) u g)
    (ha : DerivativeOn V u a 1) (hb : DerivativeOn V u b Complex.I)
    (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ V) (f : SmoothPlane) :
    inner ℂ (freeTrace s f) (spatial φ u) =
      inner ℂ (projectSmooth f) (forcing M s hs u g a b) := by
  have he := hw (test hd hs hh f)
  rw [differential,inner_sub_left,← adjoint_inner_right,self_base,insert,
    ← adjoint_inner_right,spatial_self,← adjoint_inner_right,spatial_self,
    product,inner_add_left,← adjoint_inner_right,spatial_self,
    inner_smul_left,Complex.conj_ofReal,inner_sub_left,← adjoint_inner_right,spatial_self,
    inner_smul_left,map_ofNat,inner_add_left,by_parts hd hs hh f ha,by_parts hd hs hh f hb] at he
  rw [WFC1.RigidStrip.forcing,inner_sub_right,map_add,inner_add_right,inner_smul_right,inner_add_right,
    inner_smul_right,inner_add_right]
  linear_combination he

theorem forcing_bound {a b : ℕ → X} (M : Model ℂ) (ht : ∀ i, 0 < t i)
    (hz : Tendsto t atTop (𝓝 0)) (hu : Moderate t u) (hg : Moderate t g)
    (ha : Moderate t a) (hb : Moderate t b) (hs : ContDiff ℝ ∞ φ) :
    Moderate t (fun i => forcing M (t i) hs (u i) (g i) (a i) (b i)) := by
  have lhs := mod_op ht (add_growth ht hz hg (mod_op ht hu (baseOp area coordinates M)))
    (spatial φ)
  have grad := add_growth ht hz (mod_op ht ha (spatial (derivCut φ hs 1)))
    (mod_op ht hb (spatial (derivCut φ hs Complex.I)))
  have rhs := two_growth ht hz (add_growth ht hz (mod_op ht hu (spatial (lapCut φ hs)))
    (add_growth ht hz grad grad))
  simpa only [WFC1.RigidStrip.forcing,two_smul,neg_smul,sub_eq_add_neg] using add_growth ht hz lhs rhs

end Subdisk

/- The remaining analytic input is formulated on the whole plane.
There is no boundary, no cutoff and no particular lens in this rule. -/
open WFC1

def planeSample (φ : C(ℂ,ℝ)) (s : ℝ) (ξ : ℂ) (v : GlobalWave) :=
  ∫ z : ℂ, v z * conj ((φ z:ℂ) *
    Complex.exp (((inner ℝ z ξ / s : ℝ):ℂ) * Complex.I))

def planeSilent (t : ℕ → ℝ) (v : ℕ → GlobalWave) (x : ℂ × ℂ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Function.support φ ⊆ Metric.ball x.1 r →
    ∀ d : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ ξ ∈ Metric.ball x.2 r,
      ‖planeSample φ (t i) ξ (v i)‖ ≤ C * t i ^ d

def wholeWeak (q : ℂ → ℝ) (s : ℝ) (v f : GlobalWave) :=
  ∀ ψ : SmoothPlane, HasCompactSupport ψ.val →
    (∫ z : ℂ, v z * conj (kinetic s ψ.val z)) =
      ∫ z : ℂ, (f z + (q z:ℂ) * v z) * conj (ψ.val z)

structure PlaneEquation (q : ℂ → ℝ) (t : ℕ → ℝ) (v f : ℕ → GlobalWave) : Prop where
  positive : ∀ i, 0 < t i
  decreasing : StrictAnti t
  tends : Tendsto t atTop (𝓝 0)
  solution : Moderate t v
  source : Moderate t f
  weak : ∀ i, wholeWeak q (t i) (v i) (f i)

structure PlaneTheory : Prop where
  elliptic : ∀ {q : ℂ → ℝ} {t v f}, ContDiff ℝ ∞ q → HasCompactSupport q →
    PlaneEquation q t v f → ∀ x : ℂ × ℂ, principal q x ≠ 0 →
      planeSilent t f x → planeSilent t v x
  transport : ∀ {q : ℂ → ℝ} {t v f}, ContDiff ℝ ∞ q → HasCompactSupport q →
    (∀ x, principal q x = 0 → field q x ≠ 0) →
    PlaneEquation q t v f → ∀ (γ : ℝ → ℂ × ℂ) (a b : ℝ), a ≤ b →
    (∀ s ∈ Icc a b, HasDerivAt γ (field q (γ s)) s) →
    (∀ s ∈ Icc a b, principal q (γ s) = 0 ∧ planeSilent t f (γ s)) →
      (planeSilent t v (γ a) ↔ planeSilent t v (γ b))

theorem paired_integral (u v : X) (L : ℂ → ℂ → ℂ → ℂ) (hz : ∀ z, L z 0 0 = 0) :
    (∫ z : ℂ, L z (zeroExtend u z) (zeroExtend v z)) =
      ∫ z, L (coordinates z) (u z) (v z) ∂area := by
  let F := fun z => L z (extendDisk u z) (extendDisk v z)
  have h : (∫ z : ℂ, L z (zeroExtend u z) (zeroExtend v z)) = ∫ z, F z := by
    apply integral_congr_ae
    filter_upwards [(extend_L2 u).coeFn_toLp,(extend_L2 v).coeFn_toLp] with z hu hv
    rw [show zeroExtend u z = extendDisk u z from hu,show zeroExtend v z = extendDisk v z from hv]
  have outside (z) (ho : z ∉ Metric.closedBall (0:ℂ) 4) : F z = 0 := by
    simp only [F,extendDisk,dif_neg ho,hz]
  have hc : (∫ z, F z) = ∫ z, F (coordinates z) ∂area := by
    rw [← coord_embed.measurableEmbedding.integral_map F,coord_area,
      setIntegral_eq_integral_of_forall_compl_eq_zero outside]
  rw [h,hc]
  simp only [F,extend_at]

theorem sample_match (φ : C(ℂ,ℝ)) (s : ℝ) (ξ : ℂ) (u : X) :
    planeSample φ s ξ (zeroExtend u) = sample φ s ξ u := by
  let L := fun (z a _ : ℂ) => a * conj ((φ z:ℂ) *
    Complex.exp (((inner ℝ z ξ / s : ℝ):ℂ) * Complex.I))
  refine (paired_integral u u L (fun _ => zero_mul _)).trans ?_
  rw [sample,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embed_ae area (probe φ s ξ)] with z hz
  rw [hz,RCLike.inner_apply]
  rfl

theorem silent_match (x : ℂ × ℂ) :
    planeSilent t (fun i => zeroExtend (u i)) x ↔ silent t u x := by
  simp only [planeSilent,silent,sample_match]

theorem whole_of_trace {v f : X} {s : ℝ}
    (w : ∀ ψ : SmoothPlane, inner ℂ (freeTrace s ψ) v =
      inner ℂ (projectSmooth ψ) (f + baseOp area coordinates M v)) :
    wholeWeak M.r s (zeroExtend v) (zeroExtend f) := by
  intro ψ _
  let L := fun (z a _ : ℂ) => a * conj (kinetic s ψ.val z)
  let R := fun (z a b : ℂ) => (a + (M.r z : ℂ) * b) * conj (ψ.val z)
  refine (paired_integral v v L (fun _ => zero_mul _)).trans
    (Eq.trans ?_ (paired_integral f v R (fun z => by simp [R])).symm)
  have he := w ψ
  rw [L2.inner_def,L2.inner_def] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [embed_ae area ((freeSmooth s ψ).comp coordinates)] with z hz
    rw [freeTrace,hz,RCLike.inner_apply]
    rfl
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f (baseOp area coordinates M v),
    pointwise_ae area (baseValue coordinates M) v,embed_ae area (ψ.val.comp coordinates)]
    with z ha hb hc
  rw [projectSmooth,hc,ha,Pi.add_apply,baseOp,hb,RCLike.inner_apply]
  rfl

theorem silent_congr {V : Set ℂ} (ho : IsOpen V) {x : ℂ × ℂ} (hx : x.1 ∈ V)
    (he : ∀ i, ∀ᵐ z ∂area, coordinates z ∈ V → u i z = g i z) :
    silent t u x ↔ silent t g x := by
  have hd : silent t (fun i => u i - g i) x := by
    apply silent_on ho hx
    intro i
    filter_upwards [he i,Lp.coeFn_sub (u i) (g i)] with z hz hs
    intro h
    rw [hs,Pi.sub_apply,hz h,sub_self]
  have hr : silent t (fun i => g i - u i) x := by
    apply silent_on ho hx
    intro i
    filter_upwards [he i,Lp.coeFn_sub (g i) (u i)] with z hz hs
    intro h
    rw [hs,Pi.sub_apply,hz h,sub_self]
  constructor
  · intro h
    simpa only [sub_sub_cancel] using silent_sub h hd
  intro h
  simpa only [sub_sub_cancel] using silent_sub h hr

theorem local_plane (poisson : PoissonInteriorL2)
    {K : Set ℂ} (hc : IsCompact K) (hne : K.Nonempty) (hK : K ⊆ Metric.ball (0:ℂ) 4)
    (ht : ∀ i, 0 < t i) (ha : StrictAnti t) (hz : Tendsto t atTop (𝓝 0))
    (hu : Moderate t u) (hg : Moderate t g)
    (hw : ∀ i, Weak insertTest (freeDifferential (t i)) (baseOp area coordinates M)
      (u i) (g i)) :
    ∃ v f, PlaneEquation M.r t v f ∧ ∀ x : ℂ × ℂ, x.1 ∈ K →
      (planeSilent t v x ↔ silent t u x) ∧ (planeSilent t f x ↔ silent t g x) := by
  obtain ⟨z,hzK,hh⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
  let ρ := (‖z‖+4)/2
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ < 4 := by
    have h : ‖z‖ < 4 := by simpa using hK hzK
    unfold ρ
    linarith
  have hk : K ⊆ Metric.ball (0:ℂ) ρ := by
    intro y hy
    rw [Metric.mem_ball,dist_zero_right]
    have h : ‖y‖ ≤ ‖z‖ := hh hy
    unfold ρ at hr' ⊢
    linarith
  have hsub : Metric.ball (0:ℂ) ρ ⊆ Metric.ball (0:ℂ) 4 :=
    Metric.ball_subset_ball hr'.le
  obtain ⟨φ,hs,_,hφ,h₁⟩ := RigidStrip.Surface.base_plateau hc Metric.isOpen_ball hk
  obtain ⟨a,b,da,db,ma,mb⟩ := disk_jets poisson hr hr' ht hz hu hg hw
  let v := fun i => spatial φ (u i)
  let w := fun i => forcing M (t i) hs (u i) (g i) (a i) (b i)
  let f := fun i => w i - baseOp area coordinates M (v i)
  have mv : Moderate t v := mod_op ht hu (spatial φ)
  have mw : Moderate t w := Subdisk.forcing_bound M ht hz hu hg ma mb hs
  have mf : Moderate t f := by
    simpa only [f,sub_eq_add_neg,_root_.neg_apply] using
      add_growth ht hz mw (mod_op ht mv (-(baseOp area coordinates M)))
  refine ⟨fun i => zeroExtend (v i),fun i => zeroExtend (f i),
    ⟨ht,ha,hz,mod_dom mv (fun _ => (extend_norm _).le),
      mod_dom mf (fun _ => (extend_norm _).le),?_⟩,?_⟩
  · intro i
    apply whole_of_trace (M:=M)
    intro ψ
    rw [show f i + baseOp area coordinates M (v i) = w i from sub_add_cancel _ _]
    exact Subdisk.test_equation hsub (hw i) (da i) (db i) hs hφ ψ
  intro x hx
  obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp (show {y | φ y = 1} ∈ 𝓝 x.1 from h₁ _ hx)
  have one (y) (hy : y ∈ V) : φ y = 1 := hV hy
  have hloc (i) := forcing_on ho M (t i) hs one (u i) (g i) (a i) (b i)
  rw [silent_match,silent_match]
  constructor
  · exact silent_congr ho hxV fun i => (hloc i).mono fun _ h hy => (h hy).1
  apply silent_congr ho hxV
  intro i
  filter_upwards [hloc i,Lp.coeFn_sub (w i) (baseOp area coordinates M (v i)),
    pointwise_ae area (baseValue coordinates M) (v i)] with y h hy hb
  intro hmem
  obtain ⟨h₀,h₂⟩ := h hmem
  change v i y = u i y at h₀
  change w i y = _ at h₂
  change baseOp area coordinates M (v i) y = _ at hb
  change (w i - baseOp area coordinates M (v i)) y = g i y
  rw [hy,Pi.sub_apply,h₂,hb,h₀]
  exact add_sub_cancel_right _ _

theorem Equation.transfer {q : ℂ → ℝ} {hq : ContDiff ℝ ∞ q} (e : Equation q hq t u g)
    (poisson : PoissonInteriorL2) (hs : HasCompactSupport q) {K : Set ℂ}
    (hc : IsCompact K) (hne : K.Nonempty) (hK : K ⊆ Metric.ball (0:ℂ) 4) :
    ∃ v f, PlaneEquation q t v f ∧ ∀ x : ℂ × ℂ, x.1 ∈ K →
      (planeSilent t v x ↔ silent t u x) ∧ (planeSilent t f x ↔ silent t g x) := by
  let M : Model ℂ := ⟨q,fun _ => 0,0,by simp,hq,hs,contDiff_const,
    HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)⟩
  exact local_plane (M:=M) poisson hc hne hK e.positive e.anti e.zero e.solution e.source e.weak

theorem PlaneTheory.compact (p : PlaneTheory) (poisson : PoissonInteriorL2) : CompactTheory := by
  constructor
  · intro q hq t u g hs _ e x hx hp hg
    obtain ⟨v,f,he,ht⟩ := e.transfer poisson hs isCompact_singleton (singleton_nonempty x.1)
      (singleton_subset_iff.mpr (by simpa using hx))
    obtain ⟨hv,hf⟩ := ht x (mem_singleton _)
    exact hv.mp (p.elliptic hq hs he x hp (hf.mpr hg))
  intro q hq t u g hs _ pos e γ a b hab hd reg
  let K := (fun s => (γ s).1) '' Icc a b
  have hc : IsCompact K := isCompact_Icc.image_of_continuousOn
    (fun s h => (hd s h).continuousAt.fst.continuousWithinAt)
  have hK : K ⊆ Metric.ball (0:ℂ) 4 := by
    rintro _ ⟨s,h,rfl⟩
    simpa using (reg s h).1
  have hp (x) (hx : principal q x = 0) : field q x ≠ 0 := by
    have h : ‖x.2‖^2 = 1 + q x.1 := sub_eq_zero.mp hx
    intro he
    have hzero : (2:ℝ) • x.2 = 0 := congrArg Prod.fst he
    have hz : x.2 = 0 := (smul_eq_zero.mp hzero).resolve_left (by norm_num)
    rw [hz,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at h
    exact (pos x.1).ne h
  obtain ⟨v,f,he,ht⟩ := e.transfer poisson hs hc ((nonempty_Icc.mpr hab).image _) hK
  have rel (s) (h : s ∈ Icc a b) := ht (γ s) (mem_image_of_mem _ h)
  rw [← (rel a (left_mem_Icc.mpr hab)).1,← (rel b (right_mem_Icc.mpr hab)).1]
  exact p.transport hq hs hp he γ a b hab hd fun s h =>
    ⟨(reg s h).2.1,(rel s h).2.mpr (reg s h).2.2.2⟩

theorem PlaneTheory.interior (p : PlaneTheory) {H : Helmholtz.Radial.Profile}
    (c : ClassicalFacts H) : InteriorTheory := (p.compact c.poisson).interior

#print axioms paired_integral
#print axioms whole_of_trace
#print axioms Equation.transfer
#print axioms PlaneTheory.interior
end Helmholtz.Instability.P1HS.Cone.PhysicalPropagation
end
