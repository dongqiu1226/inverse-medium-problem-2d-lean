import HelmholtzDifference
import Helmholtz.P1S4Short
import Helmholtz.P1S4DTruncate
import Helmholtz.P1S4Zoom
import FinishAGraph
import CommonDisk
import ScMedia
import WFA1Laplace
import CnWeakProduct
import Helmholtz.P1S4Composition
import FinishADiskJet







/-! Uniform disk estimates for the fields in the Stone representation.
First transfer the actual distributional equation with test functions
on the full plane. In particular, there is no radiation condition on u. -/
noncomputable section
namespace Helmholtz.Main.Evaluation.DiskScale
open MeasureTheory Set Filter
open scoped ContDiff Topology
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State)
open Helmholtz.P1S4Local (zoom zoom_order affine_int affine_ae affine_integral unit unit_ae)
open Helmholtz.Concentration.LocalResolvent (Wave Density lap testAction equation)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)

variable {x y : Plane} {r k h R S : ℝ} {u φ : Wave} {q : Density} {v : State}

def pull {E : Type*} (x : Plane) (r : ℝ) (u : Plane → E) (z : Plane) := u (x+r • z)

theorem pull_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (hf : ContDiff ℝ ∞ f) (x : Plane) (r : ℝ) :
    ContDiff ℝ ∞ (pull x r f) :=
  hf.comp (show ContDiff ℝ ∞ (fun z : Plane => x+r • z) by fun_prop)

theorem pull_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (hf : ContDiff ℝ ∞ f) (x : Plane) (r : ℝ) :
    fderiv ℝ (pull x r f) = r • pull x r (fderiv ℝ f) := by
  funext z
  let A := r • ContinuousLinearMap.id ℝ Plane
  have ha : HasFDerivAt (fun w => x+r • w) A z := A.hasFDerivAt.const_add x
  have hd := ((hf.differentiable (by simp) _).hasFDerivAt.comp z ha).fderiv
  change fderiv ℝ (f ∘ (fun w => x+r • w)) z = _
  rw [hd]
  ext w
  simp [A,pull]

theorem pull_laplace (hφ : ContDiff ℝ ∞ φ) (x : Plane) (r : ℝ) (z : Plane) :
    lap (pull x r φ) z = (r:ℂ)^2 * lap φ (x+r • z) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have he := (((pull_diff hd x r).differentiable (by simp) z).hasFDerivAt.const_smul r).fderiv
  unfold lap
  rw [pull_fderiv hφ,he,pull_fderiv hd,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Pi.smul_apply,ContinuousLinearMap.smul_apply,pull,Complex.real_smul]
  ring

def inverseOrigin (x : Plane) (r : ℝ) := -(r⁻¹ • x)

theorem back (x z : Plane) (hr : 0 < r) :
    inverseOrigin x r + r⁻¹ • (x+r • z) = z := by
  rw [inverseOrigin,smul_add,inv_smul_smul₀ hr.ne',neg_add_cancel_left]

theorem forth (x z : Plane) (hr : 0 < r) :
    x + r • (inverseOrigin x r + r⁻¹ • z) = z := by
  rw [inverseOrigin,smul_add,smul_neg,smul_inv_smul₀ hr.ne',smul_inv_smul₀ hr.ne',
    add_neg_cancel_left]

theorem test_pull (hφ : ContDiff ℝ ∞ φ) (x : Plane) (hr : 0 < r)
    (k : ℝ) (q : Density) (z : Plane) :
    testAction (1/k) q (pull (inverseOrigin x r) r⁻¹ φ) (x+r • z) =
      testAction (1/(r*k)) (zoom q x r) φ z := by
  simp only [testAction,pull_laplace hφ,pull,back x z hr,zoom]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem equation_pull (hu : equation (1/k) q u 0) (x : Plane) (hr : 0 < r) :
    equation (1/(r*k)) (zoom q x r) (pull x r u) 0 := by
  intro φ hd hs
  let ψ := pull (inverseOrigin x r) r⁻¹ φ
  have hp : HasCompactSupport ψ := by
    have hc : Continuous (fun z : Plane => x+r • z) := by fun_prop
    apply HasCompactSupport.of_support_subset_isCompact (hs.isCompact.image hc)
    intro z hz
    exact ⟨_,subset_tsupport φ (show φ (inverseOrigin x r+r⁻¹ • z) ≠ 0 from hz),forth x z hr⟩
  obtain ⟨hi,h₀⟩ := hu ψ (pull_diff hd _ _) hp
  have he : (fun z => pull x r u z * testAction (1/(r*k)) (zoom q x r) φ z) =
      fun z => u (x+r • z) * testAction (1/k) q ψ (x+r • z) := by
    funext z
    rw [show ψ = pull (inverseOrigin x r) r⁻¹ φ from rfl,test_pull hd x hr]
    rfl
  rw [he]
  refine ⟨affine_int x hr hi,?_⟩
  rw [affine_integral x hr (fun z => u z * testAction (1/k) q ψ z),h₀]
  simp

/-- The unitary Jacobian contributes exactly one inverse power in
two dimensions. No spatial regularity of the restriction is used. -/
theorem disk_vector {ρ : ℝ} (hx : ‖x‖ + r*ρ < S) (hr : 0 < r)
    (hv : ∀ᵐ y : Plane, v y = (ball S).indicator u y) :
    ∃ w : State, ‖w‖ = r⁻¹*‖v‖ ∧
      ∀ᵐ z : Plane, ‖z‖ ≤ ρ → w z = pull x r u z := by
  let w := ((r:ℂ)⁻¹) • unit x hr v
  refine ⟨w,?_,?_⟩
  · rw [show w = ((r:ℂ)⁻¹) • unit x hr v from rfl,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg hr.le,LinearIsometryEquiv.norm_map]
  filter_upwards [Lp.coeFn_smul ((r:ℂ)⁻¹) (unit x hr v),unit_ae x hr v,affine_ae x hr hv]
    with z ha hb hc hz
  have hm : x+r • z ∈ ball S := by
    apply mem_ball.mpr
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hr.le)).trans_lt hx
  change (((r:ℂ)⁻¹) • unit x hr v : State) z = _
  rw [ha,Pi.smul_apply,smul_eq_mul,hb,hc,indicator_of_mem hm,
    inv_mul_cancel_left₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)]
  rfl

#print axioms equation_pull
#print axioms disk_vector
end Helmholtz.Main.Evaluation.DiskScale
end



/-! The only residual input is scalar interior regularity on a fixed
ball for a bounded frequency. We track the spatial derivative orders
and the dimension-two volume factor separately. -/
noncomputable section
namespace Helmholtz.Main.Evaluation.DiskScale
open MeasureTheory Set Filter
open scoped ContDiff Topology
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State)
open Helmholtz.P1S4Local (zoom zoom_order cutoff cutoff_zero bump)
open Helmholtz.Concentration.LocalResolvent (Wave Density equation)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)

def weighted (q : Density) (u : Wave) (z : Plane) : ℂ := (Real.sqrt (q z) : ℂ)*u z

/-- Classical local estimate in fixed coordinates. The coefficient
derivatives are bounded on the unit ball and the L² input is only
prescribed on the ball of radius ρ. -/
def UnitInterior :=
  ∀ j : ℕ, ∃ r : ℕ, ∀ c C b B ρ : ℝ, 0 < c → 0 < C → 0 < b → 0 < B →
    0 < ρ → ρ ≤ 1 → ∃ D > (0:ℝ), ∀ k : ℝ, 0 < k → k ≤ b →
    ∀ q : Density, ContDiff ℝ ∞ q → (∀ x, c ≤ q x ∧ q x ≤ C) →
      (∀ i : ℕ, 1 ≤ i → i ≤ r → ∀ z : Plane, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ i q z‖ ≤ B) →
    ∀ u : Wave, Continuous u → equation (1/k) q u 0 →
    ∀ v : State, (∀ᵐ z : Plane, ‖z‖ ≤ ρ → v z = u z) →
      ContDiff ℝ ∞ (weighted q u) ∧ ∀ i ≤ j, ‖iteratedFDeriv ℝ i (weighted q u) 0‖ ≤ D*‖v‖

variable {x : Plane} {r j i : ℕ} {h R S B D : ℝ} {u f : Wave} {q : Density}

theorem medium_scale (hq : ContDiff ℝ ∞ q) (hh : 0 < h) (hh' : h ≤ 1)
    (hb : LocalSize q h x r B) :
    ∀ i, 1 ≤ i → i ≤ r → ∀ z : Plane, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ i (zoom q x h) z‖ ≤ B := by
  intro i hi hj z hz
  have hz' : x+h • z ∈ Metric.closedBall x 1 := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hh.le]
    exact (mul_le_of_le_one_right hh.le hz).trans hh'
  exact (zoom_order hq x hh i z).trans ((mul_comm _ _).trans_le (hb i hi hj _ hz'))

theorem pull_bound (hf : ContDiff ℝ ∞ f) (x : Plane) (hh : 0 < h) (i : ℕ) (z : Plane) :
    ‖iteratedFDeriv ℝ i (pull x h f) z‖ ≤ ‖iteratedFDeriv ℝ i f (x+h • z)‖ * h^i := by
  let A := h • ContinuousLinearMap.id ℝ Plane
  have he : ‖A‖ = h := by
    rw [show A = h • ContinuousLinearMap.id ℝ Plane from rfl,norm_smul,
      ContinuousLinearMap.norm_id,Real.norm_of_nonneg hh.le,mul_one]
  have hd : ContDiff ℝ ∞ (fun z => f (x+z)) := hf.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ i ((fun z => f (x+z)) ∘ A) z‖ ≤ _
  rw [A.iteratedFDeriv_comp_right (i:=i) hd z (by exact_mod_cast (le_top : (i:ℕ∞) ≤ ⊤)),
    iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

theorem unscale (hh : 0 < h) (hf : ContDiff ℝ ∞ (pull x h f))
    (hb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (pull x h f) 0‖ ≤ D*(h⁻¹*B)) :
    ContDiff ℝ ∞ f ∧ ∀ i ≤ j, ‖iteratedFDeriv ℝ i f x‖ ≤ D*(h^(i+1))⁻¹*B := by
  have he : pull (inverseOrigin x h) h⁻¹ (pull x h f) = f := by
    funext z
    simp only [pull,forth x z hh]
  refine ⟨he ▸ pull_diff hf (inverseOrigin x h) h⁻¹,?_⟩
  intro i hi
  have hu := pull_bound hf (inverseOrigin x h) (inv_pos.mpr hh) i x
  rw [he,inverseOrigin,neg_add_cancel] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_right (hb i hi) (by positivity)).trans_eq ?_)
  rw [pow_succ,mul_inv_rev,inv_pow]
  ring

theorem mask_bound (hr : 0 < R) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ i ≤ j, ∀ z, ‖iteratedFDeriv ℝ i (cutoff 0 R) z‖ ≤ A := by
  have hd : ContDiff ℝ ∞ (cutoff 0 R) := by
    rw [cutoff,dif_pos hr]
    exact (bump hr 0).contDiff
  have hk : HasCompactSupport (cutoff 0 R) := by
    rw [cutoff,dif_pos hr]
    exact (bump hr 0).hasCompactSupport
  have hb (i : ℕ) := Helmholtz.P1S4Short.bounded_cutoff (hk.iteratedFDeriv (𝕜:=ℝ) i)
    ((contDiff_infty.mp hd i).continuous_iteratedFDeriv le_rfl)
  induction j with
  | zero =>
    obtain ⟨A,hA,ha⟩ := hb 0
    exact ⟨A,hA,fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact ha⟩
  | succ j ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨E,_,he⟩ := hb (j+1)
    refine ⟨max A E,hA.trans_le (le_max_left _ _),?_⟩
    intro i hi z
    rcases hi.eq_or_lt with rfl|hi
    · exact (he _).trans (le_max_right _ _)
    exact (ha i (Nat.le_of_lt_succ hi) z).trans (le_max_left _ _)

def masked (R : ℝ) (f : Wave) := fun z => cutoff 0 R z • f z

theorem mask_apply {A : ℝ} (hh : 0 < h) (hu : h ≤ 1) (hr : 0 < R) (hf : ContDiff ℝ ∞ f)
    (ha : 0 < A) (hd : 0 < D) (hb : 0 ≤ B)
    (hc : ∀ i ≤ j, ∀ z, ‖iteratedFDeriv ℝ i (cutoff 0 R) z‖ ≤ A)
    (hj : ∀ x : Plane, ‖x‖ ≤ 2*R → ∀ i ≤ j, ‖iteratedFDeriv ℝ i f x‖ ≤ D*(h^(i+1))⁻¹*B) :
    ContDiff ℝ ∞ (masked R f) ∧ ∀ i ≤ j, ∀ x,
      ‖iteratedFDeriv ℝ i (masked R f) x‖ ≤ (2^j*A*D)*(h^(i+1))⁻¹*B := by
  have hm : ContDiff ℝ ∞ (cutoff 0 R) := by
    rw [cutoff,dif_pos hr]
    exact (bump hr 0).contDiff
  refine ⟨hm.smul hf,?_⟩
  intro i hi x
  by_cases hx : ‖x‖ ≤ 2*R
  · have ht : (∑ k ∈ Finset.range (i+1), (i.choose k : ℝ)) = 2^i := by
      exact_mod_cast Nat.sum_range_choose i
    have hj' (k : ℕ) : ‖iteratedFDeriv ℝ (i-k) f x‖ ≤ D*(h^(i+1))⁻¹*B := by
      refine (hj x hx _ ((Nat.sub_le _ _).trans hi)).trans ?_
      apply mul_le_mul_of_nonneg_right _ hb
      apply mul_le_mul_of_nonneg_left _ hd.le
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_of_le_one hh.le hu (by omega))
    refine (norm_iteratedFDeriv_smul_le (contDiff_infty.mp hm i)
      (contDiff_infty.mp hf i) x (n:=i) le_rfl).trans ?_
    apply le_trans (b:=(2:ℝ)^i*A*(D*(h^(i+1))⁻¹*B))
    · rw [← ht,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k hk
      have hk' := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hc k hk' x) (by positivity)) (hj' k)
        (norm_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) ha.le) (by positivity)).trans_eq (by ring)
  have he : masked R f =ᶠ[𝓝 x] 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))]
      with y hy
    simp [masked,cutoff_zero hr (x:=0) (z:=y) (by rw [dist_zero_right]; exact le_of_lt hy)]
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
  positivity

#print axioms unscale
#print axioms mask_apply
end Helmholtz.Main.Evaluation.DiskScale
end



/-! This is the unfolded statement of FinishADiskJet.Homogeneous. -/
noncomputable section
namespace Helmholtz.Main.Evaluation.DiskScale
open MeasureTheory Set Filter
open scoped ContDiff Topology
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State)
open Helmholtz.P1S4Local (zoom cutoff)
open Helmholtz.Concentration.LocalResolvent (Wave Density equation)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball)

theorem disk_estimate (H : UnitInterior) :
    ∀ j : ℕ, ∃ r : ℕ, ∀ c C b B R S : ℝ,
    0 < c → 0 < C → 0 < b → 0 < B → 0 < R → 2*R < S →
    ∃ D > (0:ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k : ℝ, 0 < k → h*k ≤ b →
    ∀ q : Plane → ℝ, ContDiff ℝ ∞ q → (∀ x, c ≤ q x ∧ q x ≤ C) →
    (∀ x ∈ Metric.closedBall (0:Plane) S, LocalSize q h x r B) →
    ∀ u : Plane → ℂ, Continuous u → equation (1/k) q u 0 →
    ∀ v : State, (∀ᵐ x : Plane, v x = (ball S).indicator u x) →
    let w := fun x => (cutoff 0 R x : ℂ) * ((Real.sqrt (q x) : ℂ) * u x)
    ContDiff ℝ ∞ w ∧ ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ D*(h^(i+1))⁻¹*‖v‖ := by
  intro j
  obtain ⟨r,hr⟩ := H j
  refine ⟨r,?_⟩
  intro c C b B R S hc hC hb hB hR hS
  let ρ := min 1 ((S-2*R)/2)
  have hp : 0 < ρ := lt_min zero_lt_one (by linarith)
  obtain ⟨D,hD,h₀⟩ := hr c C b B ρ hc hC hb hB hp (min_le_left _ _)
  obtain ⟨A,hA,h₁⟩ := mask_bound hR j
  refine ⟨2^j*A*D,by positivity,?_⟩
  intro h hh hu k hk hbk q hq hval hsize u huc he v hv
  have hloc (x : Plane) (hx : ‖x‖ ≤ 2*R) :
      ContDiff ℝ ∞ (weighted q u) ∧ ∀ i ≤ j,
        ‖iteratedFDeriv ℝ i (weighted q u) x‖ ≤ D*(h^(i+1))⁻¹*‖v‖ := by
    have hsub : ‖x‖ + h*ρ < S := by
      have hρ : ρ ≤ (S-2*R)/2 := min_le_right _ _
      linarith [mul_le_of_le_one_left hp.le hu]
    have hball : x ∈ Metric.closedBall (0:Plane) S := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hx.trans hS.le
    obtain ⟨w,hw,hv'⟩ := disk_vector hsub hh hv
    have hz := h₀ (h*k) (by positivity) hbk (zoom q x h) (pull_diff hq x h)
      (fun z => hval _) (medium_scale hq hh hu (hsize x hball)) (pull x h u)
      (huc.comp (by fun_prop : Continuous (fun z : Plane => x+h • z))) (equation_pull he x hh)
      w hv'
    rw [hw] at hz
    exact unscale hh hz.1 hz.2
  have hreg := (hloc 0 (by rw [norm_zero]; positivity)).1
  have hf := mask_apply hh hu hR hreg hA hD (norm_nonneg v) h₁ (fun x hx => (hloc x hx).2)
  have heq : masked R (weighted q u) =
      fun x => (cutoff 0 R x:ℂ) * ((Real.sqrt (q x):ℂ)*u x) := by
    funext x
    simp [masked,weighted,Complex.real_smul]
  rw [heq] at hf
  exact hf

#print axioms disk_estimate
end Helmholtz.Main.Evaluation.DiskScale
end




/-! Reduce the graph estimate to the fixed unit ball at parameter one.
The Hamiltonian is conjugated on its graph, before functional calculus.
No uniform semiclassical elliptic estimate is assumed. -/
noncomputable section
namespace Helmholtz.Main.Evaluation.DiskScale
open MeasureTheory Set Filter
open scoped ContDiff Topology
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State)
open Helmholtz.P1S4Resolvent (Graph)
open Helmholtz.P1S4Local (zoom unit unit_ae unit_graph affine_ae)

/-- Classical elliptic estimate at a single point and scale.
Only a finite jet on the unit ball enters the constant. -/
def UnitGraph :=
  ∀ j : ℕ, ∃ p r : ℕ, ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B →
    ∃ D > (0:ℝ), ∀ m : Plane → ℝ, ContDiff ℝ ∞ m →
    (∀ x, c ≤ m x ∧ m x ≤ C) →
    (∀ i : ℕ, 1 ≤ i → i ≤ r → ∀ z : Plane, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ i m z‖ ≤ B) →
    ∀ u : ℕ → State, (∀ i < p, Graph m 1 (u i) (u (i+1))) →
    ∀ L : ℝ, 0 ≤ L → (∀ i ≤ p, ‖u i‖ ≤ L) →
    ∃ v : Plane → ℂ, ⇑(u 0) =ᵐ[volume] v ∧ ContDiff ℝ j v ∧
      ∀ i ≤ j, ‖iteratedFDeriv ℝ i v 0‖ ≤ D*L

variable {h L D : ℝ} {v : Plane → ℂ} {f : State} {x : Plane} {i j : ℕ}

def restore (x : Plane) (h : ℝ) (v : Plane → ℂ) :=
  h⁻¹ • pull (inverseOrigin x h) h⁻¹ v

theorem restore_ae (hh : 0 < h) (hv : ⇑(unit x hh f) =ᵐ[volume] v) :
    ⇑f =ᵐ[volume] restore x h v := by
  have he : ∀ᵐ z : Plane, (h:ℂ)*f (x+h • z) = v z := by
    filter_upwards [unit_ae x hh f,hv] with z hz hz'
    exact hz.symm.trans hz'
  filter_upwards [affine_ae (inverseOrigin x h) (inv_pos.mpr hh) he] with z hz
  rw [forth x z hh] at hz
  rw [restore,Pi.smul_apply,pull,← hz,Complex.real_smul,Complex.ofReal_inv,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hh.ne')]

theorem restore_diff (hv : ContDiff ℝ j v) (x : Plane) (h : ℝ) :
    ContDiff ℝ j (restore x h v) :=
  (hv.comp (show ContDiff ℝ j (fun z : Plane => inverseOrigin x h+h⁻¹ • z)
    by fun_prop)).const_smul h⁻¹

theorem restore_bound (hh : 0 < h) (hv : ContDiff ℝ i v)
    (hbound : ‖iteratedFDeriv ℝ i v 0‖ ≤ D*L) (x : Plane) :
    ‖iteratedFDeriv ℝ i (restore x h v) x‖ ≤ D*(h^(i+1))⁻¹*L := by
  let y := inverseOrigin x h
  let g := fun w => v (y+w)
  have hg : ContDiff ℝ i g := hv.comp (contDiff_const.add contDiff_id)
  have hp : ContDiff ℝ i (pull y h⁻¹ v) :=
    hv.comp (show ContDiff ℝ i (fun z : Plane => y+h⁻¹ • z) by fun_prop)
  change ‖iteratedFDeriv ℝ i (h⁻¹ • pull y h⁻¹ v) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hp.contDiffAt,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hh).le]
  change h⁻¹ * ‖iteratedFDeriv ℝ i (fun w => g (h⁻¹ • w)) x‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul _ hg,norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_pos.mpr hh).le i)]
  have he : iteratedFDeriv ℝ i g (h⁻¹ • x) = iteratedFDeriv ℝ i v 0 := by
    unfold g y inverseOrigin
    rw [iteratedFDeriv_comp_add_left,neg_add_cancel]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound
    (by positivity : 0 ≤ h⁻¹^i)) (inv_pos.mpr hh).le).trans_eq ?_
  rw [pow_succ,mul_inv_rev,inv_pow]
  ring

theorem interior_of_unit (H : UnitGraph) : Interior := by
  intro j
  obtain ⟨p,r,hp⟩ := H j
  refine ⟨p,r,?_⟩
  intro c C B hc hC hB
  obtain ⟨D,hD,h₀⟩ := hp c C B hc hC hB
  refine ⟨D,hD,?_⟩
  intro h hh hu m hm hval x hsize u hchain L hL hb
  let U := fun i => unit x hh (u i)
  have hU (i) (hi : i < p) : Graph (zoom m x h) 1 (U i) (U (i+1)) :=
    unit_graph (e:=1) x hh (by rw [one_mul]; exact hchain i hi)
  have hU' (i) (hi : i ≤ p) : ‖U i‖ ≤ L := by
    rw [show U i = unit x hh (u i) from rfl,LinearIsometryEquiv.norm_map]
    exact hb _ hi
  obtain ⟨v,he,hv,hd⟩ := h₀ (zoom m x h) (pull_diff hm x h) (fun z => hval _)
    (medium_scale hm hh hu hsize) U hU L hL hU'
  exact ⟨_,restore_ae hh he,restore_diff hv x h,fun i hi =>
    restore_bound hh (hv.of_le (by exact_mod_cast hi)) (hd i hi) x⟩

#print axioms interior_of_unit
end Helmholtz.Main.Evaluation.DiskScale
end






/-! The physical graph and the homogeneous waves use a common scalar
elliptic estimate at fixed scale. In this module the wave frequency,
the graph powers, and the scaled radius do not enter as external
semiclassical estimates. -/
noncomputable section
namespace Helmholtz.Main.Evaluation.DiskScale
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State)
open Helmholtz.P1S4Local (cutoff cutoff_one bump)
open Helmholtz.Concentration.LocalResolvent (Wave Density equation lap testAction)
open Helmholtz.P1S4Resolvent (Graph Laplacian)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (Weights choose_weights_measurable)

def WeakStep (m : Density) (u v : Wave) :=
  ∀ φ : Wave, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    let residual := fun x => u x * (-lap φ x) - (m x:ℂ)*v x*φ x
    Integrable residual volume ∧ (∫ x, residual x) = 0

def LocalSquare (u : Wave) :=
  ∀ R > (0:ℝ), ∃ v : State, ∀ᵐ x : Plane, ‖x‖ ≤ R → v x = u x

/-- Ordinary interior estimate for the chain -Δu_i = m u_(i+1)
at a single point of a fixed ball. The local L² representatives are
not required to solve any equation across the boundary of the ball. -/
def FixedInterior :=
  ∀ j : ℕ, ∃ p r : ℕ, ∀ c C B ρ : ℝ, 0 < c → 0 < C → 0 < B →
    0 < ρ → ρ ≤ 1 → ∃ D > (0:ℝ),
    ∀ m : Density, ContDiff ℝ ∞ m → (∀ x, c ≤ m x ∧ m x ≤ C) →
    (∀ i : ℕ, 1 ≤ i → i ≤ r → ∀ z : Plane, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ i m z‖ ≤ B) →
    ∀ u : ℕ → Wave, (∀ i ≤ p, LocalSquare (u i)) →
    (∀ i < p, WeakStep m (u i) (u (i+1))) →
    ∀ L : ℝ, 0 ≤ L →
    (∀ i ≤ p, ∃ v : State, ‖v‖ ≤ L ∧ ∀ᵐ z : Plane, ‖z‖ ≤ ρ → v z = u i z) →
    ∃ w : Wave, weighted m (u 0) =ᵐ[volume] w ∧ ContDiff ℝ j w ∧
      ∀ i ≤ j, ‖iteratedFDeriv ℝ i w 0‖ ≤ D*L

variable {m : Density} {u : Wave} {k b ρ : ℝ} {v : State}

theorem continuous_local (hc : Continuous u) : LocalSquare u := by
  intro R hR
  let f := fun y => cutoff 0 R y • u y
  have hd : Continuous (cutoff 0 R) := by
    rw [cutoff,dif_pos hR]
    exact (bump hR 0).continuous
  have hk : HasCompactSupport (cutoff 0 R) := by
    rw [cutoff,dif_pos hR]
    exact (bump hR 0).hasCompactSupport
  have hf : MemLp f 2 volume := (hd.smul hc).memLp_of_hasCompactSupport hk.smul_right
  refine ⟨hf.toLp f,?_⟩
  filter_upwards [hf.coeFn_toLp] with x hx h
  rw [hx]
  simp only [f,cutoff_one hR (x:=0) (z:=x) (by rw [dist_zero_right]; exact h),one_smul]

def eigen (u : Wave) (k : ℝ) (i : ℕ) : Wave := fun x => ((k:ℂ)^2)^i*u x

theorem eigen_step (hu : equation (1/k) m u 0) (hk : 0 < k) (i : ℕ) :
    WeakStep m (eigen u k i) (eigen u k (i+1)) := by
  intro φ hφ hs
  obtain ⟨ha,hb⟩ := hu φ hφ hs
  have he : (fun x => eigen u k i x * (-lap φ x) - (m x:ℂ)*eigen u k (i+1) x*φ x) =
      fun x => ((k:ℂ)^2)^(i+1) * (u x * testAction (1/k) m φ x) := by
    funext x
    have hn := Complex.ofReal_ne_zero.mpr hk.ne'
    simp only [eigen,testAction,pow_succ,Complex.ofReal_div,Complex.ofReal_one]
    field_simp
  dsimp only
  rw [he]
  exact ⟨ha.const_mul _,by rw [integral_const_mul,hb]; simp⟩

theorem eigen_bound (hk : 0 < k) (hkb : k ≤ b)
    (hv : ∀ᵐ z : Plane, ‖z‖ ≤ ρ → v z = u z) (p : ℕ) (i : ℕ) (hi : i ≤ p) :
    ∃ w : State, ‖w‖ ≤ (1+b^2)^p*‖v‖ ∧ ∀ᵐ z : Plane, ‖z‖ ≤ ρ → w z = eigen u k i z := by
  refine ⟨((k:ℂ)^2)^i • v,?_,?_⟩
  · rw [norm_smul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (pow_le_pow_left₀ (sq_nonneg k) (by nlinarith : k^2 ≤ 1+b^2) i).trans
      (pow_le_pow_right₀ (by nlinarith [sq_nonneg b]) hi)
  filter_upwards [Lp.coeFn_smul (((k:ℂ)^2)^i) v,hv] with z hz he ht
  rw [hz,Pi.smul_apply,smul_eq_mul,he ht]
  rfl

theorem fixed_jets (hm : ContDiff ℝ ∞ m) (r : ℕ) :
    ∃ B > (0:ℝ), ∀ i : ℕ, 1 ≤ i → i ≤ r → ∀ z : Plane, ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i m z‖ ≤ B := by
  induction r with
  | zero =>
    exact ⟨1,one_pos,fun i hi hj => by omega⟩
  | succ r ih =>
    obtain ⟨A,hA,ha⟩ := ih
    have hd := (contDiff_infty.mp hm (r+1)).continuous_iteratedFDeriv le_rfl
    obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Plane) 1).exists_bound_of_continuousOn hd.continuousOn
    refine ⟨max A D,hA.trans_le (le_max_left _ _),?_⟩
    intro i hi hj z hz
    rcases hj.eq_or_lt with rfl|hj
    · exact (hD z (by rwa [Metric.mem_closedBall,dist_zero_right])).trans (le_max_right _ _)
    exact (ha i hi (Nat.le_of_lt_succ hj) z hz).trans (le_max_left _ _)

theorem FixedInterior.homogeneous (H : FixedInterior) : UnitInterior := by
  intro j
  obtain ⟨p,r,hp⟩ := H j
  refine ⟨r,?_⟩
  intro c C b B ρ hc hC hb hB hρ hρ'
  obtain ⟨D,hD,h₀⟩ := hp c C B ρ hc hC hB hρ hρ'
  refine ⟨D*(1+b^2)^p,by positivity,?_⟩
  intro k hk hkb m hm hval hsize u huc hu v hv
  have he (i) := eigen_step hu hk i
  have hloc (i) : LocalSquare (eigen u k i) := continuous_local (continuous_const.mul huc)
  have hre (w : Wave) (hw : Continuous w) (h : weighted m (eigen u k 0) =ᵐ[volume] w) :
      weighted m u = w := by
    have h' : eigen u k 0 = u := by ext x; simp [eigen]
    rw [h'] at h
    exact Measure.eq_of_ae_eq h ((Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp hm.continuous)).mul huc) hw
  have hreg : ContDiff ℝ ∞ (weighted m u) := by
    apply contDiff_infty.mpr
    intro n
    obtain ⟨p',r',h₁⟩ := H n
    obtain ⟨A,hA,ha⟩ := fixed_jets hm r'
    obtain ⟨_,_,h₂⟩ := h₁ c C A ρ hc hC hA hρ hρ'
    obtain ⟨w,h₃,h₄,_⟩ := h₂ m hm hval ha (eigen u k) (fun i _ => hloc i) (fun i _ => he i)
      ((1+b^2)^p'*‖v‖) (by positivity) (eigen_bound hk hkb hv p')
    rwa [hre w h₄.continuous h₃]
  obtain ⟨w,h₃,h₄,h₅⟩ := h₀ m hm hval hsize (eigen u k) (fun i _ => hloc i) (fun i _ => he i)
    ((1+b^2)^p*‖v‖) (by positivity) (eigen_bound hk hkb hv p)
  exact ⟨hreg,by rw [hre w h₄.continuous h₃,mul_assoc]; exact h₅⟩

#print axioms FixedInterior.homogeneous
end Helmholtz.Main.Evaluation.DiskScale
end



/-! Plancherel identifies the weak chain used for interior regularity
with the exact graph of the self-adjoint operator. -/
noncomputable section
namespace Helmholtz.Main.Evaluation.DiskScale
open MeasureTheory Set Filter FourierTransform
open scoped Topology ContDiff SchwartzMap ComplexConjugate
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.LocalResolvent (Wave Density lap)
open Helmholtz.Direct.Comparison (dx lap_dx dx_smooth)
open Helmholtz.P1S4Resolvent (Graph Laplacian energy)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (Weights choose_weights_measurable)
open Helmholtz.WFA1 (lapS laplacian_schwartz)

variable {m : Density} {u v w z : State} {φ : Wave}

theorem lap_pair (hu : Laplacian 1 u v) (hw : Laplacian 1 w z) :
    inner ℂ v w = inner ℂ u z := by
  rw [← Lp.inner_fourier_eq v,← Lp.inner_fourier_eq u,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hw] with ξ h₁ h₂
  rw [← h₁,← h₂]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem lap_frame (ξ : Plane) :
    ‖ξ‖^2 = inner ℝ ξ (basisVec 0) ^ 2 + inner ℝ ξ (basisVec 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_two]
  simp [basisVec,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,pow_two]

theorem conj_dx (hφ : ContDiff ℝ ∞ φ) (i : Fin 2) :
    dx i (fun x => conj (φ x)) = fun x => conj (dx i φ x) := by
  funext x
  have hd := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    ((hφ.differentiable (by simp)) x).hasFDerivAt).fderiv
  change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ φ) x (basisVec i) = _
  rw [hd]
  rfl

theorem lap_test (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ f g : State, Laplacian 1 f g ∧ (∀ᵐ x : Plane, f x = conj (φ x)) ∧
      ∀ᵐ x : Plane, g x = conj (-lap φ x) := by
  have hd : ContDiff ℝ ∞ (fun x => conj (φ x)) := Complex.conjCLE.contDiff.comp hφ
  have hk : HasCompactSupport (fun x => conj (φ x)) :=
    hs.comp_left (g:=fun z : ℂ => conj z) (by simp)
  let ψ := hk.toSchwartzMap hd
  let P := lapS 1 (basisVec 0) (basisVec 1) ψ
  refine ⟨ψ.toLp 2 volume,P.toLp 2 volume,laplacian_schwartz _ _ _ lap_frame ψ,
    ψ.coeFn_toLp 2 volume,?_⟩
  filter_upwards [P.coeFn_toLp 2 volume] with x hx
  rw [hx]
  change (-(↑(1:ℝ):ℂ)^2) * (dx 0 (dx 0 (fun t => conj (φ t))) x +
    dx 1 (dx 1 (fun t => conj (φ t))) x) = _
  rw [conj_dx hφ,conj_dx hφ,conj_dx (dx_smooth _ hφ),conj_dx (dx_smooth _ hφ),lap_dx hφ]
  simp

theorem weak_laplacian (hw : Laplacian 1 w z)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    let f := fun x => w x * (-lap φ x) - z x * φ x
    Integrable f volume ∧ (∫ x, f x) = 0 := by
  obtain ⟨a,b,ha,h₁,h₂⟩ := lap_test hφ hs
  have he : (fun x => inner ℂ (b x) (w x) - inner ℂ (a x) (z x)) =ᵐ[volume]
      (fun x => w x * (-lap φ x) - z x * φ x) := by
    filter_upwards [h₁,h₂] with x hx hy
    rw [hx,hy]
    simp [RCLike.inner_apply,mul_comm]
  have hb := L2.integrable_inner (𝕜:=ℂ) b w
  have hc := L2.integrable_inner (𝕜:=ℂ) a z
  refine ⟨(hb.sub hc).congr he,?_⟩
  rw [← integral_congr_ae he,integral_sub hb hc,← L2.inner_def,← L2.inner_def,lap_pair ha hw,sub_self]

theorem graph_step (M : Weights m) (hm : ∀ x, 0 < m x) (hu : Graph m 1 u v) :
    WeakStep m (M.B u) (M.B v) := by
  obtain ⟨w,z,hw,hz,hl⟩ := hu
  intro φ hφ hs
  have he : (fun x => w x * (-lap φ x) - z x * φ x) =ᵐ[volume]
      (fun x => M.B u x * (-lap φ x) - (m x:ℂ) * M.B v x * φ x) := by
    filter_upwards [hw,hz,M.inverse u,M.inverse v] with x hu' hv' hi hj
    have hp : (Real.sqrt (m x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hm x)).ne'
    have hsq : (Real.sqrt (m x) : ℂ)^2 = (m x:ℂ) := by exact_mod_cast Real.sq_sqrt (hm x).le
    rw [hi,hj,hu',hv',Complex.ofReal_inv,inv_mul_cancel_left₀ hp,← hsq]
    field_simp
  obtain ⟨h₁,h₂⟩ := weak_laplacian hl hφ hs
  exact ⟨h₁.congr he,(integral_congr_ae he.symm).trans h₂⟩

theorem FixedInterior.graph (H : FixedInterior) : UnitGraph := by
  intro j
  obtain ⟨p,r,hp⟩ := H j
  refine ⟨p,r,?_⟩
  intro c C B hc hC hB
  obtain ⟨D,hD,h⟩ := hp c C B 1 hc hC hB one_pos le_rfl
  let K := max C c⁻¹
  have hK : 0 < K := hC.trans_le (le_max_left _ _)
  refine ⟨D*Real.sqrt K,by positivity,?_⟩
  intro m hm hval hsize U hU L hL hnorm
  have hpos (x) := hc.trans_le (hval x).1
  obtain ⟨M,_,hM⟩ := choose_weights_measurable hm.continuous.measurable
    (fun x => (hval x).2.trans (le_max_left C c⁻¹))
    (fun x => (one_div_le_one_div_of_le hc (hval x).1).trans (by
      rw [one_div]; exact le_max_right _ _))
  let y := fun i => M.B (U i)
  have hloc (i) : LocalSquare (y i) := fun _ _ =>
    ⟨y i,Eventually.of_forall fun _ _ => rfl⟩
  have hb (i) (hi : i ≤ p) : ‖y i‖ ≤ Real.sqrt K*L :=
    (M.B.le_opNorm _).trans (mul_le_mul hM (hnorm _ hi) (norm_nonneg _) (Real.sqrt_nonneg _))
  obtain ⟨w,he,hw,hj⟩ := h m hm hval hsize (fun i => ⇑(y i)) (fun i _ => hloc i)
    (fun i hi => graph_step M hpos (hU i hi)) (Real.sqrt K*L) (by positivity)
    (fun i hi => ⟨y i,hb i hi,Eventually.of_forall fun _ _ => rfl⟩)
  refine ⟨w,?_,hw,fun i hi => (hj i hi).trans_eq (mul_assoc _ _ _).symm⟩
  filter_upwards [he,M.inverse (U 0)] with x hx hy
  have hz : (Real.sqrt (m x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos x)).ne'
  rw [← hx,weighted,show y 0 = M.B (U 0) from rfl,hy,Complex.ofReal_inv,mul_inv_cancel_left₀ hz]

#print axioms graph_step
#print axioms FixedInterior.graph
end Helmholtz.Main.Evaluation.DiskScale
end



/-! Coordinate weak derivatives on a ball. The norm convention is the
maximum over the finitely many coordinate words, with the zero order
term included at every stage. Weak derivatives use bilinear tests. -/
noncomputable section
namespace Helmholtz.Main.Evaluation.DiskScale
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.LocalResolvent (Wave Density lap)
open Helmholtz.Direct.Comparison (dx)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (spatial_map)

def ZeroTest (f : Wave) := Integrable f volume ∧ (∫ x, f x) = 0

def WeakD (R : ℝ) (i : Fin 2) (u v : Wave) :=
  ∀ φ : Wave, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 R →
    ZeroTest (fun x => u x * dx i φ x + v x * φ x)

def L2Bound (u : Wave) (R A : ℝ) :=
  ∃ v : State, ‖v‖ ≤ A ∧ ∀ᵐ x : Plane, ‖x‖ ≤ R → v x = u x

def Sob : ℕ → Wave → ℝ → ℝ → Prop
  | 0,u,R,A => L2Bound u R A
  | n+1,u,R,A => L2Bound u R A ∧ ∀ i, ∃ v, WeakD R i u v ∧ Sob n v R A

def localSob (n : ℕ) (u : Wave) := ∀ R > (0:ℝ), ∃ A ≥ (0:ℝ), Sob n u R A

def mult (a : Density) (u : Wave) : Wave := fun z => (a z : ℂ) * u z
def dir (i : Fin 2) (a : Density) : Density := fun z => fderiv ℝ a z (basisVec i)

def Jets (n : ℕ) (a : Density) (R B : ℝ) :=
  ∀ i ≤ n, ∀ z : Plane, ‖z‖ ≤ R → ‖iteratedFDeriv ℝ i a z‖ ≤ B

variable {a : Density} {u v w t : Wave} {R A B C : ℝ} {i : Fin 2} {n : ℕ}

theorem ZeroTest.add (hu : ZeroTest u) (hv : ZeroTest v) : ZeroTest (u+v) := by
  exact ⟨hu.1.add hv.1,by simp only [Pi.add_apply,integral_add hu.1 hv.1,hu.2,hv.2,add_zero]⟩

theorem WeakD.plus (hu : WeakD R i u v) (hw : WeakD R i w t) :
    WeakD R i (u+w) (v+t) := by
  intro φ hd hk hs
  have h := (hu φ hd hk hs).add (hw φ hd hk hs)
  convert h using 1
  funext x
  simp only [Pi.add_apply]
  ring

theorem dir_diff (i : Fin 2) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (dir i a) :=
  (ha.fderiv_right (by simp)).clm_apply contDiff_const

theorem dx_mult (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) (i : Fin 2) (x : Plane) :
    dx i (mult a u) x = mult (dir i a) u x + mult a (dx i u) x := by
  have h₁ := Complex.ofRealCLM.hasFDerivAt.comp x
    ((ha.differentiable (by simp)) x).hasFDerivAt
  have h₂ := ((hu.differentiable (by simp)) x).hasFDerivAt
  change fderiv ℝ ((Complex.ofRealCLM ∘ a)*u) x (basisVec i) = _
  rw [(h₁.mul h₂).fderiv]
  simp [mult,dir,dx,ContinuousLinearMap.comp_apply]
  <;> ring

theorem WeakD.product (h : WeakD R i u v) (ha : ContDiff ℝ ∞ a) :
    WeakD R i (mult a u) (mult (dir i a) u + mult a v) := by
  intro φ hd hk hs
  have hsub : tsupport (mult a φ) ⊆ tsupport φ := by
    apply closure_mono
    intro z hz
    exact right_ne_zero_of_mul (show (a z : ℂ)*φ z ≠ 0 from hz)
  have hcompact : HasCompactSupport (mult a φ) :=
    hk.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub
  have hp := h (mult a φ) ((Complex.ofRealCLM.contDiff.comp ha).mul hd) hcompact (hsub.trans hs)
  convert hp using 1
  funext z
  rw [dx_mult ha hd]
  simp only [Pi.add_apply,mult]
  ring

theorem L2Bound.add (hu : L2Bound u R A) (hv : L2Bound v R B) : L2Bound (u+v) R (A+B) := by
  obtain ⟨f,hf,h₁⟩ := hu
  obtain ⟨g,hg,h₂⟩ := hv
  refine ⟨f+g,(norm_add_le _ _).trans (add_le_add hf hg),?_⟩
  filter_upwards [Lp.coeFn_add f g,h₁,h₂] with z hz h₃ h₄ ht
  rw [hz,Pi.add_apply,h₃ ht,h₄ ht,Pi.add_apply]

theorem L2Bound.product (hu : L2Bound u R A) (ha : ContDiff ℝ ∞ a)
    (hb : 0 ≤ B) (h : ∀ z, ‖z‖ ≤ R → ‖a z‖ ≤ B) :
    L2Bound (mult a u) R (B*A) := by
  obtain ⟨v,hv,he⟩ := hu
  let K := Metric.closedBall (0:Plane) R
  have hm : Measurable (K.indicator a) := ha.continuous.measurable.indicator measurableSet_closedBall
  have hx (z) : |K.indicator a z| ≤ B := by
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz,← Real.norm_eq_abs]
      exact h z (by simpa [K,Metric.mem_closedBall] using hz)
    rw [indicator_of_notMem hz,abs_zero]
    exact hb
  obtain ⟨M,hM,hg⟩ := spatial_map hm hb hx
  refine ⟨M v,(M.le_opNorm _).trans (mul_le_mul hM hv (norm_nonneg _) hb),?_⟩
  filter_upwards [hg v,he] with z h₁ h₂ hz
  have hK : z ∈ K := by simpa [K,Metric.mem_closedBall] using hz
  rw [h₁,indicator_of_mem hK,h₂ hz]
  rfl

theorem Sob.add (hu : Sob n u R A) (hv : Sob n v R B) : Sob n (u+v) R (A+B) := by
  induction n generalizing u v with
  | zero => exact L2Bound.add hu hv
  | succ n ih =>
    rw [Sob] at hu hv ⊢
    refine ⟨hu.1.add hv.1,?_⟩
    intro i
    obtain ⟨a,h₁,h₂⟩ := hu.2 i
    obtain ⟨b,h₃,h₄⟩ := hv.2 i
    exact ⟨_,h₁.plus h₃,ih h₂ h₄⟩

theorem Sob.mono (hu : Sob n u R A) (h : A ≤ B) : Sob n u R B := by
  have lo {f} (hf : L2Bound f R A) : L2Bound f R B := by
    obtain ⟨v,hv,he⟩ := hf
    exact ⟨v,hv.trans h,he⟩
  induction n generalizing u with
  | zero => exact lo hu
  | succ n ih =>
    rw [Sob] at hu ⊢
    refine ⟨lo hu.1,?_⟩
    intro i
    obtain ⟨v,hv,he⟩ := hu.2 i
    exact ⟨v,hv,ih he⟩

theorem Sob.lower (hu : Sob (n+1) u R A) : Sob n u R A := by
  induction n generalizing u with
  | zero => rw [Sob] at hu; exact hu.1
  | succ n ih =>
    rw [Sob] at hu ⊢
    refine ⟨hu.1,?_⟩
    intro i
    obtain ⟨v,hv,he⟩ := hu.2 i
    exact ⟨v,hv,ih he⟩

theorem Jets.dir_bound (h : Jets (n+1) a R B) (ha : ContDiff ℝ ∞ a) (i : Fin 2) :
    Jets n (dir i a) R B := by
  intro k hk z hz
  have hd : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  have he : ‖basisVec i‖ = 1 := by
    have he' : basisVec i = EuclideanSpace.single i (1:ℝ) := by
      ext l
      fin_cases i <;> fin_cases l <;> simp [basisVec]
    simp [he']
  refine (norm_iteratedFDeriv_clm_apply_const (c:=basisVec i)
    (contDiff_infty.mp hd k).contDiffAt le_rfl).trans ?_
  rw [he,one_mul,norm_iteratedFDeriv_fderiv]
  exact h _ (Nat.succ_le_succ hk) z hz

theorem Jets.value (h : Jets n a R B) : ∀ z, ‖z‖ ≤ R → ‖a z‖ ≤ B := by
  intro z hz
  simpa only [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le n) z hz

theorem Sob.product (hu : Sob n u R A) (ha : ContDiff ℝ ∞ a)
    (hp : 0 ≤ A) (hb : 0 ≤ B) (h : Jets n a R B) :
    Sob n (mult a u) R (2^n*(B*A)) := by
  induction n generalizing u a with
  | zero =>
    rw [pow_zero,one_mul]
    exact L2Bound.product hu ha hb h.value
  | succ n ih =>
    have h₁ := hu.lower
    rw [Sob] at hu ⊢
    have hs : Jets n a R B := fun k hk => h k (by omega)
    refine ⟨?_,?_⟩
    · exact (show Sob 0 _ _ _ from hu.1.product ha hb h.value).mono
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    intro i
    obtain ⟨v,hv,he⟩ := hu.2 i
    refine ⟨_,hv.product ha,?_⟩
    have hw := (ih h₁ (dir_diff i ha) (h.dir_bound ha i)).add (ih he ha hs)
    rw [show (2:ℝ)^(n+1)*(B*A) = 2^n*(B*A)+2^n*(B*A) by ring]
    exact hw

#print axioms WeakD.product
#print axioms Sob.product
end Helmholtz.Main.Evaluation.DiskScale
end




/-! The two remaining classical inputs are constant-coefficient
interior regularity and ordinary Sobolev embedding on a ball.
All estimates involving a variable medium are obtained below. -/
noncomputable section
namespace Helmholtz.Main.Evaluation.DiskScale
open MeasureTheory Set Filter
open scoped ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State)
open Helmholtz.Concentration.LocalResolvent (Wave Density lap)
open Helmholtz.P1S4Budget (uniform_outer)

/-- Melrose, MIT 18.155, Lecture 18 (2017), Theorem 1 applied to
−Δ. The bounded restriction estimate follows by the closed graph
argument in Review.md. -/
def LaplaceInterior :=
  ∀ n : ℕ, ∀ R > (0:ℝ), ∃ D > (0:ℝ), ∀ u f : Wave,
    LocalSquare u → localSob n f →
    (∀ φ : Wave, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ZeroTest (fun x => u x * (-lap φ x) - f x * φ x)) →
    localSob (n+2) u ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → L2Bound u R A → Sob n f R B →
      Sob (n+2) u (R/2) (D*(A+B))

/-- Evans, Partial Differential Equations, second edition, §5.6.
The derivative norm is the maximum over coordinate words in Sob,
an equivalent finite-dimensional norm at each fixed order. -/
def LocalEmbedding :=
  ∀ n j : ℕ, j+1 < n → ∀ R > (0:ℝ), ∃ D > (0:ℝ), ∀ u : Wave,
    localSob n u → ∀ A : ℝ, 0 ≤ A → Sob n u R A →
    ∃ v : Wave, u =ᵐ[volume] v ∧ ContDiff ℝ j v ∧
      ∀ i ≤ j, ‖iteratedFDeriv ℝ i v 0‖ ≤ D*A

variable {m : Density} {u : Wave} {R r B L c C : ℝ} {n : ℕ}

theorem L2Bound.restrict (h : L2Bound u R L) (hr : r ≤ R) : L2Bound u r L := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv,he.mono fun z hz ht => hz (ht.trans hr)⟩

theorem LocalSquare.local_zero (h : LocalSquare u) : localSob 0 u := by
  intro R hR
  obtain ⟨v,hv⟩ := h R hR
  exact ⟨‖v‖,norm_nonneg _,v,le_rfl,hv⟩

theorem smooth_jets (hm : ContDiff ℝ ∞ m) (n : ℕ) (R : ℝ) : ∃ B ≥ (0:ℝ), Jets n m R B := by
  have hb (i : ℕ) := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn
    ((contDiff_infty.mp hm i).continuous_iteratedFDeriv le_rfl).continuousOn
  induction n with
  | zero =>
    obtain ⟨D,hD⟩ := hb 0
    refine ⟨max 0 D,le_max_left _ _,?_⟩
    intro i hi z hz
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact (hD z (by rwa [Metric.mem_closedBall,dist_zero_right])).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨D,hD⟩ := hb (n+1)
    refine ⟨max A D,hA.trans (le_max_left _ _),?_⟩
    intro i hi z hz
    rcases hi.eq_or_lt with rfl|hi
    · exact (hD z (by rwa [Metric.mem_closedBall,dist_zero_right])).trans (le_max_right _ _)
    exact (ha i (Nat.le_of_lt_succ hi) z hz).trans (le_max_left _ _)

theorem localSob.product (hu : localSob n u) (hm : ContDiff ℝ ∞ m) :
    localSob n (mult m u) := by
  intro R hR
  obtain ⟨A,hA,ha⟩ := hu R hR
  obtain ⟨B,hB,hb⟩ := smooth_jets hm n R
  exact ⟨_,by positivity,ha.product hm hA hB hb⟩

/-- The radius and multiplier are chosen before the medium and before
the weak chain. Each new graph element buys two spatial derivatives. -/
theorem bootstrap (H : LaplaceInterior) (p : ℕ) (hR : 0 < R) (hB : 0 ≤ B) :
    ∃ r D : ℝ, 0 < r ∧ r ≤ R ∧ 0 < D ∧
    ∀ m : Density, ContDiff ℝ ∞ m → Jets (2*p) m R B →
    ∀ u : ℕ → Wave, (∀ i ≤ p, LocalSquare (u i)) →
    (∀ i < p, WeakStep m (u i) (u (i+1))) →
    ∀ L : ℝ, 0 ≤ L → (∀ i ≤ p, L2Bound (u i) R L) →
      localSob (2*p) (u 0) ∧ Sob (2*p) (u 0) r (D*L) := by
  induction p with
  | zero =>
    refine ⟨R,1,hR,le_rfl,one_pos,?_⟩
    intro m _ _ u hloc _ L _ hl
    rw [Nat.mul_zero,one_mul]
    exact ⟨(hloc 0 le_rfl).local_zero,hl 0 le_rfl⟩
  | succ p ih =>
    obtain ⟨r,D,hr,hr',hD,h₁⟩ := ih
    obtain ⟨K,hK,h₂⟩ := H (2*p) r hr
    refine ⟨r/2,K*(1+2^(2*p)*(B*D)),half_pos hr,(half_le_self hr.le).trans hr',by positivity,?_⟩
    intro m hm hj u hloc hu L hL hb
    have hsmall : Jets (2*p) m R B := fun i hi => hj i (by omega)
    have hsmall' : Jets (2*p) m r B := fun i hi z hz => hsmall i hi z (hz.trans hr')
    obtain ⟨ha,hs⟩ := h₁ m hm hsmall (fun i => u (i+1))
      (fun i hi => hloc _ (by omega)) (fun i hi => hu _ (by omega)) L hL
      (fun i hi => hb _ (by omega))
    obtain ⟨h₃,h₄⟩ := h₂ (u 0) (mult m (u 1)) (hloc 0 (by omega)) (ha.product hm)
      (hu 0 (by omega))
    have h₅ := h₄ L _ hL (by positivity) ((hb 0 (by omega)).restrict hr')
      (hs.product hm (by positivity) hB hsmall')
    rw [show 2*(p+1) = 2*p+2 by omega]
    exact ⟨h₃,by convert h₅ using 1; ring⟩

theorem square_root_jets (hc : 0 < c) (hB : 1 ≤ B) (n : ℕ) :
    ∃ A > (0:ℝ), ∀ m : Density, ContDiff ℝ ∞ m → (∀ x, c ≤ m x ∧ m x ≤ C) →
    Jets n m 1 B → ContDiff ℝ ∞ (Real.sqrt ∘ m) ∧ Jets n (Real.sqrt ∘ m) 1 A := by
  have hsub : Icc c C ⊆ Ioi (0:ℝ) := fun _ hx => hc.trans_le hx.1
  have hs : ContDiffOn ℝ ∞ Real.sqrt (Ioi 0) :=
    fun _ hx => (Real.contDiffAt_sqrt (show (0:ℝ) < _ from hx).ne').contDiffWithinAt
  obtain ⟨A,hA,ha⟩ := uniform_outer isOpen_Ioi isCompact_Icc hsub hs n
  have hp := zero_lt_one.trans_le hA
  have hb := zero_lt_one.trans_le hB
  refine ⟨(n.factorial:ℝ)*A*B^n,by positivity,?_⟩
  intro m hm hv hj
  have hmap : MapsTo m univ (Ioi 0) := fun x _ => hsub (hv x)
  refine ⟨contDiffOn_univ.mp (hs.comp hm.contDiffOn hmap),?_⟩
  intro j h x hx
  have hsmall (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ j) :
      ‖iteratedFDeriv ℝ i m x‖ ≤ B^i :=
    (hj _ (hi'.trans h) x hx).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hi)
  have ht : Set.range m ⊆ Ioi 0 := by rintro _ ⟨z,rfl⟩; exact hsub (hv z)
  refine (norm_iteratedFDeriv_comp_le' ht isOpen_Ioi.uniqueDiffOn hs hm
    (n:=j) (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)) x
    (fun i hi => ha i (hi.trans h) _ (hv x)) hsmall).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le h) hp.le)
    (pow_le_pow_right₀ hB h) (by positivity) (by positivity)

theorem fixed_interior (H : LaplaceInterior) (E : LocalEmbedding) : FixedInterior := by
  intro j
  let p := j+1
  refine ⟨p,2*p,?_⟩
  intro c C B ρ hc hC hB hρ hρ'
  let M := max 1 (max C B)
  have hM : 1 ≤ M := le_max_left _ _
  obtain ⟨r,D,hr,hr',hD,ha⟩ := bootstrap H p hρ (zero_le_one.trans hM)
  obtain ⟨A,hA,hs⟩ := square_root_jets (C:=C) hc hM (2*p)
  obtain ⟨K,hK,hk⟩ := E (2*p) j (by unfold p; omega) r hr
  refine ⟨K*(2^(2*p)*(A*D)),by positivity,?_⟩
  intro m hm hv hj u hl hw L hL hloc
  have hjet : Jets (2*p) m 1 M := by
    intro i hi z hz
    by_cases he : i = 0
    · rw [he,norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_pos (hc.trans_le (hv z).1)]
      exact (hv z).2.trans ((le_max_left _ _).trans (le_max_right _ _))
    exact (hj i (by omega) hi z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hsm,hjs⟩ := hs m hm hv hjet
  obtain ⟨h₁,h₂⟩ := ha m hm (fun i hi z hz => hjet i hi z (hz.trans hρ')) u hl hw L hL hloc
  have hb : Jets (2*p) (Real.sqrt ∘ m) r A :=
    fun i hi z hz => hjs i hi z (hz.trans (hr'.trans hρ'))
  obtain ⟨v,he,hd,h₃⟩ := hk _ (h₁.product hsm) (2^(2*p)*(A*(D*L))) (by positivity)
    (h₂.product hsm (by positivity) hA.le hb)
  exact ⟨v,he,hd,fun i hi => (h₃ i hi).trans_eq (by ring)⟩

#print axioms bootstrap
#print axioms square_root_jets
#print axioms fixed_interior

theorem physical_interior (H : LaplaceInterior) (E : LocalEmbedding) :
    Interior ∧ Homogeneous := by
  have h := fixed_interior H E
  exact ⟨interior_of_unit h.graph,disk_estimate h.homogeneous⟩

#print axioms physical_interior
end Helmholtz.Main.Evaluation.DiskScale
end

