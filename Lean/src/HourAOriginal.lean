import HourALocal
import HourDGeometry

/-!
Proposition 4.1. The cutoff γ is arbitrary and the large observation
band can be chosen after the escape iteration. The only high-frequency
angular information used here is the uniform row bound on radius two.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Set Metric Filter
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.HourD
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Concentration.Virial (Coefficient)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Data (Medium)
open scoped Real

variable {S : Set Medium} {D : Operators} {H : Radial.Profile}
    {G : Set (Plane → ℝ)} {a b L d C P X Y A M : ℝ}

def PriorClass (S : Set Medium) :=
  ∃ C P : ℝ, 0 ≤ C ∧ 0 ≤ P ∧
    ∀ x ∈ S, MediumBound x.n C ∧ (Coefficient x.n P ∨ Sobolev52 x.n P)

theorem c11_coefficients (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ S, Coefficient u.n C := by
  let C := 1+|b|+a⁻¹+3*M
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro u hu
  have hj := raw_lip hM (hp _ hu)
  have hx := inv_pos.mpr ha
  unfold C
  refine ⟨by linarith [abs_nonneg b],hj.1.differentiable one_ne_zero,u.pos,?_,?_,?_,?_⟩
  · intro x
    linarith [(hb u hu x).2,le_abs_self b]
  · intro x
    have H := one_div_le_one_div_of_le ha (hb u hu x).1
    rw [one_div a] at H
    linarith [abs_nonneg b]
  · intro x
    linarith [hj.grad hM (exterior u) x,abs_nonneg b]
  · intro x y
    exact (hj.2 _ _).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg b])
      (norm_nonneg _))

theorem prior_c11_class (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u) : PriorClass S := by
  obtain ⟨C,hC,H⟩ := c11_coefficients ha hb hM hp
  refine ⟨C,C,hC.le,hC.le,?_⟩
  intro u hu
  have hn := H u hu
  exact ⟨⟨hC,u.cont,fun x => (abs_of_pos (u.pos x)).le.trans (hn.upper x),
    hn.space,exterior u⟩,Or.inl hn⟩

theorem prior_h52_class (o : OpticalFacts) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, Sobolev (5/2) M u) : PriorClass S := by
  obtain ⟨L,hL,H⟩ := sobolev_jets o M
  let C := 1+|b|+L*(3:ℝ)^(1/4:ℝ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,M,hC.le,hM,?_⟩
  intro u hu
  have hj := H u (hp _ hu)
  refine ⟨⟨hC,u.cont,?_,?_,exterior u⟩,Or.inr (physical_sobolev hM (hp _ hu))⟩
  · intro x
    rw [abs_of_pos (u.pos x)]
    exact (hb u hu x).2.trans ((le_abs_self b).trans (by
      unfold C
      linarith [show 0 ≤ L*(3:ℝ)^(1/4:ℝ) by positivity]))
  · intro x y
    rw [← Real.norm_eq_abs]
    exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hj.1.differentiable one_ne_zero z)
      (fun z _ => (derivative_cap hL.le hj.2 z).trans
        (le_add_of_nonneg_left (by positivity))) (mem_univ y) (mem_univ x)

def RowCap (S : Set Medium) (D : Operators) (a b : ℝ) :=
  ∃ R δ : ℝ, 0 ≤ R ∧ 0 < δ ∧ ∀ x ∈ S, ∀ h : ℝ, 0 < h → h < δ →
    ∀ k ∈ Icc (a/h) (b/h), rowControl (diskRow 2 (D.r x.n k)) R

theorem cap_from_gains {m : Medium → ℝ → Plane → ℝ} (hc : 0 ≤ C) {δ : ℝ}
    (hd : 0 < δ) (hg : ∀ x ∈ S, ∀ h : ℝ, 0 < h → h < δ →
      BandGains D x.n (m x h) a b h 2 C) : RowCap S D a b :=
  ⟨C,δ,hc,hd,fun x hx h hh hs k hk => (hg x hx h hh hs k hk).original⟩

set_option maxHeartbeats 900000 in
theorem local_rows (grad : PoissonGradient A) (hA : 0 ≤ A) (pr : PriorClass S)
    (c : ClassicalFacts H) (hd : 0 < d) (hL : 3/2 < L)
    (hc : PhysicalCuts D G L) (he : ∀ m ∈ G, Eligible d m) (hS : media S ⊆ G)
    (ha : 0 < a) (hr : RowCap S D a b) : SingleRows S D a b := by
  intro γ hγ
  obtain ⟨C,P,hC,hP,hcoef⟩ := pr
  obtain ⟨R,δ,hR,hδ,hrow⟩ := hr
  obtain ⟨Z,hZ,hlip⟩ := lip_plateau hγ
  obtain ⟨B,M,hB,hM,hb⟩ := elliptic_tail hγ (sq_nonneg b) hC hP hR
  have hprice := grad_le hA (sq_nonneg b) hC hZ hR
  refine ⟨B,gradPrice A (b^2) C Z R,M,0,min δ (1/4),hB,by linarith,hM,le_rfl,
    by positivity,?_⟩
  intro x hx h hh hs k hk
  obtain ⟨hn,hprior⟩ := hcoef x hx
  obtain ⟨ht,hsmall⟩ := lt_min_iff.mp hs
  have hr := hrow x hx h hh ht k hk
  have hk' := (div_pos ha hh).trans_le hk.1
  have hq : (h*k)^2 ≤ b^2 := pow_le_pow_left₀ (mul_pos hh hk').le
    (by rw [mul_comm]; exact (le_div_iff₀ hh).mp hk.2) 2
  have hm := hS (show x.n ∈ media S from ⟨x,hx,rfl⟩)
  have h₁ := hc.total x.n hm k hk'
  have h₂ := hc.angular x.n hm k hk'
  have h₃ : Continuous (D.r x.n k) := continuous_iff_continuousAt.mpr (fun y =>
    (positive_rows c hd hL hc hm (he _ hm) (y,k) hk').comp (f := fun z : Plane => (z,k)) (x := y)
      (continuousAt_id.prodMk continuousAt_const))
  obtain ⟨hc',hi,hs'⟩ := smooth_original grad hA hn hh hsmall.le hk' hq h₁ h₂ hr h₃ hγ hZ hlip
  refine ⟨row_enlarge hr (by linarith),hc',hi,hs',?_⟩
  rw [add_zero,Real.rpow_two]
  exact hb x.n hn hprior h k hh (by linarith) hk' hq _ _ h₁ h₂ hr

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
