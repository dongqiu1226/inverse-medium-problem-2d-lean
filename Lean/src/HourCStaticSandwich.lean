import HourCStaticEndpoints

/-!
Localizing the drift on both sides. The time derivative of the
cutoff need not be supported where its value is nonzero. Every
product here also contains an undifferentiated factor, which is
enough for the empty-support argument.
-/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}

def jetGram (X J : Op) := J† * X + X† * J

def production (X J Q : Op) (h t : ℝ) :=
  drift (gram X) (jetGram X J) (generator Q (speed h t))

theorem production_self {Q : Op} (hq : IsSelfAdjoint Q) (X J : Op) (h t : ℝ) :
    (production X J Q h t)† = production X J Q h t := by
  have hg := generator_adjoint hq (speed h t)
  simp only [production,drift,gram,jetGram,←star_eq_adjoint,map_add,map_sub,star_add,
    star_sub,star_mul,star_star,show star (generator Q (speed h t)) =
      -(generator Q (speed h t)) from (star_eq_adjoint _).trans hg,mul_neg,neg_mul]
  abel

set_option maxHeartbeats 1200000 in
theorem sandwich {D P : Op} (hd : D† = D) {r C : ℝ} (hc : ‖P‖ ≤ C)
    (hr : ‖D*(1-P)‖ ≤ r) : ‖D-P†*D*P‖ ≤ (1+C)*r := by
  have ha : ‖P†‖ ≤ C := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have he : D-P†*D*P = (D*(1-P))† + P†*(D*(1-P)) := by
    have hg : (D*(1-P))† = (1-P†)*D := by
      rw [←star_eq_adjoint,star_mul,star_sub,star_one,star_eq_adjoint P,star_eq_adjoint D,hd]
    rw [hg,sub_mul,one_mul,mul_sub,mul_one,mul_sub,mul_assoc]
    abel
  rw [he,add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans
    (mul_le_mul ha hr (norm_nonneg _) ((norm_nonneg _).trans ha))))
  rwa [ContinuousLinearMap.adjoint.norm_map]

theorem speed_bound (hh : 0 < h) (t : ℝ) : ‖speed h t‖ ≤ h⁻¹ := by
  by_cases ht : t = 0
  · simp [speed,ht,hh.le]
  rw [speed,Real.norm_eq_abs,abs_div,abs_neg,abs_mul,abs_of_pos hh,div_mul_eq_div_div,
    div_right_comm,abs_abs,div_self (abs_ne_zero.mpr ht),one_div]

theorem paid_generator (hh : 0 < h) (X : Op) (t : ℝ) {r : ℝ} (hx : ‖X‖ ≤ r*h) :
    ‖speed h t • (Complex.I • X)‖ ≤ r := by
  rw [norm_smul,norm_smul,Complex.norm_I,one_mul]
  exact (mul_le_mul (speed_bound hh t) hx (norm_nonneg _) (inv_nonneg.mpr hh.le)).trans_eq
    (by rw [mul_comm r h,inv_mul_cancel_left₀ hh.ne'])

set_option maxHeartbeats 1200000 in
theorem right_error (hh : 0 < h) (hu : h ≤ 1) {C : ℝ} (hc : 0 ≤ C)
    (X J Q P : Op) (t : ℝ) (N : ℕ)
    (h₁ : ‖J†*X*(1-P)‖ ≤ C*P1S4Moving.gap h^(order N + 40))
    (h₂ : ‖X†*J*(1-P)‖ ≤ C*P1S4Moving.gap h^(order N + 40))
    (h₃ : ‖X†*X*Q*(1-P)‖ ≤ C*P1S4Moving.gap h^(order N + 40))
    (h₄ : ‖Q*(X†*X)*(1-P)‖ ≤ C*P1S4Moving.gap h^(order N + 40)) :
    ‖production X J Q h t * (1-P)‖ ≤ 4*C*small h N := by
  rw [pow_add,gain_forty hh,←mul_assoc C] at h₁ h₂ h₃ h₄
  have hr := mul_le_of_le_one_right (mul_nonneg hc (small_nonneg hh N)) hu
  have he : production X J Q h t * (1-P) =
      (J†*X*(1-P)+X†*J*(1-P)) + speed h t • (Complex.I • (X†*X*Q*(1-P))) -
      speed h t • (Complex.I • (Q*(X†*X)*(1-P))) := by
    simp only [production,drift,gram,jetGram,generator,sub_mul,add_mul,mul_smul_comm,smul_mul_assoc]
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (h₁.trans hr) (h₂.trans hr)))
      (paid_generator hh _ t h₃))) (paid_generator hh _ t h₄)).trans_eq ?_)
  unfold small
  ring

theorem Family.single {A : Family} {θ : Param} (ha : A.Region θ s) :
    Product m h [.family A] (A.quant h θ s) (Function.support (A.test θ s)) :=
  .single ⟨θ,s,ha,rfl,rfl⟩

theorem Family.rate_single {A : Family} {θ : Param} (ha : A.Region θ s) :
    Product m h [.derivative A] (A.rate h θ s) univ :=
  .single ⟨θ,s,ha,rfl,rfl⟩

theorem Family.complement_single {A : Family} {θ : Param} (ha : A.Region θ s) :
    Product m h [.diff A] (1-A.quant h θ s) {z | A.test θ s z ≠ 1} :=
  .single ⟨θ,s,ha,rfl,rfl⟩

theorem Family.star_single {A : Family} {θ : Param} (ha : A.Region θ s) :
    Product m h [.adj (.family A)] ((A.quant h θ s)†) (Function.support (A.test θ s)) :=
  .single ⟨_,⟨θ,s,ha,rfl,rfl⟩,rfl⟩

theorem Family.star_rate {A : Family} {θ : Param} (ha : A.Region θ s) :
    Product m h [.adj (.derivative A)] ((A.rate h θ s)†) univ :=
  .single ⟨_,⟨θ,s,ha,rfl,rfl⟩,rfl⟩

def BoundedTests : Prop :=
  ∀ A : Family, ∃ C > (0:ℝ), ∀ h > 0, ∀ θ s, A.Region θ s → ‖A.quant h θ s‖ ≤ C

def Interior (A P : Family) (p : Program χ) (m : ℝ → Plane → ℝ) (N : ℕ) (E h : ℝ) :=
  ∀ θ s, A.Region θ s → ∀ φ r, P.Region φ r →
    (∀ z, A.test θ s z ≠ 0 → P.test φ r z = 1) →
    ∀ t : ℝ, let D := production (A.quant h θ s) (A.rate h θ s) (clockOp m p h) h t
    let Y := P.quant h φ r
    ‖D-Y†*D*Y‖ ≤ E*small h N

set_option maxHeartbeats 1000000 in
theorem nested (loc : Locality) (bounds : BoundedTests) (hm : Smoothing m)
    (hl : Limit m σ a) (p : Program χ) (A P : Family) (N : ℕ) :
    Along σ (Interior A P p m N) := by
  obtain ⟨D,hD,hd⟩ := bounds P
  have h₁ := loc _ (dilate_metric hm) [.adj (.derivative A),.family A,.diff P] (order N+40)
  have h₂ := loc _ (dilate_metric hm) [.adj (.family A),.derivative A,.diff P] (order N+40)
  have h₃ := loc _ (dilate_metric hm)
    [.adj (.family A),.family A,.clock χ p,.diff P] (order N+40)
  have h₄ := loc _ (dilate_metric hm)
    [.clock χ p,.adj (.family A),.family A,.diff P] (order N+40)
  obtain ⟨C,hC,g₁,g₂,g₃,g₄⟩ :=
    ((eventually_ge_atTop (0:ℝ)).and (h₁.and (h₂.and (h₃.and h₄)))).exists
  filter_upwards [eventually_ge_atTop ((1+D)*(4*C))] with E hE
  filter_upwards [large_h hl,hl.1.eventually (resolves hm),hl.1.eventually g₁,
    hl.1.eventually g₂,hl.1.eventually g₃,hl.1.eventually g₄] with l hh hj k₁ k₂ k₃ k₄
  intro θ s ha φ r hp hn t X Y
  have hQ : IsSelfAdjoint (clockOp m p (σ l)) := p.clock.self hj.2
  refine (sandwich (production_self hQ _ _ _ _) (hd _ hh.1 _ _ hp)
    (right_error hh.1 hh.2 hC _ _ _ _ t N ?_ ?_ ?_ ?_)).trans ?_
  · apply k₁ _ _ (((Family.star_rate ha).split (Family.single ha)).split (Family.complement_single hp))
    exact fun z h => h.2 (hn _ h.1.2)
  · apply k₂ _ _ (((Family.star_single ha).split (Family.rate_single ha)).split (Family.complement_single hp))
    exact fun z h => h.2 (hn _ h.1.1)
  · have hq : Product m (σ l) [.clock χ p] (clockOp m p (σ l)) univ := .single ⟨rfl,rfl⟩
    apply k₃ _ _ ((((Family.star_single ha).split (Family.single ha)).split hq).split
      (Family.complement_single hp))
    exact fun z h => h.2 (hn _ h.1.1.2)
  · have hq : Product m (σ l) [.clock χ p] (clockOp m p (σ l)) univ := .single ⟨rfl,rfl⟩
    apply k₄ _ _ ((hq.split ((Family.star_single ha).split (Family.single ha))).split
      (Family.complement_single hp))
    exact fun z h => h.2 (hn _ h.1.2.2)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hE (small_nonneg hh.1 _)

#print axioms production_self
#print axioms right_error
#print axioms nested
end Helmholtz.StaticConstruction
end
