import Helmholtz.P1S4Sweep
import Helmholtz.P1S4Cover
import Helmholtz.P1S4Static

/-! Lemma 4.2, C. Uniform signed velocities, including
a zero propagation time. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1Polygon
open Helmholtz.P1S4Moving Helmholtz.P1S4Propagate
namespace Helmholtz.P1S4Principal

def signed (t : ℝ) (z : Pair) := (t / |t|) • z

def pace (d σ : ℝ) := 4*(d+σ)

variable {d C t σ : ℝ}

theorem duration_bound (hd : 0 < d) (t : ℝ) : duration t d ∈ Icc 0 d := by
  have hn : 0 < (mesh t d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  refine ⟨by unfold duration; positivity,(div_le_iff₀ hn).mpr ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))

theorem signed_norm (t : ℝ) (z : Pair) : ‖signed t z‖ ≤ ‖z‖ := by
  by_cases ht : t = 0
  · simp [signed,ht]
  rw [signed,norm_smul,Real.norm_eq_abs,abs_div,abs_abs,div_self (abs_ne_zero.mpr ht),one_mul]

theorem signed_sub (t : ℝ) (z y : Pair) : ‖signed t z - signed t y‖ ≤ ‖z-y‖ := by
  rw [signed,signed,← smul_sub]
  exact signed_norm t _

theorem signed_time (t d : ℝ) (z : Pair) :
    duration t d • signed t z = (t / (mesh t d:ℝ)) • z := by
  by_cases ht : t = 0
  · simp [signed,ht]
  have hn : 0 < (mesh t d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  rw [signed,duration,smul_smul,show |t|/(mesh t d:ℝ)*(t/|t|) = t/(mesh t d:ℝ) by field_simp]

theorem pace_bounds (hd : d ∈ Icc 0 1) (hs : σ ∈ Icc 0 1) :
    pace d σ ∈ Icc 0 8 := by
  unfold pace
  exact ⟨by linarith [hd.1,hs.1],by linarith [hd.2,hs.2]⟩

theorem reach {τ s : ℝ} {x V z : Pair} (hd : d ∈ Icc 0 1) (hs : σ ∈ Icc 0 1)
    (hτ : τ ≤ d) (ht : s ∈ Icc 0 τ) (hv : ‖V‖+12 ≤ C)
    (hz : ‖z-center x V τ s‖ ≤ 3*d^2 + pace d σ * τ) :
    ‖z-x‖ ≤ C*d := by
  have h₀ := ht.1.trans ht.2
  have h₁ : ‖center x V τ s - x‖ ≤ d*‖V‖ := by
    rw [center,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr ht.2)]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _)
  have h₂ := mul_le_mul (pace_bounds hd hs).2 hτ h₀ (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_right hv hd.1
  refine (norm_sub_le_norm_sub_add_norm_sub z (center x V τ s) x).trans ?_
  nlinarith [mul_le_of_le_one_right hd.1 hd.2,hd.1]

#print axioms duration_bound
#print axioms signed_norm
#print axioms signed_sub
#print axioms signed_time
#print axioms pace_bounds
#print axioms reach
end Helmholtz.P1S4Principal
end

/-! Lemma 4.2, C. The local principal inequality follows
from just one bound on the limiting velocity on a ball of
radius Cd, and one comparison of order d with the actual field. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1Polygon
open Helmholtz.P1S4Moving Helmholtz.P1S4Propagate
namespace Helmholtz.P1S4Principal

variable {d C t σ : ℝ} {x z y : Pair} {Y W : Pair → Pair}

def tube (x : Pair) (Y : Pair → Pair) (t d σ : ℝ) (N : ℕ) :=
  shell x (signed t (Y x)) (d^2) (pace d σ) (duration t d) N

theorem tube_decrease (hd : 0 < d) (h1 : d ≤ 1) (hs : σ ∈ Icc 0 1)
    (hv : ‖Y x‖+12 ≤ C)
    (hY : ∀ z, ‖z-x‖ ≤ C*d → ‖Y z-Y x‖ ≤ σ)
    (hW : ∀ z, ‖z-x‖ ≤ C*d → ‖W z-Y z‖ ≤ d)
    {s : ℝ} (ht : s ∈ Icc 0 (duration t d)) (N i : ℕ) (z : Pair) :
    directional (tube x Y t d σ N i) s z (signed t (W z)) ≤ 0 := by
  have hb := (pace_bounds ⟨hd.le,h1⟩ hs).1
  have ha : 0 < d^2 := by positivity
  have hr := radius_range ha hb ht N i
  refine decrease ((by positivity : (0:ℝ) ≤ 2*d^2).trans hr.1) (gap_pos ha N) ?_
  intro hz
  have hx : ‖signed t (Y x)‖+12 ≤ C := (add_le_add (signed_norm t _) (le_refl 12)).trans hv
  have hu := reach ⟨hd.le,h1⟩ hs (duration_bound hd t).2 ht hx (hz.le.trans hr.2)
  have hl := (signed_sub t (W z) (Y x)).trans
    ((norm_sub_le_norm_sub_add_norm_sub (W z) (Y z) (Y x)).trans
      (add_le_add (hW _ hu) (hY _ hu)))
  unfold pace
  linarith [hs.1]

theorem shell_start {a b τ : ℝ} {V : Pair} {N i : ℕ}
    (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 ≤ τ) (hz : ‖z-y‖ ≤ a)
    (h : shell x V a b τ N i 0 z ≠ 0) :
    ‖x-y-τ • V‖ ≤ 4*a + b*τ := by
  have h₀ : (0:ℝ) ∈ Icc 0 τ := ⟨le_rfl,ht⟩
  have h₁ := (shell_bound ha hb h₀ h).le.trans (radius_range ha hb h₀ N i).2
  have he : x-y-τ • V = (z-y) - (z-center x V τ 0) := by
    rw [center,zero_sub,neg_smul]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add hz h₁).trans_eq (by ring))

theorem tube_start {N i : ℕ} (hd : 0 < d) (h1 : d ≤ 1) (hs : σ ∈ Icc 0 1)
    (hv : ‖Y x‖+12 ≤ C) (hY : ‖x-y‖ ≤ C*d → ‖Y x-Y y‖ ≤ σ)
    (hz : ‖z-y‖ ≤ d^2) (h : tube x Y t d σ N i 0 z ≠ 0) :
    ‖x-y-(t/(mesh t d:ℝ)) • Y y‖ ≤ C * (d^2 + d*σ) := by
  let τ := duration t d
  have ht := duration_bound hd t
  have hb := (pace_bounds ⟨hd.le,h1⟩ hs).1
  have h₁ := shell_start (by positivity : 0 < d^2) hb ht.1 hz h
  have h₂ : ‖x-y‖ ≤ C*d := by
    have hp := (pace_bounds ⟨hd.le,h1⟩ hs).2
    have h₃ := (norm_le_norm_sub_add (x-y) (τ • signed t (Y x))).trans
      (add_le_add h₁ le_rfl)
    rw [norm_smul,Real.norm_of_nonneg ht.1] at h₃
    have hu := mul_le_mul ht.2 (signed_norm t (Y x)) (norm_nonneg _) hd.le
    have hk := mul_le_mul hp ht.2 ht.1 (by norm_num)
    have hx := mul_le_mul_of_nonneg_right hv hd.le
    nlinarith [mul_le_of_le_one_right hd.le h1]
  have h₃ : ‖τ • (signed t (Y x) - signed t (Y y))‖ ≤ d*σ := by
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact mul_le_mul ht.2 ((signed_sub t _ _).trans (hY h₂)) (norm_nonneg _) hd.le
  have h₄ : x-y-(t/(mesh t d:ℝ)) • Y y =
      x-y-τ • signed t (Y x) + τ • (signed t (Y x)-signed t (Y y)) := by
    rw [smul_sub]
    unfold τ
    rw [signed_time,signed_time]
    abel
  rw [h₄]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₃).trans ?_)
  have hu := mul_le_mul_of_nonneg_left ht.2 hb
  have hk : 12 ≤ C := by linarith [norm_nonneg (Y x)]
  unfold pace at hu ⊢
  nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg d),
    mul_le_mul_of_nonneg_right hk (mul_nonneg hd.le hs.1),mul_nonneg hd.le hs.1]

#print axioms tube_decrease
#print axioms shell_start
#print axioms tube_start
end Helmholtz.P1S4Principal
end

/-! Lemma 4.2, C. Choose the mesh before the nesting depth
and the eventual frequency threshold after the mesh. The
dissipation and separation statements are simultaneous for
all phase boxes, times and numbers of nested cutoffs. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1Polygon
open Helmholtz.P1S4Moving Helmholtz.P1S4Propagate Helmholtz.P1S4Selection
namespace Helmholtz.P1S4Principal

variable {Y W : Pair → Pair} {d C t : ℝ} {ω : ℝ → ℝ} {x y : Pair}

def Useful (x y : Pair) (W : Pair → Pair) (t d : ℝ) (N : ℕ)
    (A : ℕ → ℝ → Pair → ℝ) : Prop :=
  (∀ i, ContDiff ℝ (↑(⊤:ENat)) (Function.uncurry (A i))) ∧
  (∀ i s z, 0 ≤ A i s z ∧ A i s z ≤ 1) ∧
  (∀ z, ‖z-x‖ ≤ d^2 → A N (duration t d) z = 1) ∧
  (∀ i z, ‖z-y‖ ≤ d^2 → A i 0 z = 0) ∧
  (∀ i < N, ∀ s ∈ Icc 0 (duration t d), ∀ z, A (i+1) s z ≠ 0 → A i s z = 1) ∧
  ∀ i s, s ∈ Icc 0 (duration t d) → ∀ z, directional (A i) s z (signed t (W z)) ≤ 0

theorem useful (hd : 0 < d) (h1 : d ≤ 1) (hs : ω (C*d) ∈ Icc 0 1)
    (hv : ‖Y x‖+12 ≤ C)
    (hY : ∀ z, ‖z-x‖ ≤ C*d → ‖Y z-Y x‖ ≤ ω (C*d))
    (hW : ∀ z, ‖z-x‖ ≤ C*d → ‖W z-Y z‖ ≤ d)
    (he : ¬ retained Y ω C t d y x) (N : ℕ) :
    Useful x y W t d N (tube x Y t d (ω (C*d)) N) := by
  have ha : 0 < d^2 := by positivity
  refine ⟨fun i => ball_smooth _ _ _ _ _ _, fun i s z =>
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    fun _ h => shell_target ha h _ _ _ _ _,?_,?_,?_⟩
  · intro i z hz
    by_contra h
    exact he (tube_start hd h1 hs hv (fun hy => by
      rw [norm_sub_rev] at hy
      rw [norm_sub_rev]
      exact hY _ hy) hz h)
  · exact fun _ hi _ ht _ hz => shell_nested ha (pace_bounds ⟨hd.le,h1⟩ hs).1 ht hi hz
  exact fun _ _ ht _ => tube_decrease hd h1 hs hv hY hW ht _ _ _

theorem geometry {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ}
    (hl : Limit m σ a) {K : Set Pair} (hk : IsCompact K)
    (hw : Monotone ω) (ho : ContinuousAt ω 0) (hz : ω 0 = 0)
    (hY : ∀ z ∈ K, ∀ x ∈ K, ‖Hamilton a z-Hamilton a x‖ ≤ ω ‖z-x‖)
    (hc : 0 < C) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ l in atTop,
      ∀ x ∈ K, (∀ z, ‖z-x‖ ≤ C*d → z ∈ K) → ‖Hamilton a x‖+12 ≤ C →
      ∀ y t, ¬retained (Hamilton a) ω C t d y x → ∀ N,
        Useful x y (Hamilton (m (σ l))) t d N (tube x (Hamilton a) t d (ω (C*d)) N) := by
  have ht : Tendsto (fun d => ω (C*d)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h₁ : Tendsto (fun d => C*d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x:=C)).mul
        (show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa only [hz,Function.comp_def] using ho.tendsto.comp h₁
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds zero_lt_one),ht.eventually (Iio_mem_nhds zero_lt_one)] with d hd h1 h2
  have hp : 0 < d := hd
  have hs : ω (C*d) ∈ Icc 0 1 :=
    ⟨hz.ge.trans (hw (mul_pos hc hp).le),(show ω (C*d) < 1 from h2).le⟩
  obtain ⟨δ,hδ,hu⟩ := P1S4Jet.closeness hk hl.2.1 hl.2.2.1 hp
  filter_upwards [hl.2.2.2 _ (hk.image continuous_fst) δ hδ] with l hq x hx hn hv y t he N
  apply useful hp (show d < 1 from h1).le hs hv _ _ he
  · exact fun z h => (hY _ (hn z h) _ hx).trans (hw h)
  exact fun z h => hu _ z (hn z h) (hq _ ⟨z,hn z h,rfl⟩)

#print axioms useful
#print axioms geometry
end Helmholtz.P1S4Principal
end
