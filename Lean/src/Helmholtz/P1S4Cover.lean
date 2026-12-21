import Helmholtz.P1S4ClockFactor
import Helmholtz.P1S4Motion
import Helmholtz.P1S4Propagate

/-! Lemma 4.2, C. Convert the physical propagation experiment
to bounded-generator evolution, with positive and negative times
and even the single zero-length step handled explicitly. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution
open Helmholtz.P1S4Profile Helmholtz.P1S4Calculus Helmholtz.P1Polygon
open scoped InnerProduct SchwartzMap
namespace Helmholtz.P1S4Moving

variable {χ : ℝ → ℝ} {q g : 𝓢(ℝ,ℂ)} {J : Op} {t d h : ℝ}

theorem clock_point (H : Clock χ q g) (h t : ℝ) (z : ℂ) :
    time χ h t z = character (-t/h) (q z.re) * time χ h 0 z := by
  by_cases he : χ (energy z) = 0
  · simp [time,he]
  have hs : z.re⁻¹ - 1 ∈ tsupport χ := subset_tsupport χ he
  rw [H.active z.re hs]
  simp only [time,character,energy,neg_zero,zero_mul,zero_div,Complex.ofReal_zero,
    Complex.exp_zero,one_mul,Complex.ofReal_div,Complex.ofReal_mul]
  congr 2
  ring

theorem clock_shift (H : Clock χ q g) (hj : IsSelfAdjoint J) (h t : ℝ) :
    propagator J χ h t = wave (smooth J q) (-t/h) * propagator J χ h 0 := by
  rw [H.compose hj,propagator,propagator]
  have hc := continuous_time H.data.smooth.continuous H.data.compact H.data.positive h 0
  refine (cfc_congr (a:=J) (f:=time χ h t)
    (g:=fun z => character (-t/h) (q z.re) * time χ h 0 z)
    (fun z _ => clock_point H h t z)).trans ?_
  have hd : Continuous (fun z : ℂ => character (-t/h) (q z.re)) :=
    (show Continuous (character (-t/h)) by unfold character; fun_prop).comp
      (q.continuous.comp Complex.continuous_re)
  exact cfc_mul _ _ _ hd.continuousOn hc.continuousOn

def speed (h t : ℝ) := -t/(h*|t|)
def duration (t d : ℝ) := |t|/(mesh t d:ℝ)
def orbit (Q V : Op) (h t d : ℝ) (j : ℕ) :=
  stage Q (speed h t) ((j:ℝ)*duration t d) * V

theorem orbit_zero (Q V : Op) (h t d : ℝ) : orbit Q V h t d 0 = V := by
  rw [orbit,Nat.cast_zero,zero_mul,stage_zero,one_mul]

theorem orbit_step (Q V : Op) (h t d : ℝ) (j : ℕ) :
    orbit Q V h t d (j+1) =
      stage Q (speed h t) (duration t d) * orbit Q V h t d j := by
  rw [orbit,orbit,Nat.cast_succ,add_mul,one_mul,add_comm,stage_add,mul_assoc]

theorem orbit_norm {Q : Op} (hq : IsSelfAdjoint Q) (V : Op) (h t d : ℝ) (j : ℕ) :
    ‖orbit Q V h t d j‖ ≤ ‖V‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (bounded hq _ _))

theorem duration_total (t d : ℝ) : (mesh t d:ℝ)*duration t d = |t| := by
  have hn : 0 < (mesh t d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  rw [duration]
  field_simp

theorem speed_total (h t : ℝ) : speed h t * |t| = -t/h := by
  by_cases ht : t = 0
  · simp [speed,ht]
  rw [speed,← div_div,mul_comm,mul_div_cancel₀ _ (abs_ne_zero.mpr ht)]

theorem orbit_last (H : Clock χ q g) (hj : IsSelfAdjoint J) (D : Op) (h t d : ℝ) :
    orbit (smooth J q) (propagator J χ h 0 * D) h t d (mesh t d) =
      propagator J χ h t * D := by
  rw [orbit,duration_total,stage,speed_total,clock_shift H hj h t,mul_assoc]

#print axioms clock_point
#print axioms clock_shift
#print axioms orbit_zero
#print axioms orbit_step
#print axioms orbit_norm
#print axioms duration_total
#print axioms speed_total
#print axioms orbit_last
end Helmholtz.P1S4Moving
end

/-! Lemma 4.2, C. An enlarged smooth spectral cutoff is
the identity on the physical input and commutes with the whole
bounded-clock trajectory. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution
open Helmholtz.P1S4Profile Helmholtz.P1S4Calculus
open scoped InnerProduct SchwartzMap
namespace Helmholtz.P1S4Moving

variable {χ η : ℝ → ℝ} {q g : 𝓢(ℝ,ℂ)} {J : Op}

theorem enlarged (H : Profile χ) (G : Profile η)
    (he : ∀ t ∈ tsupport χ, η t = 1) (J : Op) (D : Op) (h : ℝ) :
    propagator J η h 0 * (propagator J χ h 0 * D) = propagator J χ h 0 * D := by
  rw [← mul_assoc,propagator,propagator,← cfc_mul _ _ _
    (continuous_time G.smooth.continuous G.compact G.positive h 0).continuousOn
    (continuous_time H.smooth.continuous H.compact H.positive h 0).continuousOn]
  refine congrArg (· * D) (cfc_congr fun z _ => ?_)
  by_cases hχ : χ (energy z) = 0
  · simp [time,hχ]
  simp [time,he _ (subset_tsupport χ hχ)]

theorem commutes (H : Clock χ q g) (G : Profile η) (hj : IsSelfAdjoint J) (h a t : ℝ) :
    Commute (propagator J η h 0) (stage (smooth J q) a t) := by
  have hc : ContinuousOn (time η h 0) (spectrum ℂ J) :=
    (continuous_time G.smooth.continuous G.compact G.positive h 0).continuousOn
  have hd : Continuous (fun z : ℂ => character (a*t) (q z.re)) :=
    (show Continuous (character (a*t)) by unfold character; fun_prop).comp
      (q.continuous.comp Complex.continuous_re)
  rw [stage,H.compose hj]
  rw [Commute,SemiconjBy]
  rw [propagator,← cfc_mul _ _ _ hc hd.continuousOn,← cfc_mul _ _ _ hd.continuousOn hc]
  exact cfc_congr fun z _ => mul_comm _ _

#print axioms enlarged
#print axioms commutes
end Helmholtz.P1S4Moving
end

/-! Lemma 4.2, C. One common constant for local interactions
and the error of the finite partition. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4TubeOps
namespace Helmholtz.P1S4Moving

variable {h τ C D M : ℝ} {X : Op}

def relax (w : Tube X h τ C M) (hh : 0 < h) (hd : C ≤ D) : Tube X h τ D M where
  Z := w.Z
  R := w.R
  cutoff := w.cutoff.trans hd
  endError := w.endError.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  initial := fun u hu i hi => (w.initial u hu i hi).trans
    (mul_le_mul_of_nonneg_right hd (small_nonneg hh _))
  outer := fun u hu t ht => (w.outer u hu t ht).trans hd
  continuous := w.continuous
  diff := w.diff
  derivative := fun u hu i hi t ht => (w.derivative u hu i hi t ht).trans
    (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (gap_nonneg hh))
        (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hd (small_nonneg hh _)))

#print axioms relax
end Helmholtz.P1S4Moving
end

/-! Lemma 4.2, C. Static insertion into the *uncut* orbit.
The exterior propagation estimate uses the same transport
argument as an internal box. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution
open Helmholtz.P1S4Profile Helmholtz.P1S4Calculus Helmholtz.P1Polygon
open Helmholtz.P1S4TubeOps
open scoped InnerProduct SchwartzMap
namespace Helmholtz.P1S4Moving

variable {Q V X L : Op} {a T h C M τ : ℝ}

def mass (C T M : ℝ) := C^4 + loss (C^4) T M

theorem mass_ge (hc : 1 ≤ C) (T M : ℝ) : C^4 ≤ mass C T M :=
  le_add_of_nonneg_right (loss_pos (by positivity : 0 < C^4) T M).le

theorem mass_pos (hc : 1 ≤ C) (T M : ℝ) : 0 < mass C T M :=
  lt_of_lt_of_le (by positivity) (mass_ge hc T M)

theorem elapsed {j : ℕ} {t d : ℝ} (hj : j ≤ mesh t d) (ht : |t| ≤ T) :
    (j:ℝ)*duration t d ∈ Icc 0 T := by
  have hp : 0 ≤ duration t d := by unfold duration; positivity
  exact ⟨by positivity,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hp).trans
    ((duration_total t d).le.trans ht)⟩

theorem exterior (hq : IsSelfAdjoint Q) (hx : ‖X‖ ≤ C) (hv : ‖V‖ ≤ C)
    (hc : 1 ≤ C) (hh : 0 < h) (h1 : h ≤ 1) (ht : τ ∈ Icc 0 T)
    (w : Walls X V Q a τ h C M) :
    ‖X * (stage Q a τ * V)‖ ≤ loss (C^4) T M * h^M := by
  rw [← mul_assoc]
  exact step hh h1 (by positivity) ht.1 ht.2 _ (w.tube hq hx hv hc hh h1)

theorem inserted {ι : Type} [Fintype ι] {P : ι → Op}
    (hq : IsSelfAdjoint Q) (hx : ‖X‖ ≤ C) (hv : ‖V‖ ≤ C)
    (hc : 1 ≤ C) (hh : 0 < h) (h1 : h ≤ 1) (ht : τ ∈ Icc 0 T)
    (w : Walls X V Q a τ h C M)
    (hL : L * V = V) (hcomm : Commute L (stage Q a τ))
    (he : ‖(1-X - ∑ i, P i) * L‖ ≤ C*h^M) :
    ‖stage Q a τ * V - ∑ i, P i * (stage Q a τ * V)‖ ≤ mass C T M * h^M := by
  have h₁ : L * (stage Q a τ * V) = stage Q a τ * V := by
    rw [← mul_assoc,hcomm.eq,mul_assoc,hL]
  have h₂ : stage Q a τ * V - ∑ i, P i * (stage Q a τ * V) =
      ((1-X - ∑ i, P i) * L)*(stage Q a τ * V) + X * (stage Q a τ * V) := by
    rw [mul_assoc,h₁,sub_mul,sub_mul,one_mul,Finset.sum_mul]
    abel
  have h₃ := (norm_mul_le (stage Q a τ) V).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (bounded hq _ _)).trans hv)
  rw [h₂,mass,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (exterior hq hx hv hc hh h1 ht w))
  refine (norm_mul_le _ _).trans ((mul_le_mul he h₃ (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_right_comm,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by decide : 2 ≤ 4)) (by positivity)

#print axioms mass_ge
#print axioms mass_pos
#print axioms elapsed
#print axioms exterior
#print axioms inserted
end Helmholtz.P1S4Moving
end

/-! Lemma 4.2, C. Static local data. There is no propagated
operator, time-dependent partition error or transported state
among the fields of Cover. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution
open Helmholtz.P1S4Propagate Helmholtz.P1Polygon
open scoped InnerProduct
namespace Helmholtz.P1S4Moving

structure Cover (j : ℕ) (start goal : Pair → Prop) (edge : Pair → Pair → Prop)
    (K : Set Pair) (B V Q L : Op) (t T d h C M : ℝ) where
  X : Op
  P : Fin j → Op
  center : Fin j → Pair
  inside : ∀ i, center i ∈ K
  target : ‖B‖ ≤ C
  source : ‖V‖ ≤ C
  boxes : ∀ i, ‖P i‖ ≤ C
  outer : ‖X‖ ≤ C
  initial : ∀ i, ¬ start (center i) → ‖P i * V‖ ≤ C*h^M
  terminal : ∀ i, ¬ goal (center i) → ‖B * P i‖ ≤ C*h^M
  partition : ‖(1-X - ∑ i, P i) * L‖ ≤ C*h^M
  far : ∀ τ ∈ Icc 0 T, Walls X V Q (speed h t) τ h C M
  localize : ∀ i k, ¬ edge (center i) (center k) →
    Walls (P k) (P i) Q (speed h t) (duration t d) h C M

variable {j : ℕ} {beginAt endAt : Pair → Prop} {edge : Pair → Pair → Prop}
    {K : Set Pair} {B V Q L : Op} {t T d h C M : ℝ}

def Cover.frame (G : Cover j beginAt endAt edge K B V Q L t T d h C M)
    (hq : IsSelfAdjoint Q) (hc : 1 ≤ C) (hh : 0 < h) (h1 : h ≤ 1) (ht : |t| ≤ T)
    (hl : L * V = V) (hcomm : ∀ s, Commute L (stage Q (speed h t) s)) :
    Frame beginAt endAt edge K t d h C (mass C T M) M (orbit Q V h t d)
      (fun _ => stage Q (speed h t) (duration t d)) G.P B where
  center := G.center
  inside := G.inside
  evolve := fun k _ => orbit_step Q V h t d k
  full := fun k _ => (orbit_norm hq V h t d k).trans G.source
  cutoff := G.target
  localStep := fun _ _ i => (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (bounded hq _ _)).trans (G.boxes i))
  partition := fun _ hk =>
    inserted hq G.outer G.source hc hh h1 (elapsed hk ht) (G.far _ (elapsed hk ht))
      hl (hcomm _) G.partition
  initial := by
    intro i hi
    rw [orbit_zero]
    exact (G.initial i hi).trans (mul_le_mul_of_nonneg_right
      ((le_self_pow₀ hc (by decide : (4:ℕ) ≠ 0)).trans (mass_ge hc _ _)) (by positivity))
  terminal := fun i hi => (G.terminal i hi).trans (mul_le_mul_of_nonneg_right
    ((le_self_pow₀ hc (by decide : (4:ℕ) ≠ 0)).trans (mass_ge hc _ _)) (by positivity))
  tubes := fun _ _ i k he => relax
    ((G.localize i k he).tube hq (G.boxes k) (G.boxes i) hc hh h1) hh (mass_ge hc T M)

#print axioms Cover.frame
end Helmholtz.P1S4Moving
end
