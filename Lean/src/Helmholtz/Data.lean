import Mathlib

/-!
Manuscript 130–180 and 241–252. Far fields are functions of both angles
parametrised by arc length in [0,2π). The forward PDE map is a parameter.
The bundled representatives prevent an infinite integral from silently
becoming zero after conversion from extended nonnegative reals.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Helmholtz.Data

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Contrast := Lp (α := Plane) ℝ 2
abbrev BoundedContrast := Lp (α := Plane) ℝ ∞
def angles : Set ℝ := Ico 0 (2 * Real.pi)
def arcPair : Measure (ℝ × ℝ) := volume.restrict (angles ×ˢ angles)
abbrev Pattern := Lp ℂ 2 arcPair

/-- Squared slowness with two representatives of the same contrast. -/
structure Medium where
  n : Plane → ℝ
  cont : Continuous n
  pos : ∀ x, 0 < n x
  exterior : ∀ x, 1 ≤ ‖x‖ → n x = 1
  l2 : Contrast
  linf : BoundedContrast
  l2_ae : ∀ᵐ x ∂(volume : Measure Plane), l2 x = n x - 1
  linf_ae : ∀ᵐ x ∂(volume : Measure Plane), linf x = n x - 1

abbrev Forward := Medium → ℝ → Pattern

def mismatch (F : Forward) (a b : Medium) (k : ℝ) : ℝ := ‖F a k - F b k‖
def energyError (a b : Medium) : ℝ := ‖a.l2 - b.l2‖
def uniformError (a b : Medium) : ℝ := ‖a.linf - b.linf‖
def band (K : ℝ) : Set ℝ := Icc (K/2) K
def mean (e : ℝ → ℝ) (K : ℝ) : ℝ := 2 / K * ∫ k in band K, e k
def maximum (e : ℝ → ℝ) (I : Set ℝ) : ℝ := sSup (e '' I)

theorem mismatch_nonneg (F : Forward) (a b : Medium) (k : ℝ) :
    0 ≤ mismatch F a b k := norm_nonneg _

/-- From equality of two elements of L² to pointwise equality of the media. -/
theorem pointwise_of_zero {a b : Medium} (h : energyError a b = 0) : a.n = b.n := by
  have heq : a.l2 = b.l2 := sub_eq_zero.mp (norm_eq_zero.mp h)
  have ha : ∀ᵐ x ∂(volume : Measure Plane), a.n x = b.n x := by
    filter_upwards [a.l2_ae, b.l2_ae] with x hx hy
    rw [heq] at hx
    linarith
  exact (Continuous.ae_eq_iff_eq (volume : Measure Plane) a.cont b.cont).mp ha

/-- The nonempty bounded case is essential for a real-valued supremum. -/
theorem max_le_iff {e : ℝ → ℝ} {I : Set ℝ} {δ : ℝ}
    (hi : I.Nonempty) (hb : BddAbove (e '' I)) :
    maximum e I ≤ δ ↔ ∀ k ∈ I, e k ≤ δ := by
  constructor
  · intro h k hk
    exact (le_csSup hb (mem_image_of_mem e hk)).trans h
  · intro h
    exact csSup_le (hi.image e) (by rintro _ ⟨k, hk, rfl⟩; exact h k hk)

/-- A uniform error over the high band controls the normalised mean.
Integrability is explicit, so a divergent integral cannot witness the bound. -/
theorem mean_le {e : ℝ → ℝ} {K δ : ℝ} (hK : 0 < K)
    (he : IntegrableOn e (band K)) (hs : ∀ k ∈ band K, e k ≤ δ) :
    mean e K ≤ δ := by
  have hc : IntegrableOn (fun _ : ℝ => δ) (band K) := by
    exact continuousOn_const.integrableOn_compact isCompact_Icc
  have hmono : (∫ k in band K, e k) ≤ ∫ _ in band K, δ :=
    integral_mono_ae he hc (ae_restrict_of_forall_mem measurableSet_Icc hs)
  have hvol : (volume (band K)).toReal = K - K / 2 := by
    rw [band, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  unfold mean
  refine (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ (2 : ℝ) / K)).trans ?_
  rw [setIntegral_const, Measure.real, hvol, smul_eq_mul]
  apply le_of_eq
  field_simp
  <;> ring

/-- Admissible errors in the definition of Ω. The data test can be a
mean constraint or a pointwise one, with no choice of a maximising pair. -/
def errors (S : Set Medium) (J : Medium → Medium → ℝ)
    (Test : Medium → Medium → Prop) : Set ℝ :=
  {x | ∃ a ∈ S, ∃ b ∈ S, Test a b ∧ J a b = x}

def modulus (S : Set Medium) (J : Medium → Medium → ℝ)
    (Test : Medium → Medium → Prop) : ℝ := sSup (errors S J Test)

def onSet (F : Forward) (I : Set ℝ) (δ : ℝ) (a b : Medium) : Prop :=
  ∀ k ∈ I, mismatch F a b k ≤ δ

def onMean (F : Forward) (K δ : ℝ) (a b : Medium) : Prop :=
  mean (mismatch F a b) K ≤ δ

def omega (S : Set Medium) (F : Forward) (J : Medium → Medium → ℝ)
    (I : Set ℝ) (δ : ℝ) := modulus S J (onSet F I δ)

theorem sandwich {S : Set Medium} {J : Medium → Medium → ℝ}
    {P : Medium → Medium → Prop} {L U : ℝ}
    (upper : ∀ a ∈ S, ∀ b ∈ S, P a b → J a b ≤ U)
    (lower : ∃ a ∈ S, ∃ b ∈ S, P a b ∧ L ≤ J a b) :
    L ≤ modulus S J P ∧ modulus S J P ≤ U := by
  obtain ⟨a, ha, b, hb, hab, hl⟩ := lower
  have hmem : J a b ∈ errors S J P := ⟨a, ha, b, hb, hab, rfl⟩
  have hbnd : ∀ x ∈ errors S J P, x ≤ U := by
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact upper x hx y hy hxy
  exact ⟨hl.trans (le_csSup ⟨U, hbnd⟩ hmem), csSup_le ⟨_, hmem⟩ hbnd⟩

/-- Lines 267–281. The same lower example controls the entire band,
each single frequency, and the mean. Upper rates may differ. -/
theorem three_moduli {S : Set Medium} {F : Forward} {J : Medium → Medium → ℝ}
    {L U V K δ : ℝ} (hK : 0 < K)
    (hi : ∀ a ∈ S, ∀ b ∈ S, IntegrableOn (mismatch F a b) (band K))
    (hband : ∀ a ∈ S, ∀ b ∈ S, onMean F K δ a b → J a b ≤ U)
    (hsingle : ∀ a ∈ S, ∀ b ∈ S, ∀ k ∈ band K, mismatch F a b k ≤ δ → J a b ≤ V)
    (witness : ∃ a ∈ S, ∃ b ∈ S, onSet F (band K) δ a b ∧ L ≤ J a b) :
    (L ≤ omega S F J (band K) δ ∧ omega S F J (band K) δ ≤ U) ∧
    (L ≤ modulus S J (onMean F K δ) ∧ modulus S J (onMean F K δ) ≤ U) ∧
    ∀ k ∈ band K, L ≤ omega S F J {k} δ ∧ omega S F J {k} δ ≤ V := by
  have bridge : ∀ a ∈ S, ∀ b ∈ S, onSet F (band K) δ a b → onMean F K δ a b :=
    fun a ha b hb h => mean_le hK (hi a ha b hb) h
  refine ⟨sandwich (fun a ha b hb h => hband a ha b hb (bridge a ha b hb h)) witness, ?_⟩
  obtain ⟨a, ha, b, hb, h, hL⟩ := witness
  refine ⟨sandwich hband ⟨a, ha, b, hb, bridge a ha b hb h, hL⟩, ?_⟩
  intro k hk
  refine sandwich (P := onSet F {k} δ)
    (fun x hx y hy hxy => hsingle x hx y hy k hk (hxy k rfl)) ?_
  refine ⟨a, ha, b, hb, ?_, hL⟩
  intro j hj
  exact h j (by rwa [show j = k from hj])

#print axioms mismatch_nonneg
#print axioms pointwise_of_zero
#print axioms max_le_iff
#print axioms mean_le
#print axioms sandwich
#print axioms three_moduli

end Helmholtz.Data
end
