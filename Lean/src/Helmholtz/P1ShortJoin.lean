import Helmholtz.Interfaces
import Helmholtz.P1Freeze

/-! Lemma 4.4, category C, lines 971–1034. Assemble both operator
norms in Interfaces.ShortInput. The kernel representations need only
hold on compactly supported L² signals, as in Interfaces.Represents. -/
noncomputable section
open MeasureTheory Set Filter Helmholtz.Interfaces Helmholtz.P1Short Helmholtz.P1Freeze
open scoped Topology

namespace Helmholtz.P1ShortJoin

def compactSignals : Set State := {f | ∃ R : ℝ, ∀ᵐ y : Data.Plane ∂volume, R ≤ ‖y‖ → f y = 0}

theorem compact_dense : Dense compactSignals := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  obtain ⟨g,hg,hclose,_,hmem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by simp)
      (ENNReal.ofReal_pos.mpr hp).ne'
  refine ⟨hmem.toLp g,?_,?_⟩
  · obtain ⟨R,hR⟩ := hg.isCompact.isBounded.subset_ball (0 : Data.Plane)
    refine ⟨R,?_⟩
    filter_upwards [hmem.coeFn_toLp] with y hy
    intro h
    rw [hy]
    by_contra hne
    have hlt := hR (subset_tsupport g (show y ∈ Function.support g from hne))
    rw [Metric.mem_ball,dist_zero_right] at hlt
    exact (not_lt.mpr h) hlt
  · rw [Lp.dist_def]
    have heq : (⇑f - ⇑(hmem.toLp g)) =ᵐ[volume] (⇑f - g) := by
      filter_upwards [hmem.coeFn_toLp] with y hy
      simp only [Pi.sub_apply,hy]
    rw [eLpNorm_congr_ae heq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hclose).trans_lt
      (by rw [ENNReal.toReal_ofReal hp.le]; linarith)

theorem extend_bound (T : Op) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ f ∈ compactSignals, ‖T f‖ ≤ C * ‖f‖) : ‖T‖ ≤ C := by
  apply T.opNorm_le_bound hc
  intro f
  have hclosed : IsClosed {g | ‖T g‖ ≤ C * ‖g‖} :=
    isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  exact closure_minimal (show compactSignals ⊆ {g | ‖T g‖ ≤ C * ‖g‖} from
    fun g hg => h g hg) hclosed (compact_dense f)

abbrev Term := ℝ → Data.Plane → Data.Plane → ℝ → ℂ

def integrated (D : Term) : Kernel := fun h p =>
  ((h⁻¹^2:ℝ):ℂ) * ∫ s, D h p.1 p.2 s

def rapid (D : Term) : Prop :=
  ∀ N : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y s,
    ‖D h x y s‖ ≤ B * (1+‖s‖+‖h⁻¹ • (x-y)‖)^(-(N:ℝ))

def represented (D : Term) (T : ℝ → Op) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ),
    Measurable (integrated D h) ∧ Represents (T h) (integrated D h)

theorem uniform_op (D : Term) (T : ℝ → Op)
    (hr : rapid D) (hp : represented D T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ‖T h‖ ≤ C := by
  obtain ⟨B,hb,hD⟩ := hr 5
  refine ⟨B*massT*massZ,mul_pos (mul_pos hb time_mass) space_mass,?_⟩
  filter_upwards [self_mem_nhdsWithin,hD,hp] with h hh hd ht
  refine extend_bound _ (mul_pos (mul_pos hb time_mass) space_mass).le ?_
  intro f hf
  refine from_space_time (D h) (fun x y => integrated D h (x,y)) f (T h f) hh hb
    ht.1 (fun _ _ => rfl) ?_ (ht.2 f hf)
  simpa only [Nat.cast_ofNat] using hd

/-- The two scaled factors retain their own pointwise error budgets.
The parameter ν is arbitrary, and the rapid product order is then
selected before choosing h. -/
theorem short_input (TBC TBI A : ℝ → Op) (D u v u₀ v₀ : Term) (c : ℝ → ℂ)
    (hD : rapid D) (hT : represented D TBC)
    (hr : rapid (fun h x y s => c (h*s)*(u h x y s*v h x y s)))
    (hr' : rapid (fun h x y s => u₀ h x y s*v₀ h x y s))
    (hp : represented (fun h x y s =>
      c (h*s)*(u h x y s*v h x y s)-u₀ h x y s*v₀ h x y s)
      (fun h => TBI h - A h))
    {F B L : ℝ} (hf : 0 < F) (hb : 0 < B) (hl : 0 ≤ L)
    (hfields : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y s,
      ‖u h x y s‖ ≤ B ∧ ‖v h x y s‖ ≤ B ∧ ‖u₀ h x y s‖ ≤ B ∧
      ‖u h x y s-u₀ h x y s‖ ≤ F*h*(1+‖s‖)^2 ∧
      ‖v h x y s-v₀ h x y s‖ ≤ F*h*(1+‖s‖)^2)
    (hc : ∀ h > 0, ∀ s, ‖c (h*s)-1‖ ≤ L*h*‖s‖) :
    ShortInput TBC TBI A := by
  refine ⟨uniform_op D TBC hD hT,?_⟩
  intro ν hν hν'
  obtain ⟨N,hN⟩ := order_exists hν'
  obtain ⟨a,ha,h₁⟩ := hr N
  obtain ⟨b,hb',h₂⟩ := hr' N
  let R := max a b
  have hR : 0 < R := ha.trans_le (le_max_left _ _)
  let C := (L*B^2+2*F*B)^ν * (2*R)^(1-ν) * massT * massZ
  have hC : 0 < C := mul_pos (mul_pos (by positivity) time_mass) space_mass
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,hfields,hp] with h hh h1 h2 h3 hk
  have hh' : 0 < h := hh
  refine extend_bound _ (mul_nonneg hC.le (by positivity)) ?_
  intro f hfs
  let err : Term := fun h x y s => c (h*s)*(u h x y s*v h x y s)-u₀ h x y s*v₀ h x y s
  refine pair_gain (u h) (v h) (u₀ h) (v₀ h) c (fun x y => integrated err h (x,y))
    f ((TBI h - A h) f) hh' hf hb hl hR hν hν' hN hk.1 (fun _ _ => rfl)
    (fun x y s => (h3 x y s).1) (fun x y s => (h3 x y s).2.1)
    (fun x y s => (h3 x y s).2.2.1) (fun x y s => (h3 x y s).2.2.2.1)
    (fun x y s => (h3 x y s).2.2.2.2) (hc h hh') ?_ ?_ (hk.2 f hfs)
  · intro x y s
    exact (h1 x y s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro x y s
    exact (h2 x y s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms compact_dense
#print axioms extend_bound
#print axioms uniform_op
#print axioms short_input
end Helmholtz.P1ShortJoin
end

