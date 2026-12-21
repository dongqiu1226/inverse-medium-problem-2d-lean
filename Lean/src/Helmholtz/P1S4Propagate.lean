import Helmholtz.P1S4TubeOps
import Helmholtz.P1S4Chain
import Helmholtz.P1Transfer

/-! Lemma 4.2, lines 845–891, C. The physical L² operator bound
from a single finite partition, endpoint localization and moving tube
inequalities on the forbidden local transitions. -/
noncomputable section
open Set Filter Helmholtz.Interfaces Helmholtz.P1Polygon
open Helmholtz.P1S4TubeOps
open scoped Topology
namespace Helmholtz.P1S4Propagate

def start (m : ℝ → Data.Plane → ℝ) (c : Kernel) (χ : ℝ → ℝ)
    (r ε h : ℝ) (z : Pair) : Prop :=
  r ≤ ‖z.2‖ ∧ (∃ y ∈ tsupport (c h), dist z y < ε) ∧
    (∃ E ∈ tsupport χ, |‖z.2‖^2 / m h z.1 - E| < ε)

def goal (b : Kernel) (ε h : ℝ) (z : Pair) : Prop :=
  ∃ y ∈ tsupport (b h), dist z y < ε

def retained (Y : Pair → Pair) (ω : ℝ → ℝ) (C t d : ℝ) (z z' : Pair) : Prop :=
  ‖z' - z - (t/(mesh t d:ℝ)) • Y z‖ ≤ C*(d^2+d*ω (C*d))

variable {ι : Type*} [Fintype ι]

/-- F k is U(k t/L)χ(P)A, and P i is the spectrally enlarged
phase box. The partition defect is only imposed on F k. -/
structure Frame (beginAt endAt : Pair → Prop) (edge : Pair → Pair → Prop)
    (K : Set Pair) (t d h A D M : ℝ) (F U : ℕ → Op) (P : ι → Op) (B : Op) where
  center : ι → Pair
  inside : ∀ i, center i ∈ K
  evolve : ∀ k < mesh t d, F (k+1) = U k * F k
  full : ∀ k ≤ mesh t d, ‖F k‖ ≤ A
  cutoff : ‖B‖ ≤ A
  localStep : ∀ k < mesh t d, ∀ j, ‖P j * U k‖ ≤ A
  partition : ∀ k ≤ mesh t d, ‖F k - ∑ i, P i * F k‖ ≤ D*h^M
  initial : ∀ i, ¬ beginAt (center i) → ‖P i * F 0‖ ≤ D*h^M
  terminal : ∀ i, ¬ endAt (center i) → ‖B * P i‖ ≤ D*h^M
  tubes : ∀ k < mesh t d, ∀ i j, ¬ edge (center i) (center j) →
    Tube (P j * U k * P i) h (|t|/(mesh t d:ℝ)) D M

def total (A D d T M : ℝ) (n : ℕ) :=
  P1S4Chain.cost A n (mesh T d+1) * loss D d M

theorem frame_bound {beginAt endAt : Pair → Prop} {edge : Pair → Pair → Prop}
    {K : Set Pair} {t d h A D M T : ℝ} (hd : 0 < d) (ht : |t| ≤ T)
    (hh : 0 < h) (h1 : h ≤ 1) (ha : 0 ≤ A) (hD : 0 < D)
    (F U : ℕ → Op) (P : ι → Op) (B : Op)
    (f : Frame beginAt endAt edge K t d h A D M F U P B)
    (hexclude : ∀ u : ℕ → Pair, (∀ k ≤ mesh t d, u k ∈ K) →
      (∀ k < mesh t d, edge (u k) (u (k+1))) →
      beginAt (u 0) → endAt (u (mesh t d)) → False) :
    ‖B * F (mesh t d)‖ ≤ total A D d T M (Fintype.card ι) * h^M := by
  have hl : 0 < (mesh t d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hτ : |t|/(mesh t d:ℝ) ≤ d := by
    apply (div_le_iff₀ hl).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hlen : mesh t d ≤ mesh T d := by
    unfold mesh
    exact max_le_max le_rfl (Nat.ceil_mono (div_le_div_of_nonneg_right
      (ht.trans (le_abs_self _)) hd.le))
  have hsmall : D*h^M ≤ loss D d M*h^M :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD.le
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (by positivity)
  have hpos := loss_pos hD d M
  have H := P1S4Chain.eliminate (fun i => beginAt (f.center i)) (fun i => endAt (f.center i))
    (fun _ i j => edge (f.center i) (f.center j)) F U P B (L:=mesh t d)
    ha (E:=loss D d M*h^M) (by positivity) f.evolve f.full f.cutoff f.localStep
    (fun k hk => (f.partition k hk).trans hsmall)
    (fun i hi => (f.initial i hi).trans hsmall)
    (fun i hi => (f.terminal i hi).trans hsmall)
    (fun k hk i j hij => step hh h1 hD (by positivity) hτ _ (f.tubes k hk i j hij))
    (fun u hstart hgoal he => hexclude (fun k => f.center (u k))
      (fun _ _ => f.inside _) he hstart hgoal)
  rw [total,mul_assoc]
  exact H.trans (mul_le_mul_of_nonneg_right (P1S4Chain.cost_mono ha _ (Nat.succ_le_succ hlen))
    (by positivity))

theorem operator_estimate
    (m : ℝ → Data.Plane → ℝ) (hu : LimitUniqueness m)
    (σ : ℕ → ℝ) (a : Data.Plane → ℝ)
    (hσ : Tendsto σ atTop (𝓝[>] 0)) (ha : ContDiff ℝ 1 a) (hp : ∀ x, 0 < a x)
    (hc : ∀ K : Set Data.Plane, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ x ∈ K, |m (σ j) x - a x| + ‖fderiv ℝ (m (σ j)) x - fderiv ℝ a x‖ < ε)
    (Φ : ℝ → Pair → Pair) (hΦ : Continuous (Function.uncurry Φ))
    (hf : ∀ z, Trajectory a z (fun t => Φ t z))
    (hy : Continuous (Hamilton a))
    {ω : ℝ → ℝ} (hw : Monotone ω) (ho : ContinuousAt ω 0) (hz : ω 0 = 0)
    {K : Set Pair} (hk : IsCompact K) {T B C r ε : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 < r) (he : 0 < ε)
    (hb : ∀ x ∈ K, ‖Hamilton a x‖ ≤ B)
    (hm : ∀ x ∈ K, ∀ y ∈ K, ‖Hamilton a x-Hamilton a y‖ ≤ ω ‖x-y‖) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ M A D : ℝ, 0 ≤ A → 0 < D →
      ∀ t, |t| ≤ T → ∀ h, 0 < h → h ≤ 1 →
      ∀ (Ψ : ℝ → ℝ → Pair → Pair) (b c : Kernel) (χ : ℝ → ℝ),
      separatedAt m Ψ b c χ ε h t →
      (∀ z ∈ K, start m c χ r ε h z → dist (Ψ h t z) (Φ t z) ≤ ε/2) →
      ∀ (F U : ℕ → Op) (P : ι → Op) (W : Op),
      Frame (start m c χ r ε h) (goal b ε h) (retained (Hamilton a) ω C t d)
        K t d h A D M F U P W →
      ‖W * F (mesh t d)‖ ≤ total A D d T M (Fintype.card ι)*h^M := by
  filter_upwards [P1Transfer.uniform_exclusion m hu σ a hσ ha hp hc Φ hΦ hf hy hw ho hz
    hk hT hB hC hr he hb hm, self_mem_nhdsWithin] with d hexc hd
  intro M A D hA hD t ht h hh h1 Ψ b c χ hsep hnear F U P W f
  apply frame_bound hd ht hh h1 hA hD F U P W f
  intro u hK hstep hin hout
  exact hexc t ht u hK hstep hin.1 Ψ b c χ h hsep hin.2.1 hout hin.2.2
    (hnear _ (hK 0 (Nat.zero_le _)) hin)

#print axioms operator_estimate
#print axioms frame_bound
end Helmholtz.P1S4Propagate
end
