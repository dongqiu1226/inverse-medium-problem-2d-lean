import WFC0Levels
import WFC0Compact
import WFC3Perturb

/-! TeX 2616–2654. The two upstream project statements are kept
explicit until joined to the scattering and block modules. -/
noncomputable section
open Filter Set Helmholtz.Data Helmholtz.Instability Helmholtz.Instability.Strip
open scoped Topology
namespace Helmholtz.Critical.WFC0

def Conclusion (ε : ℝ) (F : Forward) : Prop :=
  ∃ (x : ℝ → Pair ε) (N : ℝ → ℝ),
    actual.free ∈ family x ∧ (∀ n ∈ family x, small actual ε n ∧ rays actual 5 n) ∧
    (∀ K, (x K).val.1 ∈ family x ∧ (x K).val.2 ∈ family x ∧
      actual.conjugate (x K).val.1 ∧ actual.conjugate (x K).val.2) ∧
    IsCompact (actual.contrast '' family x) ∧
    Tendsto (fun K => actual.contrast (x K).val.1) atTop (𝓝 0) ∧
    Tendsto (fun K => actual.contrast (x K).val.2) atTop (𝓝 0) ∧
    CriticalRates gap (err F) x N ∧
    (∀ p θ β C : ℝ, 0 < p → 0 < θ → 0 < β → β < 1 → 0 ≤ C →
      (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
        energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (Icc (K^β) K) ^ θ + K^(-p)))) ∧
      (¬ (∀ᶠ K : ℝ in atTop, ∀ n₁ ∈ family x, ∀ n₂ ∈ family x,
        energyError n₁ n₂ ≤ C * (maximum (mismatch F n₁ n₂) (band K) ^ θ + K^(-p))))) ∧
    ∃ l u c : ℝ, 0 < l ∧ l < u ∧ 0 < c ∧ ∀ᶠ K in atTop,
      c * Real.sqrt (N K) * gap (x K) ≤
        maximum (err F (x K)) (Icc (l*N K) (u*N K))

def Corollary (ε p θ : ℝ) (F : Forward) : Prop :=
  ∃ n₀ : Medium, admissible actual ε 5 n₀ ∧ ∃ x : ℝ → Pair ε,
    (∀ m, Tendsto (fun K => max (cj m (x K).val.1 n₀) (cj m (x K).val.2 n₀))
      atTop (𝓝 0)) ∧
    ∀ β : ℝ, 0 < β → β < 1 →
      Tendsto (fun K : ℝ => gap (x K) /
        (maximum (err F (x K)) (Icc (K^β) K) ^ θ + K^(-p))) atTop atTop

variable {ε : ℝ} (F : Forward)

/-- Only square orders are needed. The lens for a given order is
chosen before any generator exponent or frequency window. -/
theorem assemble_critical (he : 0 < ε)
    (hw : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {P : ℕ} (h : LensData (q^2) P), Windows h F ε q)
    (block : ∀ S : Set Medium, actual.free ∈ S → (∀ n ∈ S, small actual ε n ∧ rays actual 5 n) →
      IsCompact (actual.contrast '' S) → ∃ a b C N₀ : ℝ, 0 < a ∧ a < b ∧ 0 < C ∧
        ∀ x : Pair ε, x.val.1 ∈ S → x.val.2 ∈ S →
          ∀ N ≥ N₀, HalfBand x.val.1 x.val.2 N → blockAt F a b C x N) :
    Conclusion ε F := by
  let r (i : ℕ) : ℝ := ((i+2 : ℕ):ℝ)
  have hr : Tendsto r atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun i : ℕ => Nat.le_add_right i 2) tendsto_id)
  have levels (i : ℕ) : ∃ (p : ℕ → Pair ε) (N : ℝ → ℝ), ∀ᶠ K : ℝ in atTop,
      let x := p ⌈K⌉₊
      (FixedWindow gap (err F) x K (N K) (r i) ∧ 2 ≤ r i ∧ r i ≤ N K ∧
        (N K)^2 ≤ K^(1/(r i)^2 : ℝ)) ∧
      ‖actual.contrast x.val.1‖ ≤ ε*(1/2:ℝ)^i ∧ ‖actual.contrast x.val.2‖ ≤ ε*(1/2:ℝ)^i ∧
      HalfBand x.val.1 x.val.2 (N K) := by
    let η := min (ε/4) (ε*(1/2:ℝ)^i)
    obtain ⟨P,h,ht⟩ := tiny_samples ((i+2)^2) (by unfold η; positivity : 0 < η)
    have hq : 2 ≤ r i := by unfold r; push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) i)]
    obtain ⟨p,N,hN⟩ := critical_level h F he (min_le_left _ _) ht hq (hw _ hq h)
    have hη : η ≤ ε*(1/2:ℝ)^i := min_le_right _ _
    exact ⟨p,N,hN.mono fun _ hk => ⟨hk.1,hk.2.1.le.trans hη,hk.2.2.1.le.trans hη,hk.2.2.2⟩⟩
  choose p N hN using levels
  exact after_compact F (fun x : Pair ε => HalfBand x.val.1 x.val.2)
    (free_ready he) p N r hr hN block

theorem assemble_fixed (he : 0 < ε) {p θ : ℝ} (hp : 0 < p) (ht : 0 < θ)
    (hw : ∀ q : ℕ, 2 ≤ (q:ℝ) → ∀ {P : ℕ} (h : LensData (q^2) P), Windows h F ε q) :
    Corollary ε p θ F := by
  obtain ⟨q,hq,hp₁,hp₂⟩ := choose_order hp ht
  obtain ⟨P,h,hs⟩ := tiny_samples (q^2) (by positivity : 0 < ε/4)
  obtain ⟨n₀,ha,h₀⟩ := background h he hs
  obtain ⟨J,_,hj⟩ := fixed_levels h F h₀ he hs hq (hw q hq h)
  choose pair hpair using hj
  exact ⟨n₀,fixed F n₀ ha pair (fun i K => scaleAt (J i) (⌈K⌉₊ : ℝ))
    (by linarith : 0 < (q:ℝ)) ht hp₁ hp₂ hpair⟩

#print axioms assemble_critical
#print axioms assemble_fixed
end Helmholtz.Critical.WFC0
end
