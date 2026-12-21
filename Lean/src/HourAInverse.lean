import HourACover
import HourACompose

/-!
The left parametrix, in the same Fourier coordinates as the kernel
composition. Division is needed only on the support of the shell.
The profile is identically zero near any other zero of the denominator.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open MeasureTheory Set Filter FourierTransform Metric
open EscapeGraph (scaled scaled_compact inverseIntegral posPhase)
open scoped SchwartzMap Topology ContDiff Real

variable {a : Plane → Plane → ℝ} {w : Plane → ℝ}
  {t θ : Plane → ℂ} {x : Plane} {c h C : ℝ}

def quotient (a : Plane → Plane → ℝ) (w : Plane → ℝ) (θ t : Plane → ℂ)
    (x z : Plane) : ℂ := θ x*t z/((a x z*w x:ℝ):ℂ)

def PositiveOnShell (a : Plane → Plane → ℝ) (w : Plane → ℝ)
    (θ t : Plane → ℂ) (c : ℝ) :=
  ∀ x, θ x ≠ 0 → ∀ z ∈ tsupport t, c ≤ a x z*w x

theorem quotient_smooth (hc : 0 < c) (hp : PositiveOnShell a w θ t c)
    (ht : ContDiff ℝ ∞ t) (ha : ContDiff ℝ ∞ (a x)) :
    ContDiff ℝ ∞ (quotient a w θ t x) := by
  by_cases h : θ x = 0
  · unfold quotient
    simpa only [h,zero_mul,zero_div] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Plane => (0:ℂ)))
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport t
  · have hden : ContDiff ℝ ∞ (fun q => ((a x q*w x:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (ha.mul contDiff_const)
    unfold quotient
    simp only [div_eq_mul_inv]
    exact (contDiffAt_const.mul ht.contDiffAt).mul (hden.contDiffAt.inv
      (Complex.ofReal_ne_zero.mpr (hc.trans_le (hp x h z hz)).ne'))
  have hz' : quotient a w θ t x =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with q hq
    change t q = 0 at hq
    simp [quotient,hq]
  exact contDiffAt_const.congr_of_eventuallyEq hz'

theorem quotient_compact (ht : HasCompactSupport t)
    (a : Plane → Plane → ℝ) (w : Plane → ℝ) (θ : Plane → ℂ) (x : Plane) :
    HasCompactSupport (quotient a w θ t x) := by
  apply HasCompactSupport.intro (show IsCompact (tsupport t) from ht)
  intro z hz
  simp [quotient,image_eq_zero_of_notMem_tsupport hz]

theorem quotient_exact (hc : 0 < c) (hp : PositiveOnShell a w θ t c) (x z : Plane) :
    quotient a w θ t x z * (a x z:ℂ) * (w x:ℂ) = θ x*t z := by
  by_cases h : θ x = 0
  · simp [quotient,h]
  by_cases hz : z ∈ tsupport t
  · rw [quotient,mul_assoc,← Complex.ofReal_mul,div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (hc.trans_le (hp x h z hz)).ne')]
  simp [quotient,image_eq_zero_of_notMem_tsupport hz]

def physical (t : Plane → ℂ) (h : ℝ) := inverseIntegral (fun ξ => t (scaled h ξ))

theorem realization (hh : 0 < h) (ht : ContDiff ℝ ∞ t) (hk : HasCompactSupport t) :
    ∃ b : 𝓢(Plane,ℂ), (b : Plane → ℂ) = physical t h ∧
      ∀ ξ, 𝓕 b ξ = t (scaled h ξ) := by
  let g := fun ξ => t (scaled h ξ)
  have h₁ : ContDiff ℝ ∞ g := ht.comp (show ContDiff ℝ ∞ (scaled h) by unfold scaled; fun_prop)
  let G : 𝓢(Plane,ℂ) := (scaled_compact hk hh).toSchwartzMap h₁
  refine ⟨𝓕⁻ G,?_,?_⟩
  · funext y
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',physical,inverseIntegral]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [posPhase,smul_eq_mul,real_inner_comm ξ y] <;> rfl
  · intro ξ
    rw [fourier_fourierInv_eq]
    rfl

theorem actual_inverse {E : Envelope h C} (U : Profiles E)
    (hh : 0 < h) (hc : 0 < c) (hp : PositiveOnShell a w θ t c)
    (ht : ContDiff ℝ ∞ t) (hk : HasCompactSupport t)
    (ha : ∀ x, ContDiff ℝ ∞ (a x)) (hak : ∀ x, HasCompactSupport (a x))
    (hd : ∀ x, U.d x = physical (quotient a w θ t x) h)
    (hs : ∀ x, U.a x = physical (fun z => (a x z:ℂ)) h)
    (hw : ∀ x, U.w x = (w x:ℂ)) : U.SymbolInverse (physical t h) θ := by
  intro x
  obtain ⟨d,hd',dhat⟩ := realization hh (quotient_smooth hc hp ht (ha x))
    (quotient_compact hk a w θ x)
  obtain ⟨p,hp',phat⟩ := realization hh (t := fun z => (a x z:ℂ))
    (Complex.ofRealCLM.contDiff.comp (ha x)) ((hak x).comp_left Complex.ofReal_zero)
  obtain ⟨b,hb,bhat⟩ := realization hh ht hk
  refine ⟨d,p,b,hd'.trans (hd x).symm,hp'.trans (hs x).symm,hb,?_⟩
  intro ξ
  rw [dhat,phat,hw,bhat,quotient_exact hc hp]

def shellRegion (t : Plane → ℂ) :=
  closedBall (0:Plane) (3/2) ×ˢ tsupport t

theorem shell_compact (hk : HasCompactSupport t) : IsCompact (shellRegion t) :=
  (isCompact_closedBall _ _).prod hk

theorem shell_band {ℓ : ℝ → ℂ} (hℓ : AnnularShell ℓ)
    (p : Plane × Plane) (hp : p ∈ shellRegion (fun z => ℓ ‖z‖)) :
    1/2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 4 := by
  have hclosed : IsClosed {z : Plane | 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4} :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  refine closure_minimal (s := Function.support (fun z : Plane => ℓ ‖z‖)) ?_ hclosed hp.2
  intro z hz
  exact ⟨le_of_not_gt (fun h => hz (hℓ.2.2.2.1 _ h.le)),
    le_of_not_gt (fun h => hz (hℓ.2.2.2.2 _ h.le))⟩

theorem shell_positive {N : ℕ} {B D : Fin N → Helmholtz.ShortSymbol.Symbol}
    {χ : ℝ → ℝ} {m n : Plane → ℝ}
    (hθ : ∀ x, 3/2 ≤ ‖x‖ → θ x = 0)
    (he : ∀ x z, (x,z) ∈ shellRegion t →
      c ≤ massSymbol m n B D χ x z * inputWeight m n x) :
    PositiveOnShell (massSymbol m n B D χ) (inputWeight m n) θ t c := by
  intro x hx z hz
  exact he x z ⟨by
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hx (hθ _ h.le),hz⟩

open Helmholtz.ShortSymbol
variable {N : ℕ} {B D : Fin N → Symbol} {χ : ℝ → ℝ} {m n : Plane → ℝ}
  {l u : ℝ} {ℓ : ℝ → ℂ}

theorem sum_compact {S T : Set (Plane × Plane)} (hs : IsCompact S) (ht : IsCompact T)
    (hb : ∀ j x y, B j x y ≠ 0 → (x,y) ∈ S)
    (hd : ∀ j x y, D j x y ≠ 0 → (x,y) ∈ T)
    (m n : Plane → ℝ) (χ : ℝ → ℝ) (x : Plane) : HasCompactSupport (massSymbol m n B D χ x) := by
  let add := fun z : (Plane × Plane) × (Plane × Plane) => z.1.2+z.2.2
  have hc : Continuous add := continuous_fst.snd.add continuous_snd.snd
  apply HasCompactSupport.intro ((hs.prod ht).image hc)
  intro ζ hz
  refine Finset.sum_eq_zero fun j _ => ?_
  have H (ξ : Plane) : ShortSymbol.density m n (B j) (D j) χ x ζ ξ = 0 := by
    by_cases hy : B j x ξ = 0
    · simp [ShortSymbol.density,hy]
    by_cases hv : D j x (ζ-ξ) = 0
    · simp [ShortSymbol.density,hv]
    exact False.elim (hz ⟨((x,ξ),(x,ζ-ξ)),⟨hb _ _ _ hy,hd _ _ _ hv⟩,
      by change ξ + (ζ-ξ) = ζ; abel⟩)
  simp [ShortSymbol.principal,funext H]

theorem shell_nonempty (hℓ : AnnularShell ℓ) :
    (shellRegion (fun z => ℓ ‖z‖)).Nonempty := by
  let z : Plane := WithLp.toLp 2 ![(1:ℝ),0]
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EqualEnergy.plane_norm]
    change (1:ℝ)^2 + 0^2 = 1^2
    norm_num
  refine ⟨(0,z),by norm_num,subset_tsupport _ ?_⟩
  change ℓ ‖z‖ ≠ 0
  rw [hz,hℓ.2.2.1 _ (by constructor <;> norm_num)]
  exact one_ne_zero

theorem annular_ellipticity (hℓ : AnnularShell ℓ)
    (hθ : ∀ x, 3/2 ≤ ‖x‖ → θ x = 0)
    (hl : 0 < l) (hu : l ≤ u)
    (hB : ∀ j x y, 0 ≤ B j x y) (hD : ∀ j x y, 0 ≤ D j x y)
    (hχ : ∀ t, 0 ≤ χ t)
    (hc : ∀ j, Continuous (Function.uncurry (B j)))
    (hc' : ∀ j, Continuous (Function.uncurry (D j))) (hχ' : Continuous χ)
    (h₁ : Meets B D (shellRegion (fun z => ℓ ‖z‖)))
    (h₂ : Lights χ (shellRegion (fun z => ℓ ‖z‖)) l u) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ m n : Plane → ℝ,
      (∀ j, RegularLevel m n (B j) (D j) χ) →
      (∀ x, m x ∈ Icc l u ∧ n x ∈ Icc l u ∧ |m x-n x| ≤ δ) →
      PositiveOnShell (massSymbol m n B D χ) (inputWeight m n) θ (fun z => ℓ ‖z‖) c := by
  have hcomp : HasCompactSupport (fun z : Plane => ℓ ‖z‖) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) 4)
    intro z hz
    exact hℓ.2.2.2.2 _ (le_of_not_ge fun h => hz (by simpa [mem_closedBall] using h))
  obtain ⟨δ,c,hδ,hc₀,h⟩ := ellipticity hl hu (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 4) (shell_compact hcomp) (shell_nonempty hℓ)
    (shell_band hℓ) hB hD hχ hc hc' hχ' h₁ h₂
  refine ⟨δ,c,hδ,hc₀,?_⟩
  intro m n hreg hpair
  exact shell_positive hθ (fun x z hx => h m n hreg x z hx
    (hpair x).1 (hpair x).2.1 (hpair x).2.2)

theorem realized {E : Envelope h C} (U : Profiles E)
    (hh : 0 < h) (hc : 0 < c)
    (hp : PositiveOnShell (massSymbol m n B D χ) (inputWeight m n) θ t c)
    (ht : ContDiff ℝ ∞ t) (hk : HasCompactSupport t)
    {S T : Set (Plane × Plane)} (hs : IsCompact S) (ht' : IsCompact T)
    (hb : ∀ j x y, B j x y ≠ 0 → (x,y) ∈ S)
    (hd : ∀ j x y, D j x y ≠ 0 → (x,y) ∈ T)
    (ha : ∀ j x, ContDiff ℝ ∞ (principal m n (B j) (D j) χ x))
    (hd' : ∀ x, U.d x = physical
      (quotient (massSymbol m n B D χ) (inputWeight m n) θ t x) h)
    (hs' : ∀ x, U.a x = physical (fun z => (massSymbol m n B D χ x z:ℂ)) h)
    (hw : ∀ x, U.w x = (inputWeight m n x:ℂ)) :
    U.SymbolInverse (physical t h) θ :=
  actual_inverse U hh hc hp ht hk (fun x => ContDiff.sum (fun j _ => ha j x))
    (sum_compact hs ht' hb hd m n χ) hd' hs' hw

end Helmholtz.Nontrapping.ShellGain.Arc
end
