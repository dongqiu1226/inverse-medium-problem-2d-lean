import NextB3Fixed
import HourDifference

/-! Uniform finite smoothness, §5, lines 1498–1506. Index the
functions by the original medium. Bounds concern ambient derivatives
at the indicated points. No extension theorem for a varying domain
is needed. Exponent zero records only a supremum estimate. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1024

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set E} {f g : ι → E → F} {n k : ℕ} {β : ℝ}

def Size (s : Set E) (f : ι → E → F) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ s, ‖f i x‖ ≤ C

def Modulus (β : ℝ) (s : Set E) (f : ι → E → F) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ s, ∀ y ∈ s, ‖f i x - f i y‖ ≤ C*‖x-y‖^β

def Step (β : ℝ) (s : Set E) (f : ι → E → F) := Size s f ∧ Modulus β s f

def jet (j : ℕ) (f : ι → E → F) := fun i => iteratedFDeriv ℝ j (f i)
def first (f : ι → E → F) := fun i => fderiv ℝ (f i)

structure Jets (n : ℕ) (β : ℝ) (s : Set E) (f : ι → E → F) : Prop where
  regular : ∀ i, ∀ x ∈ s, ContDiffAt ℝ n (f i) x
  bound : ∀ j ≤ n, Step β s (jet j f)

theorem Step.congrNorm {g : ι → E → G} (a : Step β s f)
    (hn : ∀ i, ∀ x ∈ s, ‖g i x‖ = ‖f i x‖)
    (hd : ∀ i, ∀ x ∈ s, ∀ y ∈ s, ‖g i x-g i y‖ = ‖f i x-f i y‖) : Step β s g := by
  obtain ⟨⟨A,hA,h⟩,B,hB,k⟩ := a
  exact ⟨⟨A,hA,fun i x hx => (hn i x hx).trans_le (h i x hx)⟩,
    B,hB,fun i x hx y hy => (hd i x hx y hy).trans_le (k i x hx y hy)⟩

theorem zero_jet : Step β s (jet 0 f) ↔ Step β s f := by
  have hn (i : ι) (x : E) : ‖jet 0 f i x‖ = ‖f i x‖ := by simp [jet]
  have hd (i : ι) (x y : E) : ‖jet 0 f i x-jet 0 f i y‖ = ‖f i x-f i y‖ := by
    rw [jet,iteratedFDeriv_zero_eq_comp,Function.comp_apply,Function.comp_apply,
      ← dist_eq_norm,LinearIsometryEquiv.dist_map,dist_eq_norm]
  exact ⟨fun h => h.congrNorm (fun i x _ => (hn i x).symm)
    (fun i x _ y _ => (hd i x y).symm),fun h => h.congrNorm (fun i x _ => hn i x)
    (fun i x _ y _ => hd i x y)⟩

theorem succ_jet (j : ℕ) : Step β s (jet (j+1) f) ↔ Step β s (jet j (first f)) := by
  have hn (i : ι) (x : E) : ‖jet (j+1) f i x‖ = ‖jet j (first f) i x‖ := by
    simp only [jet,first,norm_iteratedFDeriv_fderiv]
  have hd (i : ι) (x y : E) : ‖jet (j+1) f i x-jet (j+1) f i y‖ =
      ‖jet j (first f) i x-jet j (first f) i y‖ := by
    simp only [jet,first]
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    rw [← dist_eq_norm,LinearIsometryEquiv.dist_map,dist_eq_norm]
  exact ⟨fun h => h.congrNorm (fun i x _ => (hn i x).symm)
    (fun i x _ y _ => (hd i x y).symm),fun h => h.congrNorm (fun i x _ => hn i x)
    (fun i x _ y _ => hd i x y)⟩

theorem Jets.step (h : Jets n β s f) : Step β s f := zero_jet.mp (h.bound 0 (by omega))

theorem Jets.shrink (h : Jets n β s f) (hk : k ≤ n) : Jets k β s f :=
  ⟨fun i x hx => (h.regular i x hx).of_le (by exact_mod_cast hk),
    fun j hj => h.bound j (hj.trans hk)⟩

theorem Jets.down (h : Jets (n+1) β s f) : Jets n β s f := h.shrink (by omega)

theorem Jets.diff (h : Jets (n+1) β s f) (i : ι) {x : E} (hx : x ∈ s) :
    DifferentiableAt ℝ (f i) x :=
  (h.regular i x hx).differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)

theorem Jets.derivative (h : Jets (n+1) β s f) : Jets n β s (first f) := by
  refine ⟨fun i x hx => (h.regular i x hx).fderiv_right (by simp),?_⟩
  intro j hj
  exact (succ_jet j).mp (h.bound _ (by omega))

theorem Jets.mono (h : Jets n β s f) {t : Set E} (ht : t ⊆ s) : Jets n β t f := by
  refine ⟨fun i x hx => h.regular i x (ht hx),?_⟩
  intro j hj
  obtain ⟨⟨C,hC,hc⟩,D,hD,hd⟩ := h.bound j hj
  exact ⟨⟨C,hC,fun i x hx => hc i x (ht hx)⟩,D,hD,
    fun i x hx y hy => hd i x (ht hx) y (ht hy)⟩

theorem Jets.reindex (h : Jets n β s f) {κ : Type} (u : κ → ι) :
    Jets n β s (fun k => f (u k)) := by
  refine ⟨fun k => h.regular (u k),?_⟩
  intro j hj
  obtain ⟨⟨C,hC,hc⟩,D,hD,hd⟩ := h.bound j hj
  exact ⟨⟨C,hC,fun k => hc (u k)⟩,D,hD,fun k => hd (u k)⟩

theorem Jets.congr (h : Jets n β s f) (he : ∀ i, ∀ x ∈ s, g i =ᶠ[𝓝 x] f i) :
    Jets n β s g := by
  have hj (i : ι) (j : ℕ) (x : E) (hx : x ∈ s) : jet j g i x = jet j f i x :=
    ((he i x hx).iteratedFDeriv ℝ j).eq_of_nhds
  refine ⟨fun i x hx => (h.regular i x hx).congr_of_eventuallyEq (he i x hx),?_⟩
  intro j hj'
  exact (h.bound j hj').congrNorm (fun i x hx => by rw [hj i j x hx])
    (fun i x hx y hy => by rw [hj i j x hx,hj i j y hy])

theorem Jets.base (hr : ∀ i, ∀ x ∈ s, ContDiffAt ℝ 0 (f i) x) (h : Step β s f) :
    Jets 0 β s f := by
  refine ⟨by simpa using hr,?_⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  exact zero_jet.mpr h

theorem Jets.raise (hs : IsOpen s) (h : Step β s f)
    {L : ι → E → E →L[ℝ] F} (d : Jets n β s L)
    (hd : ∀ i, ∀ x ∈ s, HasFDerivAt (f i) (L i x) x) : Jets (n+1) β s f := by
  have he : Jets n β s (first f) := d.congr fun i x hx =>
    by
      filter_upwards [hs.mem_nhds hx] with z hz
      exact (hd i z hz).fderiv
  constructor
  · intro i x hx
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨L i,⟨s,hs.mem_nhds hx,hd i⟩,d.regular i x hx⟩
  intro j hj
  cases j with
  | zero => exact zero_jet.mpr h
  | succ j => exact (succ_jet j).mpr (he.bound _ (by omega))

theorem Size.weaken (h : Size s f) (hl : Modulus 1 s f) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Step β s f := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨L,hL,hl⟩ := hl
  refine ⟨⟨A,hA,ha⟩,L+(A+A),by positivity,?_⟩
  intro i x hx y hy
  by_cases hxy : x = y
  · subst y; rw [sub_self,norm_zero]; positivity
  rcases le_total ‖x-y‖ 1 with he|he
  · have hp : ‖x-y‖^(1:ℝ) ≤ ‖x-y‖^β :=
      Real.rpow_le_rpow_of_exponent_ge (norm_sub_pos_iff.mpr hxy) he hu
    exact (hl i x hx y hy).trans (mul_le_mul (by linarith) hp
      (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))
  have hh := Real.one_le_rpow he hb
  exact (norm_sub_le _ _).trans (by
    have := mul_le_mul_of_nonneg_left hh (show 0 ≤ L+(A+A) by positivity)
    linarith [ha i x hx,ha i y hy])

theorem Size.step_zero (h : Size s f) : Step 0 s f := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨⟨A,hA,ha⟩,A+A,by positivity,?_⟩
  intro i x hx y hy
  rw [Real.rpow_zero,mul_one]
  exact (norm_sub_le _ _).trans (add_le_add (ha i x hx) (ha i y hy))

theorem Lips_of_size (hs : Convex ℝ s) (hd : ∀ i, ∀ x ∈ s, DifferentiableAt ℝ (f i) x)
    (h : Size s (first f)) : Modulus 1 s f := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro i x hx y hy
  rw [Real.rpow_one]
  exact hs.norm_image_sub_le_of_norm_fderiv_le (hd i) (h i) hy hx

theorem Jets.lip (h : Jets (n+1) β s f) (hs : Convex ℝ s) : Modulus 1 s f :=
  Lips_of_size hs (fun i _ hx => h.diff i hx) h.derivative.step.1

end Helmholtz.Simple.Upper.Uniform
end
