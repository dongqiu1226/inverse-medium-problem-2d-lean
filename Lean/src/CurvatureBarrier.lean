import MinimumSigns

/-!
Appendix A. Curvature comparison on a regular cylinder for the
periodically parametrized curve-shortening equation. No uniform
upper bound for curvature or drift is required. The auxiliary weight
used in the proof may depend on the particular regular cylinder.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening

abbrev Scalar := ℝ → ℝ → ℝ

/-- The two spatial derivatives are in a periodic material parameter.
A smooth reparametrization may add arbitrary tangential drift b.
The curvature evolution equation itself is an open geometric input. -/
structure Heat (T : ℝ) (k dt dx dxx A b K : Scalar) : Prop where
  joint : Continuous (fun z : ℝ × ℝ => k z.1 z.2)
  ambient : Continuous (fun z : ℝ × ℝ => K z.1 z.2)
  repeatValue : ∀ t ∈ Icc 0 T, Function.Periodic (k t) 1
  timeCont : ∀ x ∈ Icc 0 1, Continuous (fun t => dt t x)
  spaceCont : ∀ t ∈ Icc 0 T, Continuous (dxx t)
  time : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 1, HasDerivAt (fun s => k s x) (dt t x) t
  spatial : ∀ t ∈ Ioc 0 T, ∀ x, HasDerivAt (k t) (dx t x) x
  spatial2 : ∀ t ∈ Ioc 0 T, ∀ x, HasDerivAt (dx t) (dxx t x) x
  diffusion : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 1, 0 ≤ A t x
  pde : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 1, dt t x =
    A t x * dxx t x + b t x * dx t x + (K t x + k t x ^ 2) * k t x

def cylinder (T : ℝ) : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 1

theorem cylinder_compact (T : ℝ) : IsCompact (cylinder T) := isCompact_Icc.prod isCompact_Icc

theorem cylinder_nonempty {T : ℝ} (hT : 0 ≤ T) : (cylinder T).Nonempty :=
  ⟨(0,0),⟨le_rfl,hT⟩,le_rfl,zero_le_one⟩

def barrier (B D c : ℝ) (k : Scalar) (z : ℝ × ℝ) :=
  Real.exp (-D*z.1) * (k z.1 z.2 - c*Real.exp (-B*z.1))

def slope (B D c : ℝ) (k dt : Scalar) (t x : ℝ) :=
  Real.exp (-D*t) * (dt t x - D*k t x + (B+D)*(c*Real.exp (-B*t)))

theorem barrier_derivative {k dt : Scalar} {t x : ℝ}
    (h : HasDerivAt (fun s => k s x) (dt t x) t) (B D c : ℝ) :
    HasDerivAt (fun s => barrier B D c k (s,x)) (slope B D c k dt t x) t := by
  have he (a : ℝ) := ((hasDerivAt_id' t).const_mul (-a)).exp
  convert! (he D).mul (h.sub ((he B).const_mul c)) using 1 <;> simp [barrier,slope] <;> ring

variable {T B c : ℝ} {k dt dx dxx A b K : Scalar}

theorem Heat.upper (h : Heat T k dt dx dxx A b K) (ht : 0 ≤ T) :
    ∃ D : ℝ, ∀ z ∈ cylinder T, K z.1 z.2 + k z.1 z.2^2 < D := by
  obtain ⟨p,_,hp⟩ := (cylinder_compact T).exists_isMaxOn (cylinder_nonempty ht)
    (h.ambient.add (h.joint.pow 2)).continuousOn
  exact ⟨K p.1 p.2 + k p.1 p.2^2 + 1,
    fun z hz => (hp hz).trans_lt (lt_add_one _)⟩

theorem Heat.slope_nonpos (h : Heat T k dt dx dxx A b K) (B D c : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ cylinder T) (hp : 0 < z.1)
    (hm : ∀ y ∈ cylinder T, barrier B D c k z ≤ barrier B D c k y) :
    slope B D c k dt z.1 z.2 ≤ 0 := by
  have hh : Continuous (fun s => k s z.2) := h.joint.comp (continuous_id.prodMk continuous_const)
  refine terminal_slope (f := fun s => barrier B D c k (s,z.2))
    (g := fun s => slope B D c k dt s z.2) hp ?_ ?_ ?_
  · have hd := h.timeCont z.2 hz.2
    unfold slope
    fun_prop
  · intro s hs
    exact barrier_derivative (h.time s ⟨hs.1,hs.2.trans hz.1.2⟩ _ hz.2) B D c
  · intro s hs
    exact hm (s,z.2) ⟨⟨hs.1,hs.2.trans hz.1.2⟩,hz.2⟩

theorem Heat.minimum_spatial (h : Heat T k dt dx dxx A b K) (B D c : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ cylinder T) (hp : 0 < z.1)
    (hm : ∀ y ∈ cylinder T, barrier B D c k z ≤ barrier B D c k y) :
    dx z.1 z.2 = 0 ∧ 0 ≤ dxx z.1 z.2 := by
  have ha : z.1 ∈ Ioc 0 T := ⟨hp,hz.1.2⟩
  refine spatial_signs (h.repeatValue z.1 hz.1) (h.spaceCont z.1 hz.1)
    (h.spatial z.1 ha) (h.spatial2 z.1 ha) hz.2 ?_
  intro y hy
  have hu := hm (z.1,y) ⟨hz.1,hy⟩
  simp only [barrier] at hu
  exact (sub_le_sub_iff_right _).mp (le_of_mul_le_mul_left hu (Real.exp_pos _))

theorem Heat.lower (h : Heat T k dt dx dxx A b K) (ht : 0 ≤ T) (hc : 0 < c)
    (hi : ∀ x ∈ Icc 0 1, c ≤ k 0 x)
    (hk : ∀ z ∈ cylinder T, -B ≤ K z.1 z.2) :
    ∀ z ∈ cylinder T, c*Real.exp (-B*z.1) ≤ k z.1 z.2 := by
  obtain ⟨D,hD⟩ := h.upper ht
  have hb : Continuous (barrier B D c k) := by
    have hu := h.joint
    unfold barrier
    fun_prop
  obtain ⟨z,hz,hm⟩ := (cylinder_compact T).exists_isMinOn (cylinder_nonempty ht) hb.continuousOn
  have hmin : ∀ y ∈ cylinder T, barrier B D c k z ≤ barrier B D c k y := fun _ hy => hm hy
  have h₀ : 0 ≤ barrier B D c k z := by
    by_contra! hn
    have he : k z.1 z.2 < c*Real.exp (-B*z.1) := by
      by_contra! h₁
      exact (not_lt.mpr (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h₁))) hn
    have hp : 0 < z.1 := by
      rcases hz.1.1.eq_or_lt with hz₀ | hp
      · rw [← hz₀,mul_zero,Real.exp_zero,mul_one] at he
        exact ((not_lt.mpr (hi z.2 hz.2)) he).elim
      · exact hp
    have hd := h.slope_nonpos B D c hz hp hmin
    have hm' := h.minimum_spatial B D c hz hp hmin
    have hh : z.1 ∈ Ioc 0 T := ⟨hp,hz.1.2⟩
    have hu := h.pde z.1 hh z.2 hz.2
    rw [hm'.1,mul_zero,add_zero] at hu
    have hv : 0 < slope B D c k dt z.1 z.2 := by
      unfold slope
      apply mul_pos (Real.exp_pos _)
      have h₁ := mul_nonneg (h.diffusion z.1 hh z.2 hz.2) hm'.2
      have h₂ := mul_pos (sub_pos.mpr (hD z hz)) (sub_pos.mpr he)
      have h₃ := mul_nonneg (show 0 ≤ B + K z.1 z.2 + k z.1 z.2^2 by
        linarith [hk z hz, sq_nonneg (k z.1 z.2)])
        (show 0 ≤ c*Real.exp (-B*z.1) by positivity)
      linarith
    exact (not_lt.mpr hd) hv
  intro y hy
  have h₁ := h₀.trans (hmin y hy)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h₁ (Real.exp_pos _))

/-- Uniform lower bound up to any regular time. The upper barrier D
has disappeared. No bound for D over the family is needed. -/
theorem uniform_curvature {D : Set (Plane → ℝ)} {R C L : ℝ}
    (hc : compactC1 D) (hm : ∀ m ∈ D, Coefficient m C)
    (hf : ∀ m ∈ D, flatOutside m R) (he : ∀ m ∈ D, leaves m R)
    (hC : 0 < C) (hL : 0 < L) (hB : 0 ≤ B) (h₀ : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m ∈ D, ∀ (T : ℝ) (P : ℝ → ℝ) (X p : Family),
      0 ≤ T → 0 ≤ P 0 → P 0 ≤ L → SmoothOn m R T P X p →
      ∀ k dt dx dxx A b K : Scalar, Heat T k dt dx dxx A b K →
        (∀ x ∈ Icc 0 1, c ≤ k 0 x) → (∀ z ∈ cylinder T, -B ≤ K z.1 z.2) →
        ∀ z ∈ cylinder T, δ ≤ k z.1 z.2 := by
  obtain ⟨M,hM,h₁⟩ := uniform_life hc hm hf he hC hL
  refine ⟨c*Real.exp (-B*M),by positivity,?_⟩
  intro m h T P X p ht hp hL' hs k dt dx dxx A b K hheat hi hk z hz
  have hl := h₁ m h T P X p ht hp hL' hs
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (hz.1.2.trans hl) (neg_nonpos.mpr hB))) h₀.le).trans
    (hheat.lower ht h₀ hi hk z hz)

#print axioms cylinder_compact
#print axioms cylinder_nonempty
#print axioms barrier_derivative
#print axioms Heat.upper
#print axioms Heat.slope_nonpos
#print axioms Heat.minimum_spatial
#print axioms Heat.lower
#print axioms uniform_curvature

end Helmholtz.Concentration.Shortening
end
