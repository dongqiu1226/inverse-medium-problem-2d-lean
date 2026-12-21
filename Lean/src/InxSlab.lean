import InxRayBounds

/-!
TeX 2220–2230, 2379–2380 and 2436–2457. Real characteristics of
p₀=ξ²+η²−n₀. The high-horizontal cone is used only after a visit.
Vertical force is not required to vanish outside a horizontal strip.
-/
noncomputable section
open Set
open scoped Topology

namespace Helmholtz.Instability.Strip

def horizontal (n : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (fun z ↦ n z y) x

structure Ray (n : ℝ → ℝ → ℝ) where
  X : ℝ → ℝ
  Y : ℝ → ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  dx : ∀ t, HasDerivAt X (2*A t) t
  dy : ∀ t, HasDerivAt Y (2*B t) t
  da : ∀ t, HasDerivAt A (horizontal n (X t) (Y t)) t
  db : ∀ t, HasDerivAt B (deriv (n (X t)) (Y t)) t
  shell : ∀ t, A t^2+B t^2 = n (X t) (Y t)

variable {n : ℝ → ℝ → ℝ}

def FreeOutside (n : ℝ → ℝ → ℝ) := ∀ x y : ℝ, 1/4 ≤ x^2+y^2 → n x y=1
def SmallForce (n : ℝ → ℝ → ℝ) := ∀ x y, |horizontal n x y| ≤ 1/32
def Leaves (r : Ray n) :=
  ∀ s t : ℝ, r.X s^2+r.Y s^2 ≤ 1 → 4 < |t-s| → 1 < r.X t^2+r.Y t^2

theorem force_active (h : FreeOutside n) {x y : ℝ} (ha : horizontal n x y ≠ 0) :
    x^2+y^2 ≤ 1 := by
  by_contra! hn
  have he : 1/4 < x^2+y^2 := by linarith
  have hc : Continuous (fun z : ℝ ↦ z^2+y^2) := by fun_prop
  apply ha
  unfold horizontal
  suffices h₀ : HasDerivAt (fun z ↦ n z y) 0 x from h₀.deriv
  refine (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds he)] with z hz
  exact h _ _ (le_of_lt hz)

theorem ray_variation (r : Ray n) (h : FreeOutside n) (hf : SmallForce n)
    (he : Leaves r) (s t : ℝ) : |r.A s-r.A t| ≤ 1/4 := by
  refine variation r.da (fun u ↦ hf _ _) ?_ s t
  intro a b ha hb
  by_contra! ht
  exact (not_lt_of_ge (force_active h hb)) (he a b (force_active h ha) ht)

theorem Ray.contX (r : Ray n) : Continuous r.X :=
  continuous_iff_continuousAt.mpr (fun t ↦ (r.dx t).continuousAt)
theorem Ray.contY (r : Ray n) : Continuous r.Y :=
  continuous_iff_continuousAt.mpr (fun t ↦ (r.dy t).continuousAt)
theorem Ray.contA (r : Ray n) : Continuous r.A :=
  continuous_iff_continuousAt.mpr (fun t ↦ (r.da t).continuousAt)
theorem Ray.contB (r : Ray n) : Continuous r.B :=
  continuous_iff_continuousAt.mpr (fun t ↦ (r.db t).continuousAt)

theorem forward (r : Ray n) (h : FreeOutside n) (hf : SmallForce n) (he : Leaves r)
    {s : ℝ} (hs : 1/2 ≤ r.A s) : StrictMono r.X := by
  intro a b hab
  have hu := derivative_lower (C := 1/2) hab.le r.contX.continuousOn (by
    intro t _
    exact ⟨_,r.dx t,by linarith [(abs_le.mp (ray_variation r h hf he t s)).1]⟩)
  linarith

theorem backward (r : Ray n) (h : FreeOutside n) (hf : SmallForce n) (he : Leaves r)
    {s : ℝ} (hs : r.A s ≤ -1/2) : StrictAnti r.X := by
  intro a b hab
  have hu := derivative_lower (C := 1/2) hab.le r.contX.continuousOn.neg (by
    intro t _
    exact ⟨_,(r.dx t).neg,by linarith [(abs_le.mp (ray_variation r h hf he t s)).2]⟩)
  simp only [Pi.neg_apply] at hu
  linarith

theorem through_slab (r : Ray n) (h : FreeOutside n) (hf : SmallForce n) (he : Leaves r)
    {a b s t v : ℝ} (hs : r.X s ∈ Ioo a b) (ht : r.X t ∈ Ioo a b)
    (hv : 1/2 ≤ |r.A v|) (u : ℝ) (hu : u ∈ Icc s t) : r.X u ∈ Ioo a b := by
  rcases le_total 0 (r.A v) with h₀|h₀
  · rw [abs_of_nonneg h₀] at hv
    have hm := (forward r h hf he hv).monotone
    exact ⟨hs.1.trans_le (hm hu.1),(hm hu.2).trans_lt ht.2⟩
  · rw [abs_of_nonpos h₀] at hv
    have hm := (backward r h hf he (by linarith : r.A v ≤ -1/2)).antitone
    exact ⟨ht.1.trans_le (hm hu.2),(hm hu.1).trans_lt hs.2⟩

def HorizontalSlab (n : ℝ → ℝ → ℝ) (a b : ℝ) :=
  ∀ x ∈ Ioo a b, ∀ y, horizontal n x y = 0

theorem background_slab {χ : ℝ → ℝ} {a b : ℝ} (hχ : ∀ x ∈ Ioo a b, χ x = 1)
    (ψ : ℝ → ℝ) (lam₀ w : ℝ) (P : ℕ) :
    HorizontalSlab (background χ ψ lam₀ w P) a b :=
  fun _ hx y ↦ (horizontal_slab hχ ψ lam₀ w P hx y).deriv

theorem momentum_fixed (r : Ray n) {a b s t : ℝ} (h : HorizontalSlab n a b)
    (hst : s ≤ t) (hX : ∀ u ∈ Icc s t, r.X u ∈ Ioo a b) : r.A t = r.A s := by
  refine constant_segment hst r.contA.continuousOn ?_
  intro u hu
  have hd := r.da u
  rw [h _ (hX u (Ioo_subset_Icc_self hu))] at hd
  exact hd

theorem stays_off_axis (r : Ray n) (h : FreeOutside n) (hf : SmallForce n)
    (he : Leaves r) {a b s t δ : ℝ} (hz : HorizontalSlab n a b)
    (hs : r.X s ∈ Ioo a b) (ht : r.X t ∈ Ioo a b) (hst : s ≤ t)
    (hd : δ < 1/8) (ha : |r.A s| ≤ 1-δ) : |r.A t| ≤ 1-δ := by
  by_contra! hu
  have hx := through_slab r h hf he hs ht (by linarith : 1/2 ≤ |r.A t|)
  rw [momentum_fixed r hz hst hx] at hu
  linarith

#print axioms force_active
#print axioms ray_variation
#print axioms Ray.contX
#print axioms Ray.contY
#print axioms Ray.contA
#print axioms Ray.contB
#print axioms forward
#print axioms backward
#print axioms through_slab
#print axioms background_slab
#print axioms momentum_fixed
#print axioms stays_off_axis

end Helmholtz.Instability.Strip
end
