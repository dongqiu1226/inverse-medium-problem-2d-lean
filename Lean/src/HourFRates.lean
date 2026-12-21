import HourFSpectrum

/-! Products of rapid sequences with polynomial families, including
the graph loss for the unbounded generator. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    {u : ℕ → X} {v : ℕ → Y} {w : ℕ → Z} {t N k : ℕ → ℝ}

theorem rapid_dom (hu : Negligible t u) (h : ∀ m, ‖v m‖ ≤ ‖u m‖) : Negligible t v := by
  intro r
  obtain ⟨C,H⟩ := hu r
  exact ⟨C,H.mono fun m hm => (h m).trans hm⟩

theorem rapid_norm (hu : Negligible t u) : Negligible t (fun m => ‖u m‖) :=
  rapid_dom hu (fun _ => by simp)

theorem rapid_le {a : ℕ → ℝ} (ha : Negligible t a) (h : ∀ m, ‖v m‖ ≤ a m) :
    Negligible t v := rapid_dom ha (fun m => (h m).trans (le_abs_self _))

theorem mod_const (t : ℕ → ℝ) (c : X) : Moderate t (fun _ => c) :=
  ⟨0,‖c‖,norm_nonneg _,Eventually.of_forall fun _ => by simp⟩

theorem mod_product (ht : ∀ m, 0 < t m) (hu : Moderate t u) (hv : Moderate t v)
    (h : ∀ m, ‖w m‖ ≤ ‖u m‖*‖v m‖) : Moderate t w := by
  obtain ⟨j,C,hC,H⟩ := hu
  obtain ⟨l,D,hD,G⟩ := hv
  refine ⟨j+l,C*D,mul_nonneg hC hD,?_⟩
  filter_upwards [H,G] with m hm hm'
  have hp := ht m
  refine (h m).trans ((mul_le_mul hm hm' (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [pow_add]
  field_simp <;> ring

theorem rapid_product (ht : ∀ m, 0 < t m) (hu : Moderate t u) (hv : Negligible t v)
    (h : ∀ m, ‖w m‖ ≤ ‖u m‖*‖v m‖) : Negligible t w := by
  obtain ⟨j,C,hC,H⟩ := hu
  intro r
  obtain ⟨D,G⟩ := hv (r+j)
  refine ⟨C*D,?_⟩
  filter_upwards [H,G] with m hm hm'
  have hp := ht m
  refine (h m).trans ((mul_le_mul hm hm' (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [pow_add]
  field_simp <;> ring

theorem rapid_left {a b : ℕ → ℝ} (ht : ∀ m, 0 < t m) (ha : Moderate t a)
    (hb : Negligible t b) : Negligible t (fun m => a m * b m) :=
  rapid_product ht ha hb (fun _ => (norm_mul _ _).le)

theorem rapid_right {a b : ℕ → ℝ} (ht : ∀ m, 0 < t m) (ha : Negligible t a)
    (hb : Moderate t b) : Negligible t (fun m => a m * b m) :=
  rapid_product ht hb ha (fun _ => by rw [norm_mul,mul_comm])

theorem mod_mul {a b : ℕ → ℝ} (ht : ∀ m, 0 < t m) (ha : Moderate t a)
    (hb : Moderate t b) : Moderate t (fun m => a m * b m) :=
  mod_product ht ha hb (fun _ => (norm_mul _ _).le)

theorem mod_k (d : Mesh N k) : Moderate (scale k) k := by
  refine ⟨1,1,zero_le_one,Eventually.of_forall fun m => ?_⟩
  rw [scale,pow_one,inv_inv,one_mul,Real.norm_of_nonneg (zero_le_one.trans (d.large m))]

theorem mod_k_sq (d : Mesh N k) : Moderate (scale k) (fun m => (k m)^2) := by
  simpa only [pow_two] using mod_mul d.pos (mod_k d) (mod_k d)

theorem mod_nu (d : Mesh N k) {«λ₀» : ℝ} («hλ» : 0 < «λ₀») :
    Moderate (scale k) (fun m => parameter «λ₀» (k m)) := by
  have hc := mod_sum d (mod_mul d.pos (mod_k d) (mod_const _ «λ₀»⁻¹)) (mod_const _ (1:ℝ))
  apply mod_dom hc
  intro m
  have hp := zero_lt_one.trans_le (d.large m)
  change ‖Real.sqrt ((k m/«λ₀»)^2+1/4)‖ ≤ ‖k m * «λ₀»⁻¹ + 1‖
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),← div_eq_mul_inv,
    Real.norm_of_nonneg (by positivity),Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [div_pos hp «hλ»]⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : SphereChart E}
    {W D L P : ℕ → E} {«λ₀» : ℝ}

theorem mod_defect (d : Mesh N k) («hλ» : 0 < «λ₀») (hw : Moderate (scale k) W)
    (hd : Moderate (scale k) D) :
    Moderate (scale k) (fun m => Sphere.defect (parameter «λ₀» (k m)) (W m) (D m)) := by
  apply mod_dom (mod_sum d (mod_norm hd) (mod_mul d.pos (mod_nu d «hλ») (mod_norm hw)))
  intro m
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ parameter «λ₀» (k m) from
    Real.sqrt_nonneg _)]
  exact le_abs_self _

theorem rapid_near (d : Mesh N k)
    {B B' : ℕ → E →L[ℂ] E} {M ε : ℕ → ℝ}
    (hw : ∀ m, Graph S.D (W m) (D m)) (hd : ∀ m, Graph S.D (D m) (L m))
    (hs : ∀ m, SpectralSquare «λ₀» (W m) (L m) (P m))
    (he : ∀ m, Elliptic S.D (B m) (B' m) (parameter «λ₀» (k m)) (M m) (ε m))
    (hM : Moderate (scale k) M) (hε : Negligible (scale k) ε)
    (hu : Moderate (scale k) (fun m => Sphere.defect (parameter «λ₀» (k m)) (W m) (D m)))
    (hg : Negligible (scale k) (fun m => B' m (helmholtz (k m) (W m) (P m)))) :
    Negligible (scale k) (fun m => B m (Sphere.defect (parameter «λ₀» (k m)) (W m) (D m))) := by
  have h₁ := rapid_left d.pos hM (rapid_left d.pos (mod_const _ ((«λ₀»^2)⁻¹)) (rapid_norm hg))
  have h₂ := rapid_right d.pos hε (mod_norm hu)
  exact rapid_le (h₁.add h₂) (fun m => near_bound (hw m) (hd m) (hs m) (he m))

variable {C B : ℕ → E →L[ℂ] E} {T : ℕ → E →L[ℂ] GlobalWave}
    {η : ℕ → ℝ} {x y : ℕ → GlobalWave}

theorem rapid_cost (d : Mesh N k) (hT : Moderate (scale k) T) (hC : Moderate (scale k) C)
    (hη : Negligible (scale k) η)
    (hu : Moderate (scale k) (fun m => Sphere.defect (parameter «λ₀» (k m)) (W m) (D m)))
    (hB : Negligible (scale k) (fun m => B m (Sphere.defect (parameter «λ₀» (k m)) (W m) (D m))))
    (hx : Negligible (scale k) (fun m => x m - T m (C m (W m))))
    (hy : Negligible (scale k) (fun m => y m - T m (S.P (C m (W m))))) :
    Negligible (scale k) (fun m => localCost S (C m) (B m) (T m)
      (parameter «λ₀» (k m)) (η m) (W m) (D m) (x m) (y m)) := by
  have h₁ := rapid_left d.pos (mod_mul d.pos (mod_norm hT) (mod_norm hC)) (rapid_norm hB)
  have h₂ := rapid_right d.pos hη (mod_norm hu)
  exact ((rapid_norm hx).add (rapid_right d.pos (h₁.add h₂) (mod_const _ π))).add (rapid_norm hy)

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
