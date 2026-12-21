import GeProducts

/-!
Appendix B.2, lines 2951–2987. Classification C.
The real ray momentum is embedded componentwise into complex polynomial
jets. Its energy and its constant optical speed are evaluated before
the stationary angle is chosen.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev ScalarRows := ℕ → ℝ → ℂ

def plain (a : ScalarRows) : Rows := fun i => inU (a i)

def polynomialReal (J : ℕ) (a : ScalarRows) (u : ℝ) :=
  ∑ i ∈ Finset.range (J+1), (u:ℂ)^i * a i u

def realSeries (J : ℕ) (a : ScalarRows) : P := tower J X (fun i => stamp J (a i))

def kinetic (v : Momentum) (u : ℝ) := v 0 u*v 0 u + v 1 u*v 1 u

variable {J : ℕ} {a : ScalarRows} {f g : ℝ → ℂ} {v : Momentum}

theorem plain_eval (J : ℕ) (p : P) (θ : ℝ) (a : ScalarRows) :
    series J p θ (plain a) = realSeries J a := by
  unfold series plain realSeries tower
  simp only [pull_inU,stamp]

theorem regular_plain (θ : ℝ) (ha : ∀ i ≤ J, SmoothAt J (a i) 0) :
    regularRows J θ (plain a) := fun i hi => smooth_inU θ (ha i hi)

theorem smooth_polynomial (ha : ∀ i ≤ J, SmoothAt J (a i) 0) :
    SmoothAt J (polynomialReal J a) 0 := by
  unfold polynomialReal
  refine smooth_sum (Finset.range (J+1)) (F := fun i u => (u:ℂ)^i*a i u) ?_
  intro i hi
  exact ((smooth_linear J 0).pow i).mul (ha i (by simpa using hi))

theorem stamp_polynomial (ha : ∀ i ≤ J, SmoothAt J (a i) 0) :
    Match J (stamp J (polynomialReal J a)) (realSeries J a) := by
  have h₀ : Vanish 1 (0:P) := fun i _ => by simp
  have h := series_eval h₀ (regular_plain 0 ha)
  rw [plain_eval] at h
  have he : polynomialAt J (plain a) = inU (polynomialReal J a) := rfl
  rw [he,pull_inU] at h
  exact h

theorem stamp_coeff {j : ℕ} (f : ℝ → ℂ) (hj : j ≤ J) :
    (stamp J f).coeff j = nc f 0 j := coeff_package _ _ hj

theorem stamp_congr (J : ℕ) (h : f =ᶠ[𝓝 (0:ℝ)] g) : stamp J f = stamp J g := by
  have he : nc f 0 = nc g 0 := funext (nc_congr h)
  rw [stamp,stamp,he]

theorem stamp_add (hf : SmoothAt J f 0) (hg : SmoothAt J g 0) :
    Match J (stamp J (fun u => f u + g u)) (stamp J f + stamp J g) := by
  intro i hi
  rw [coeff_add,stamp_coeff _ hi,stamp_coeff _ hi,stamp_coeff _ hi,nc_add hf hg hi]

theorem stamp_mul (hf : SmoothAt J f 0) (hg : SmoothAt J g 0) :
    Match J (stamp J (fun u => f u * g u)) (stamp J f * stamp J g) := by
  intro i hi
  rw [stamp_coeff _ hi,nc_mul hf hg hi,coeff_product]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [stamp_coeff _ (show k ≤ J by omega),stamp_coeff _ (show i-k ≤ J by omega)]

theorem stamp_kinetic (hv : ∀ l, SmoothAt J (v l) 0) :
    Match J (stamp J (kinetic v)) (dot (vStamp J v) (vStamp J v)) :=
  (stamp_add ((hv 0).mul (hv 0)) ((hv 1).mul (hv 1))).trans
    ((stamp_mul (hv 0) (hv 0)).add (stamp_mul (hv 1) (hv 1)))

theorem real_energy (hv : ∀ l, SmoothAt J (v l) 0)
    (ha : ∀ i ≤ J, SmoothAt J (a i) 0)
    (he : kinetic v =ᶠ[𝓝 (0:ℝ)] polynomialReal J a) :
    Match J (dot (vStamp J v) (vStamp J v)) (realSeries J a) := by
  refine (stamp_kinetic hv).symm.trans ?_
  rw [stamp_congr J he]
  exact stamp_polynomial ha

theorem real_speed {d : ℝ → ℂ} (hv : ∀ l, SmoothAt J (v l) 0)
    (hg : SmoothAt J g 0) (he : kinetic v =ᶠ[𝓝 (0:ℝ)] polynomialReal J a)
    (hd : (fun u => g u * polynomialReal J a u) =ᶠ[𝓝 (0:ℝ)] d) :
    Match J (stamp J g * dot (vStamp J v) (vStamp J v)) (stamp J d) := by
  have hk : SmoothAt J (kinetic v) 0 :=
    ((hv 0).mul (hv 0)).add ((hv 1).mul (hv 1))
  have he' : (fun u => g u * kinetic v u) =ᶠ[𝓝 (0:ℝ)] d := by
    filter_upwards [he,hd] with u hu hd'
    rw [hu]
    exact hd'
  refine ((Match.refl J (stamp J g)).mul (stamp_kinetic hv).symm).trans ?_
  exact (stamp_mul hg hk).symm.trans (Match.of_eq (stamp_congr J he'))

theorem initial_points (J : ℕ) {θ : ℝ} (h₀ : v 0 0 = ca θ) (h₁ : v 1 0 = sa θ) :
    Points θ (vStamp J v) := by
  unfold Points vStamp
  rw [stamp_coeff _ (Nat.zero_le J),stamp_coeff _ (Nat.zero_le J),nc_zero,nc_zero,h₀,h₁]
  exact ⟨rfl,rfl⟩

def SingleTrace (J : ℕ) (F G : ℝ → ℝ → ℂ) : Prop :=
  ∀ i ≤ J, ScalarTrace (fun t => nc (F t) 0 i) (fun t => nc (G t) 0 i)

theorem real_force {F g : ℝ → ℝ → ℂ} {b : ℝ → ScalarRows}
    (h : SingleTrace J F (fun t u => g t u * polynomialReal J (b t) u))
    (hg : ∀ t ∈ interiorTime, SmoothAt J (g t) 0)
    (hb : ∀ t ∈ interiorTime, ∀ i ≤ J, SmoothAt J (b t i) 0) :
    Trace J (fun t => stamp J (F t)) (fun t => stamp J (g t)*realSeries J (b t)) := by
  intro i hi
  have he : (fun t => (stamp J (F t)).coeff i) = fun t => nc (F t) 0 i :=
    funext fun _ => stamp_coeff _ hi
  rw [he]
  refine ⟨(h i hi).1,?_⟩
  intro t ht
  have hs := (stamp_mul (hg t ht) (smooth_polynomial (hb t ht))).trans
    ((Match.refl J _).mul (stamp_polynomial (hb t ht)))
  rw [← hs i hi,stamp_coeff _ hi]
  exact (h i hi).2 t ht

#print axioms plain_eval
#print axioms regular_plain
#print axioms smooth_polynomial
#print axioms stamp_polynomial
#print axioms stamp_coeff
#print axioms stamp_congr
#print axioms stamp_add
#print axioms stamp_mul
#print axioms stamp_kinetic
#print axioms real_energy
#print axioms real_speed
#print axioms initial_points
#print axioms real_force
end Helmholtz.Concentration.BTwo.Ge
end
