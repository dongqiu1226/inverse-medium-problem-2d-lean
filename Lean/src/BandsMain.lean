import FinishCrossStatic


/-! Both ordinary spectral inputs can be restricted to compactly
supported scalar functions. The cutoff below is absolute, since the
actual resolvent is a contraction independently of c, C and h. -/
noncomputable section
open Set Filter MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff InnerProduct SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

variable {m : Plane → ℝ} {v w : State} {J : Op} {h : ℝ} {Q : Quantizer}

theorem graph_positive (hg : Graph m h v w) : 0 ≤ RCLike.re (inner ℂ v w) := by
  obtain ⟨f,g,hv,hw,hfg⟩ := hg
  have he : inner ℂ v w = inner ℂ f g := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv,hw] with x hx hy
    rw [hx,hy]
    simp [RCLike.inner_apply,mul_assoc,mul_left_comm]
  rw [he,← Lp.inner_fourier_eq f,L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) _ _)]
  apply integral_nonneg_of_ae
  filter_upwards [hfg] with ξ hξ
  rw [← hξ]
  have hp : 0 ≤ P1S4Resolvent.energy h ξ := by unfold P1S4Resolvent.energy; positivity
  change 0 ≤ RCLike.re (inner ℂ ((𝓕 f : State) ξ)
    ((P1S4Resolvent.energy h ξ : ℂ) • (𝓕 f : State) ξ))
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  have hr (a : ℝ) : ((a:ℂ)^2).re = a^2 := by rw [← Complex.ofReal_pow,Complex.ofReal_re]
  simpa [hr] using mul_nonneg hp (sq_nonneg ‖(𝓕 f : State) ξ‖)

theorem contraction (hj : IsResolvent m h J) : ‖J‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  have hp := graph_positive ((hj f (J f)).mpr rfl)
  have he := norm_add_sq (𝕜:=ℂ) (J f) (f-J f)
  rw [show J f + (f-J f) = f by abel] at he
  rw [one_mul]
  nlinarith [norm_nonneg f,sq_nonneg ‖f-J f‖]

theorem compact_profile (f : 𝓢(ℝ,ℂ)) :
    ∃ g : 𝓢(ℝ,ℂ), HasCompactSupport (g : ℝ → ℂ) ∧
      tsupport (g : ℝ → ℂ) ⊆ tsupport (f : ℝ → ℂ) ∧
      ((∀ t, star (f t) = f t) → ∀ t, star (g t) = g t) ∧
      ∀ t, |t| ≤ 1 → g t = f t := by
  let ψ : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,by norm_num⟩
  let u : ℝ → ℂ := fun t => (ψ t:ℂ) * f t
  have hk : HasCompactSupport u := (ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hd : ContDiff ℝ ∞ u := (Complex.ofRealCLM.contDiff.comp ψ.contDiff).mul f.smooth'
  refine ⟨hk.toSchwartzMap hd,hk,?_,?_,?_⟩
  · apply closure_mono
    intro z hz
    exact right_ne_zero_of_mul (show (ψ z:ℂ)*f z ≠ 0 from hz)
  · intro hf t
    change star ((ψ t:ℂ)*f t) = (ψ t:ℂ)*f t
    rw [star_mul,hf,Complex.star_def,Complex.conj_ofReal,mul_comm]
  intro t ht
  change (ψ t:ℂ)*f t = f t
  have hψ : ψ t = 1 := ψ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact ht)
  rw [hψ,Complex.ofReal_one,one_mul]

theorem smooth_eq (f g : 𝓢(ℝ,ℂ)) (he : ∀ t, |t| ≤ 1 → g t = f t)
    (hj : IsResolvent m h J) : smooth J g = smooth J f := by
  apply cfc_congr
  intro z hz
  have h₁ : ‖(1:Op)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact he z.re ((Complex.abs_re_le_norm _).trans
    ((spectrum.norm_le_norm_mul_of_mem hz).trans
      ((mul_le_mul_of_nonneg_left h₁ (norm_nonneg J)).trans
        (by rw [mul_one]; exact contraction hj))))

theorem principal_eq (f g : 𝓢(ℝ,ℂ)) (he : ∀ t, |t| ≤ 1 → g t = f t)
    (hm : ∀ x, 0 < m x) :
    (fun t => (g t).re) ∘ reciprocal m = (fun t => (f t).re) ∘ reciprocal m := by
  funext z
  have hp := hm z.1
  have hr : |reciprocal m z| ≤ 1 := by
    unfold reciprocal
    rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  simp only [Function.comp_apply,he _ hr]

def CompactSpectral (Q : Quantizer) :=
  ∀ (f : 𝓢(ℝ,ℂ)), HasCompactSupport (f : ℝ → ℂ) →
    ∀ n N : ℕ, ∃ j, ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B →
    ∃ D > (0:ℝ), ∀ ε, InRange ε → ∀ m, Coefficient c C B j m →
      ∀ J, IsResolvent m ε J → IsSelfAdjoint J →
      Expansion Q ε n N D (spectralRegion m f) (smooth J f)

theorem spectral_of_compact (h : CompactSpectral Q) : Spectral Q := by
  intro f n N
  obtain ⟨g,hg,hs,_,he⟩ := compact_profile f
  obtain ⟨j,hj⟩ := h g hg n N
  refine ⟨j,?_⟩
  intro c C B hc hC hB
  obtain ⟨D,hD,h₀⟩ := hj c C B hc hC hB
  refine ⟨D,hD,?_⟩
  intro ε hr m hm J hJ hsa
  obtain ⟨u,hu,ht⟩ := h₀ ε hr m hm J hJ hsa
  rw [← smooth_eq f g he hJ]
  exact ⟨u,fun i hi => ⟨(hu i hi).1,fun z hz => (hu i hi).2 _ (fun h => hz (hs h))⟩,ht⟩

section
variable {m : Plane → ℝ} {a b : Pair → ℝ} {z : Pair} {w : Word}
    {i k M L N : ℕ} {E : ℝ} {u : Symbol}

theorem Formula.derivatives_all (h : Formula m a b z w (i+2) k M E u)
    (hi : i < L) (hk : k ≤ N) (he : 0 ≤ E) :
    Derivatives m a b z (i+2) k (inputs w + L + N + 1) (M*E) ‖iteratedFDeriv ℝ k u z‖ := by
  obtain ⟨n,hn,c,d,t,hc,hd,ht⟩ := h
  refine ⟨n,fun l => ‖c l‖,fun l => (d l).map Prod.fst,?_,?_,?_⟩
  · intro l
    obtain ⟨x,p,hx,ha⟩ := hd l
    exact ⟨ha.degree.2.2.trans (by omega),x,p,hx,ha.degree.1,ha.degree.2.1⟩
  · simp only [abs_norm]
    calc
      _ ≤ ∑ _l : Fin n, E := Finset.sum_le_sum fun l _ => hc l
      _ = n * E := by simp
      _ ≤ M * E := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) he
  simp only [abs_norm]
  have hpos (l : Fin n) :
      0 ≤ (((d l).map Prod.fst).map (ordinary m a b z)).prod :=
    (norm_nonneg _).trans (tensor_le (d l))
  apply ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun l _ => mul_nonneg (norm_nonneg _) (hpos l))
  intro v
  rw [ht,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro l _
  simp only [norm_mul,Complex.norm_real,norm_prod]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (tensor_le (d l)) (norm_nonneg _))
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => readCoord_le _ _))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (hpos l))

end

def OrderedFormula :=
  ∀ w : Word, w.localized → ∀ f : 𝓢(ℝ,ℂ), (∀ t, star (f t) = f t) →
    ∀ L N : ℕ, ∃ j M : ℕ, ∃ g : Chart → Fin M → ℂ,
    ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B →
    ContinuousOn g (box c C) ∧ ∃ D > (0 : ℝ),
    ∀ ε, InRange ε → ∀ m : Plane → ℝ, Coefficient c C B j m →
    ∀ J, IsResolvent m ε J → IsSelfAdjoint J →
    ∀ a b : Pair → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      ContDiff ℝ ∞ b → HasCompactSupport b → FixedJets j B a → FixedJets j B b →
    ∃ u : ℕ → Symbol,
    (∀ i < L, ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i) ∧
      ∀ k ≤ N, ∀ z, Identity g w m a b z (i+2) k (u i)) ∧
    ‖w.operator ε (smooth J f) a b -
      (First.operator ε (w.first ((fun t => (f t).re) ∘ reciprocal m) a b) +
        ∑ i ∈ Finset.range L, ε^(i+2) • leftComplex ε (u i))‖ ≤ D*ε^(L+2)

theorem OrderedFormula.six (h : OrderedFormula) : OrdinarySix :=
  fun w hw => h w (tests_local w hw)

theorem OrderedFormula.local_rules (p : OrderedFormula) : LocalCalculus := by
  intro w hw f hf L N
  obtain ⟨j,M,g,hg⟩ := p w hw f hf L N
  refine ⟨j,inputs w + L + N + 1,?_⟩
  intro c C B hc hC hB
  obtain ⟨hcont,D,hD,hr⟩ := hg c C B hc hC hB
  obtain ⟨E,hE,hg'⟩ := coefficient_bound g hcont
  refine ⟨max D (M*E),hD.trans_le (le_max_left _ _),?_⟩
  intro ε r m hm J hJ hs a b ha ha' hb hb' ja jb
  obtain ⟨u,hu,he⟩ := hr ε r m hm J hJ hs a b ha ha' hb hb' ja jb
  refine ⟨u,?_,he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg r.1.le _))⟩
  intro i hi
  obtain ⟨hd,hk,ht⟩ := hu i hi
  refine ⟨hd,hk,?_⟩
  intro k hN z
  have h : Formula m a b z w (i+2) k M E (u i) := by
    obtain ⟨n,hn,σ,d,t,h₁,h₂⟩ := ht k hN z
    exact ⟨n,hn,fun l => g (chart (m z.1) z.2) (σ l),d,t,
      fun l => hg' _ (hm.values _) _ _,h₁,h₂⟩
  obtain ⟨n,v,d,hv,hc',ht'⟩ := h.derivatives_all hi hN hE
  exact ⟨n,v,d,hv,hc'.trans (le_max_right _ _),ht'⟩

def CompactWords :=
  ∀ w : Word, w.localized → ∀ f : 𝓢(ℝ,ℂ), HasCompactSupport (f : ℝ → ℂ) → (∀ t, star (f t) = f t) →
    ∀ L N : ℕ, ∃ j M : ℕ, ∃ g : Chart → Fin M → ℂ,
    ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B →
    ContinuousOn g (box c C) ∧ ∃ D > (0 : ℝ),
    ∀ ε, InRange ε → ∀ m : Plane → ℝ, Coefficient c C B j m →
    ∀ J, IsResolvent m ε J → IsSelfAdjoint J →
    ∀ a b : Pair → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      ContDiff ℝ ∞ b → HasCompactSupport b → FixedJets j B a → FixedJets j B b →
    ∃ u : ℕ → Symbol,
    (∀ i < L, ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i) ∧
      ∀ k ≤ N, ∀ z, Identity g w m a b z (i+2) k (u i)) ∧
    ‖w.operator ε (smooth J f) a b -
      (First.operator ε (w.first ((fun t => (f t).re) ∘ reciprocal m) a b) +
        ∑ i ∈ Finset.range L, ε^(i+2) • leftComplex ε (u i))‖ ≤ D*ε^(L+2)



theorem ordinary_of_compact (h : CompactWords) : OrderedFormula := by
  intro w hw f hf L N
  obtain ⟨g,hg,_,hs,he⟩ := compact_profile f
  obtain ⟨j,M,c₀,h₀⟩ := h w hw g hg (hs hf) L N
  refine ⟨j,M,c₀,?_⟩
  intro c C B hc hC hB
  obtain ⟨hcont,D,hD,h₁⟩ := h₀ c C B hc hC hB
  refine ⟨hcont,D,hD,?_⟩
  intro ε hr m hm J hJ hsa a b ha ha' hb hb' ja jb
  rw [← smooth_eq f g he hJ,← principal_eq f g he (fun x => hc.trans_le (hm.values x).1)]
  exact h₁ ε hr m hm J hJ hsa a b ha ha' hb hb' ja jb

#print axioms contraction
#print axioms spectral_of_compact
#print axioms ordinary_of_compact
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end




/-! The two terminal diagonals in the differential parametrix for
z(1+P)-1. All graph statements below use the project's physical
Fourier graph. No unbounded operator is multiplied as a bounded one. -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Resolvent
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

def diagonal (G H : ℕ → Op) : ℕ → Op
  | 0 => G 0
  | j+1 => G (j+1) + H j

def poly (ε : ℝ) (B : ℕ → Op) (n : ℕ) : Op :=
  ∑ j ∈ Finset.range n, (ε^j) • B j

def row (ε : ℝ) (F G H : ℕ → Op) (j : ℕ) :=
  F j + ε • (G j + ε • H j)

/-- The only terms left after inversion are the last two diagonals.
At n=0 the sum contains just the principal inverse. -/
theorem two_diagonals (ε : ℝ) (F G H : ℕ → Op) (n : ℕ)
    (h₀ : F 0 = 1) (hs : ∀ j < n, F (j+1) = -diagonal G H j) :
    poly ε (row ε F G H) (n+1) =
      1 + (ε^(n+1)) • (diagonal G H n + ε • H n) := by
  induction n with
  | zero => simp [poly,row,diagonal,h₀]
  | succ n ih =>
    rw [poly,Finset.sum_range_succ]
    rw [poly] at ih
    rw [ih (fun j hj => hs j (Nat.lt_succ_of_lt hj)),row,hs n (Nat.lt_succ_self _),
      show diagonal G H (n+1) = G (n+1) + H n from rfl,pow_succ ε (n+1),mul_smul]
    simp only [smul_add,smul_neg]
    abel

variable {m : Plane → ℝ} {ε : ℝ} {J B T : Op} {z : ℂ}

def cauchy (J : Op) (z : ℂ) := cfc (fun w : ℂ => (z-w)⁻¹) J

theorem spectrum_distance (hs : IsSelfAdjoint J) {w : ℂ} (hw : w ∈ spectrum ℂ J) :
    |z.im| ≤ ‖z-w‖ := by
  have he := hs.mem_spectrum_eq_re hw
  have hi : w.im = 0 := by rw [he,Complex.ofReal_im]
  simpa only [Complex.sub_im,hi,sub_zero] using Complex.abs_im_le_norm (z-w)

theorem cauchy_norm (hs : IsSelfAdjoint J) (hz : z.im ≠ 0) :
    ‖cauchy J z‖ ≤ |z.im|⁻¹ := by
  apply norm_cfc_le (by positivity)
  intro w hw
  rw [norm_inv]
  simpa only [one_div] using
    one_div_le_one_div_of_le (abs_pos.mpr hz) (spectrum_distance (z:=z) hs hw)

theorem cauchy_mul (hs : IsSelfAdjoint J) (hz : z.im ≠ 0) :
    cauchy J z * (z • (1:Op) - J) = 1 := by
  have h (w : ℂ) (hw : w ∈ spectrum ℂ J) : z-w ≠ 0 :=
    norm_pos_iff.mp ((abs_pos.mpr hz).trans_le (spectrum_distance hs hw))
  have hc : ContinuousOn (fun w : ℂ => z-w) (spectrum ℂ J) :=
    (continuous_const.sub continuous_id).continuousOn
  have he : cfc (fun w : ℂ => z-w) J = z • (1:Op) - J := by
    change cfc (fun w : ℂ => z - id w) J = _
    rw [cfc_sub (fun _ : ℂ => z) id J continuous_const.continuousOn
      continuous_id.continuousOn,cfc_const z J hs.isStarNormal,cfc_id ℂ J hs.isStarNormal,
      Algebra.algebraMap_eq_smul_one]
  rw [cauchy,← he,← cfc_mul (fun w : ℂ => (z-w)⁻¹) (fun w : ℂ => z-w) J (hc.inv₀ h) hc]
  have h₁ : cfc (fun _ : ℂ => (1:ℂ)) J = 1 := by
    rw [cfc_const _ J hs.isStarNormal,map_one]
  exact (cfc_congr (a:=J) (g:=fun _ : ℂ => (1:ℂ))
    (fun w hw => inv_mul_cancel₀ (h w hw))).trans h₁

/-- Applying the exact graph to a single coefficient of the inverse. -/
theorem row_graph (hj : IsResolvent m ε J) (hz : z ≠ 0)
    (hg : ∀ v, Graph m ε (B v) (z⁻¹ • (T v + B v) - B v)) :
    z • B = J * (T+B) := by
  ext v : 1
  have hv := (hj _ (B v)).mp (hg v)
  rw [map_smul] at hv
  change z • B v = J (T v + B v)
  exact (congrArg (z • ·) hv.symm).trans (smul_inv_smul₀ hz _)

/-- The exact graph identities imply the same equation for the
polynomial in the small parameter. -/
theorem sum_graph (B T : ℕ → Op) (n : ℕ)
    (hj : IsResolvent m ε J) (hz : z ≠ 0)
    (hg : ∀ j < n, ∀ v, Graph m ε (B j v) (z⁻¹ • (T j v + B j v) - B j v)) :
    z • poly ε B n = J * (poly ε T n + poly ε B n) := by
  unfold poly
  rw [Finset.smul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj'
  rw [smul_comm z (ε^j),row_graph hj hz (hg j (Finset.mem_range.mp hj')),
    ← smul_add,mul_smul_comm]

theorem cauchy_error (hs : IsSelfAdjoint J) (hz : z.im ≠ 0)
    (he : z • B = J * ((1+T)+B)) :
    z⁻¹ • ((1:Op)+B) - cauchy J z = z⁻¹ • (cauchy J z * (J*T)) := by
  have hn : z ≠ 0 := fun h => hz (by rw [h,Complex.zero_im])
  have h₁ : (z • (1:Op) - J) * (1+B) = z • (1:Op) + J*T := by
    rw [sub_mul,smul_mul_assoc,one_mul,smul_add,he]
    simp only [mul_add,mul_one]
    abel
  have h₂ : 1+B = z • cauchy J z + cauchy J z * (J*T) := by
    have h := congrArg (fun X : Op => cauchy J z * X) h₁
    change cauchy J z * ((z • (1:Op) - J) * (1+B)) =
      cauchy J z * (z • (1:Op) + J*T) at h
    rw [← mul_assoc,cauchy_mul hs hz,one_mul,mul_add,mul_smul_comm,mul_one] at h
    exact h
  rw [h₂,smul_add,inv_smul_smul₀ hn,add_sub_cancel_left]

theorem cauchy_error_bound (hs : IsSelfAdjoint J) (hz : z.im ≠ 0)
    (he : z • B = J * ((1+T)+B)) :
    ‖z⁻¹ • ((1:Op)+B) - cauchy J z‖ ≤ |z.im|⁻¹ * (|z.im|⁻¹ * (‖J‖ * ‖T‖)) := by
  rw [cauchy_error hs hz he,norm_smul,norm_inv]
  have hp : 0 < |z.im| := abs_pos.mpr hz
  have hv : ‖z‖⁻¹ ≤ |z.im|⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hp (Complex.abs_im_le_norm _)
  refine mul_le_mul hv ?_ (norm_nonneg _) (by positivity)
  exact (norm_mul_le _ _).trans (mul_le_mul (cauchy_norm hs hz)
    (norm_mul_le _ _) (norm_nonneg _) (by positivity))

theorem inverse_remainder (F G H B : ℕ → Op) (n : ℕ)
    (hj : IsResolvent m ε J) (hs : IsSelfAdjoint J) (hz : z.im ≠ 0)
    (h₀ : F 0 = 1) (ht : ∀ j < n, F (j+1) = -diagonal G H j)
    (hg : ∀ j < n+1, ∀ v,
      Graph m ε (B j v) (z⁻¹ • (row ε F G H j v + B j v) - B j v)) :
    ‖z⁻¹ • ((1:Op)+poly ε B (n+1)) - cauchy J z‖ ≤
      |z.im|⁻¹ * (|z.im|⁻¹ * (‖J‖ *
        ‖(ε^(n+1)) • (diagonal G H n + ε • H n)‖)) := by
  have hn : z ≠ 0 := fun h => hz (by rw [h,Complex.zero_im])
  have he := sum_graph B (row ε F G H) (n+1) hj hn hg
  rw [two_diagonals ε F G H n h₀ ht] at he
  exact cauchy_error_bound hs hz he

#print axioms two_diagonals
#print axioms cauchy_mul
#print axioms inverse_remainder
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Construct one finite coefficient table for all differentiated
symbols in an expansion. The only choice here is an enumeration of
the exact scalar-coordinate formulas. No uniform norm is assumed. -/
noncomputable section
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

def direction (r : Coord) : Pair :=
  if r.1 then (axis r.2,0) else (0,axis r.2)

theorem coordinates (v : Pair) :
    v = ∑ r : Coord, readCoord v r • direction r := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,Fin.sum_univ_two]
  apply Prod.ext
  · simpa [direction,readCoord] using basis_plane v.1
  simpa [direction,readCoord] using basis_plane v.2

theorem contract {k : ℕ} (u : Symbol) (z : Pair) (v : Fin k → Pair) :
    iteratedFDeriv ℝ k u z v = ∑ t : Fin k → Coord,
      iteratedFDeriv ℝ k u z (fun r => direction (t r)) *
        ((∏ r, readCoord (v r) (t r) : ℝ) : ℂ) := by
  let g := fun (r : Fin k) (a : Coord) => readCoord (v r) a • direction a
  let A := (iteratedFDeriv ℝ k u z).toMultilinearMap
  have hv : v = fun r => ∑ a, g r a := funext (fun r => coordinates (v r))
  change A v = _
  conv_lhs => rw [hv]
  rw [A.map_sum g]
  refine Finset.sum_congr rfl ?_
  intro t _
  change A (fun r => readCoord (v r) (t r) • direction (t r)) = _
  rw [A.map_smul_univ (fun r => readCoord (v r) (t r)) (fun r => direction (t r)),
    Complex.real_smul,mul_comm]
  rfl

abbrev Sample := (Plane → ℝ) × (Pair → ℝ) × (Pair → ℝ)
abbrev Expr := Sample → Symbol

def admissible (x : Sample) : Prop :=
  ContDiff ℝ ∞ x.1 ∧ (∀ t, 0 < x.1 t) ∧ ContDiff ℝ ∞ x.2.1 ∧ ContDiff ℝ ∞ x.2.2

def weight (x : Sample) (z : Pair) (d : List Entry) : ℂ :=
  ((List.prod (d.map (factor x.1 x.2.1 x.2.2 z)) : ℝ) : ℂ)

def base (x : Sample) (z : Pair) := chart (x.1 z.1) z.2

def linearCombination (w : Word) (j a b : ℕ) (u : Expr) : Prop :=
  ∃ n : ℕ, ∃ g : Fin n → Chart → ℂ, ∃ d : Fin n → List Entry,
   (∀ l, Term w j a b ((d l).map Prod.fst)) ∧
   (∀ c C : ℝ, 0 < c → ∀ l, ContinuousOn (g l) (box c C)) ∧
   ∀ x, admissible x → ∀ z, u x z = ∑ l, g l (base x z) * weight x z (d l)

def spatial {k : ℕ} (t : Fin k → Coord) : ℕ :=
  (Finset.univ.filter fun i => (t i).1 = true).card

def partialAt {k : ℕ} (t : Fin k → Coord) (u : Expr) : Expr :=
  fun x z => iteratedFDeriv ℝ k (u x) z (fun i => direction (t i))

/-- The numerical table length is the total number of scalar terms
over all orders and coordinate choices. -/
theorem assemble_table {L N : ℕ} {w : Word} (u : ℕ → Expr)
    (h : ∀ i : Fin L, ∀ k : Fin (N+1), ∀ t : Fin k.val → Coord,
      linearCombination w (i.val+2) (spatial t) (k.val-spatial t) (partialAt t (u i.val))) :
    ∃ M : ℕ, ∃ g : Chart → Fin M → ℂ,
      (∀ c C : ℝ, 0 < c → ContinuousOn g (box c C)) ∧
      ∀ x, admissible x → ∀ i < L, ∀ k ≤ N, ∀ z,
        Identity g w x.1 x.2.1 x.2.2 z (i+2) k (u i x) := by
  classical
  unfold linearCombination at h
  choose n f d hd hf he using h
  let I := fun (i : Fin L) (k : Fin (N+1)) =>
    Σ t : Fin k.val → Coord, Fin (n i k t)
  let A := Σ i : Fin L, Σ k : Fin (N+1), I i k
  let F : A → Chart → ℂ := fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2
  let e := Fintype.equivFin A
  refine ⟨Fintype.card A,fun y l => F (e.symm l) y,?_,?_⟩
  · intro c C hc
    apply continuousOn_pi.2
    intro l
    exact hf _ _ _ c C hc _
  intro x hx i hi k hk z
  let a : Fin L := ⟨i,hi⟩
  let b : Fin (N+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  let ι : I a b → A := fun p => ⟨a,b,p⟩
  have hι : Function.Injective ι := by
    intro p q hpq
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hpq).2)).2
  let r := (Fintype.equivFin (I a b)).symm
  refine ⟨Fintype.card (I a b),Fintype.card_le_of_injective ι hι,
    fun l => e (ι (r l)), fun l => d a b (r l).1 (r l).2, fun l => (r l).1,?_,?_⟩
  · intro l
    let t := (r l).1
    have ht : spatial t ≤ k := by
      simpa [b,spatial] using (Finset.card_le_univ (Finset.univ.filter fun i => (t i).1 = true))
    exact ⟨spatial t,k-spatial t,Nat.add_sub_of_le ht,hd a b t (r l).2⟩
  intro v
  let S := fun p : I a b =>
    f a b p.1 p.2 (base x z) * weight x z (d a b p.1 p.2) *
      ((∏ j, readCoord (v j) (p.1 j) : ℝ) : ℂ)
  simp only [Equiv.symm_apply_apply]
  change iteratedFDeriv ℝ k (u i x) z v = ∑ l, S (r l)
  rw [Equiv.sum_comp r S,contract,Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro t _
  have hp := he a b t x hx z
  change partialAt t (u i) x z * _ = _
  rw [hp,Finset.sum_mul]

#print axioms contract
#print axioms assemble_table
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Exact finite linear combinations of chart coefficients and jets,
with the two separately counted derivative types. -/
noncomputable section
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

variable {w v : Word} {j i a b c d p k r : ℕ} {u f g : Expr}

theorem linearCombination.of_finite {ι : Type} [Fintype ι]
    (l : ι → Chart → ℂ) (e : ι → List Entry)
    (ht : ∀ s, Term w j a b ((e s).map Prod.fst))
    (hc : ∀ c C : ℝ, 0 < c → ∀ s, ContinuousOn (l s) (box c C))
    (he : ∀ x, admissible x → ∀ z, u x z = ∑ s, l s (base x z) * weight x z (e s)) :
    linearCombination w j a b u := by
  let h := (Fintype.equivFin ι).symm
  refine ⟨_,l ∘ h,e ∘ h,fun s => ht (h s),fun c C hp s => hc c C hp (h s),?_⟩
  intro x hx z
  rw [he x hx z]
  exact (Equiv.sum_comp h (fun s => l s (base x z) * weight x z (e s))).symm

theorem linearCombination.congr (h : linearCombination w j a b f)
    (he : ∀ x, admissible x → ∀ z, f x z = g x z) :
    linearCombination w j a b g := by
  obtain ⟨n,l,e,ht,hc,hs⟩ := h
  exact ⟨n,l,e,ht,hc,fun x hx z => (he x hx z).symm.trans (hs x hx z)⟩

theorem linearCombination.add (hf : linearCombination w j a b f)
    (hg : linearCombination w j a b g) :
    linearCombination w j a b (f+g) := by
  obtain ⟨n,l,e,ht,hc,hs⟩ := hf
  obtain ⟨m,L,E,hT,hC,hS⟩ := hg
  refine linearCombination.of_finite (Sum.elim l L) (Sum.elim e E) ?_ ?_ ?_
  · rintro (s|s)
    · exact ht s
    exact hT s
  · rintro c C hp (s|s)
    · exact hc c C hp s
    exact hC c C hp s
  intro x hx z
  simp only [Pi.add_apply,hs x hx,hS x hx,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem linearCombination.smul (hf : linearCombination w j a b f) (q : ℂ) :
    linearCombination w j a b (q • f) := by
  obtain ⟨n,l,e,ht,hc,hs⟩ := hf
  refine ⟨n,fun s y => q*l s y,e,ht,
    fun c C hp s => continuousOn_const.mul (hc c C hp s),?_⟩
  intro x hx z
  simp only [Pi.smul_apply,smul_eq_mul,hs x hx,Finset.mul_sum,mul_assoc]

theorem linearCombination.compose (hf : linearCombination w i a (b+r) f)
    (hg : linearCombination v j (c+r) d g) :
    linearCombination (.mul w v) (i+j+r) (a+c) (b+d) (f*g) := by
  obtain ⟨n,l,e,ht,hc,hs⟩ := hf
  obtain ⟨m,L,E,hT,hC,hS⟩ := hg
  refine linearCombination.of_finite (ι:=Fin n × Fin m) (fun s y => l s.1 y * L s.2 y)
    (fun s => e s.1 ++ E s.2) ?_ ?_ ?_
  · intro s
    rw [List.map_append]
    exact .compose (ht s.1) (hT s.2)
  · exact fun c C hp s => (hc c C hp s.1).mul (hC c C hp s.2)
  intro x hx z
  change f x z * g x z = _
  rw [hs x hx z,hS x hx z,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [weight,List.map_append,List.prod_append,Complex.ofReal_mul]
  ring

def dxSlots (e : Coord) : ℕ := if e.1 then 1 else 0
def dpSlots (e : Coord) : ℕ := 1 - dxSlots e

theorem spatial_snoc (t : Fin k → Coord) (e : Coord) :
    spatial (Fin.snoc t e : Fin (k+1) → Coord) = spatial t + dxSlots e := by
  simp only [spatial,Finset.card_filter,Fin.sum_univ_castSucc,
    Fin.snoc_castSucc,Fin.snoc_last,dxSlots]

theorem spatial_le (t : Fin k → Coord) : spatial t ≤ k := by
  simpa [spatial] using Finset.card_le_univ (Finset.univ.filter fun i => (t i).1 = true)

theorem momentum_snoc (t : Fin k → Coord) (e : Coord) :
    k+1-spatial (Fin.snoc t e : Fin (k+1) → Coord) = k-spatial t + dpSlots e := by
  have := spatial_le t
  rw [spatial_snoc,dpSlots]
  unfold dxSlots
  split <;> omega

def diff (e : Coord) (f : Expr) : Expr := fun x z =>
  fderiv ℝ (f x) z (direction e)

theorem partial_snoc (t : Fin k → Coord) (e : Coord) {x : Sample}
    (hf : ContDiff ℝ ∞ (f x)) :
    partialAt (Fin.snoc t e : Fin (k+1) → Coord) f x = partialAt t (diff e f) x := by
  funext z
  have hh : ContDiff ℝ ∞ (fderiv ℝ (f x)) := hf.fderiv_right (by simp)
  unfold partialAt diff
  rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_clm_apply_const_apply (contDiff_infty.mp hh k) (i:=k) le_rfl]
  rw [show Fin.init (fun i => direction ((Fin.snoc t e : Fin (k+1) → Coord) i)) =
        fun i => direction (t i) by funext i; simp [Fin.init]]
  simp

def smoothOnSamples (f : Expr) := ∀ x, admissible x → ContDiff ℝ ∞ (f x)

theorem smoothOnSamples.diff (hf : smoothOnSamples f) (e : Coord) :
    smoothOnSamples (diff e f) := by
  intro x hx
  have hd : ContDiff ℝ ∞ (fderiv ℝ (f x)) := (hf x hx).fderiv_right (by simp)
  exact hd.clm_apply contDiff_const

theorem smoothOnSamples.mul (hf : smoothOnSamples f) (hg : smoothOnSamples g) :
    smoothOnSamples (f*g) := fun x hx => (hf x hx).mul (hg x hx)

theorem partial_add (t : Fin k → Coord) {x : Sample}
    (hf : ContDiff ℝ ∞ (f x)) (hg : ContDiff ℝ ∞ (g x)) :
    partialAt t (f+g) x = partialAt t f x + partialAt t g x := by
  funext z
  unfold partialAt
  have h₁ := contDiff_infty.mp hf k
  have h₂ := contDiff_infty.mp hg k
  rw [Pi.add_apply,iteratedFDeriv_add h₁ h₂]
  rfl

def jets (w : Word) (j a b : ℕ) (u : Expr) : Prop :=
  smoothOnSamples u ∧ ∀ k : ℕ, ∀ t : Fin k → Coord,
    linearCombination w j (a+spatial t) (b+(k-spatial t)) (partialAt t u)

theorem jets.diff (h : jets w j a b f) (e : Coord) :
    jets w j (a+dxSlots e) (b+dpSlots e) (diff e f) := by
  refine ⟨h.1.diff e,?_⟩
  intro k t
  have he := h.2 (k+1) (Fin.snoc t e)
  rw [momentum_snoc,spatial_snoc,← Nat.add_assoc,← Nat.add_assoc,
    Nat.add_right_comm a (spatial t),Nat.add_right_comm b (k-spatial t)] at he
  exact he.congr (fun x hx z => congrFun (partial_snoc t e (h.1 x hx)) z)

theorem jets.add (hf : jets w j a b f) (hg : jets w j a b g) :
    jets w j a b (f+g) := by
  refine ⟨fun x hx => (hf.1 x hx).add (hg.1 x hx),?_⟩
  intro k t
  apply ((hf.2 k t).add (hg.2 k t)).congr
  intro x hx z
  exact congrFun (partial_add t (hf.1 x hx) (hg.1 x hx)).symm z

theorem jets.smul (hf : jets w j a b f) (q : ℂ) : jets w j a b (q • f) := by
  refine ⟨fun x hx => (hf.1 x hx).const_smul q,?_⟩
  intro k t
  apply ((hf.2 k t).smul q).congr
  intro x hx z
  unfold partialAt
  have h₀ := contDiff_infty.mp (hf.1 x hx) k
  rw [Pi.smul_apply q f,iteratedFDeriv_const_smul_apply (h₀.contDiffAt (x:=z))]
  rfl

theorem differentiate_product (e : Coord) {x : Sample}
    (hf : ContDiff ℝ ∞ (f x)) (hg : ContDiff ℝ ∞ (g x)) :
    diff e (f*g) x = (diff e f * g + f * diff e g) x := by
  funext z
  simp only [diff,Pi.mul_apply,Pi.add_apply]
  rw [fderiv_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem jets.compose (hf : jets w i a (b+r) f) (hg : jets v j (c+r) d g) :
    jets (.mul w v) (i+j+r) (a+c) (b+d) (f*g) := by
  refine ⟨hf.1.mul hg.1,?_⟩
  intro k
  induction k generalizing f g a b c d with
  | zero =>
    intro t
    have he := hf.2 0 t
    have hp := hg.2 0 t
    simp only [spatial,Finset.univ_eq_empty,Finset.filter_empty,Finset.card_empty,
      Nat.sub_zero,Nat.add_zero] at he hp ⊢
    exact he.compose hp
  | succ k ih =>
    intro t
    let e := t (Fin.last k)
    let s := Fin.init t
    have ht : t = (Fin.snoc s e : Fin (k+1) → Coord) := (Fin.snoc_init_self t).symm
    have h₁ := hf.diff e
    have h₂ := hg.diff e
    rw [Nat.add_right_comm b r] at h₁
    rw [Nat.add_right_comm c r] at h₂
    have ha := ih h₁ hg s
    have hb := ih hf h₂ s
    rw [ht,momentum_snoc,spatial_snoc]
    rw [show a+dxSlots e+c+spatial s = a+c+(spatial s+dxSlots e) by omega,
        show b+dpSlots e+d+(k-spatial s) = b+d+(k-spatial s+dpSlots e) by omega] at ha
    rw [show a+(c+dxSlots e)+spatial s = a+c+(spatial s+dxSlots e) by omega,
        show b+(d+dpSlots e)+(k-spatial s) = b+d+(k-spatial s+dpSlots e) by omega] at hb
    apply (ha.add hb).congr
    intro x hx z
    have h₃ := (hf.1.diff e).mul hg.1 x hx
    have h₄ := hf.1.mul (hg.1.diff e) x hx
    rw [partial_snoc s e (hf.1.mul hg.1 x hx)]
    change (partialAt s (LocalDegree.diff e f * g) x + partialAt s (f * LocalDegree.diff e g) x) z = _
    rw [← partial_add s h₃ h₄]
    unfold partialAt
    rw [differentiate_product e (hf.1 x hx) (hg.1 x hx)]

#print axioms jets.compose
#print axioms jets.diff
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Explicit left composition and adjoint coefficients on the actual
test functions. Summing over ordered two-dimensional coordinate choices
and dividing by r! gives the ordinary multi-index weights 1/α!. -/
noncomputable section
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

variable {w v : Word} {j i a b c d p k r : ℕ} {u f g : Expr}

theorem jets.zero : jets w j a b 0 := by
  refine ⟨fun x hx => contDiff_const,?_⟩
  intro n t
  refine ⟨0,fun _ _ => 0, fun _ => [],fun l => Fin.elim0 l,
    fun _ _ _ _ => continuousOn_const,?_⟩
  intro x hx z
  simp [partialAt,iteratedFDeriv_zero]

theorem jets.sum {ι : Type} (s : Finset ι) (g : ι → Expr)
    (h : ∀ l ∈ s, jets w j a b (g l)) : jets w j a b (∑ l ∈ s, g l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (jets.zero (w:=w) (j:=j) (a:=a) (b:=b))
  | @insert l s hl ih =>
    rw [Finset.sum_insert hl]
    exact (h l (by simp)).add (ih fun l' h' => h l' (Finset.mem_insert_of_mem h'))

def testFunction (side : Bool) (x : Sample) := if side then x.2.2 else x.2.1
def testSymbol (side : Bool) : Expr := fun x => Complex.ofRealCLM ∘ testFunction side x

theorem test_smooth (side : Bool) {x : Sample} (hx : admissible x) :
    ContDiff ℝ ∞ (testFunction side x) := by
  unfold testFunction
  split
  · exact hx.2.2.2
  exact hx.2.2.1

theorem test_jets (side adj : Bool) : jets (.input side adj) 0 0 0 (testSymbol side) := by
  refine ⟨fun x hx => Complex.ofRealCLM.contDiff.comp (test_smooth side hx),?_⟩
  intro n t
  let s : Slots := ⟨n, Finset.univ.filter (fun i => (t i).1 = true),fun i => (t i).2⟩
  let e : Entry := (.input side s,fun _ => 0)
  have h₁ : s.spatial.card = spatial t := rfl
  have h₂ : s.n = n := rfl
  have h₃ := spatial_le t
  have he : s.axis = fun i => direction (t i) := by
    funext i
    simp [Slots.axis,s,direction,axis]
  refine ⟨1,fun _ _ => 1,fun _ => [e],?_,fun _ _ _ _ => continuousOn_const,?_⟩
  · intro l
    exact .input side adj s (fun _ => rfl) (by omega) (by omega)
  intro x hx z
  unfold partialAt testSymbol
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left
    (contDiff_infty.mp (test_smooth side hx) n).contDiffAt (i:=n) le_rfl]
  simp only [Fin.sum_univ_one,one_mul,weight,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,e,factor,he]
  rfl

theorem Term.adjoint {side : Bool} {l : List Leaf}
    (h : Term (.input side true) 0 (j+a) (j+b) l) :
    Term (.input side true) j a b l := by
  cases h with
  | input _ _ s ht hs hn => exact .input _ _ s (by simp) (by omega) (by omega)

theorem jets.adjoint {side : Bool} (h : jets (.input side true) 0 j j f) :
    jets (.input side true) j 0 0 f := by
  refine ⟨h.1,?_⟩
  intro n t
  obtain ⟨m,C,l,ht,hc,he⟩ := h.2 n t
  rw [Nat.zero_add,Nat.zero_add]
  exact ⟨m,C,l,fun i => (ht i).adjoint,hc,he⟩

def axes (x : Bool) : List (Fin 2) → Expr → Expr
  | [], f => f
  | l::s, f => diff (x,l) (axes x s f)

theorem jets.axes_x (h : jets w j a b f) (s : List (Fin 2)) :
    jets w j (a+s.length) b (axes true s f) := by
  induction s with
  | nil => exact h
  | cons l s ih =>
    simpa [axes,dxSlots,dpSlots,Nat.add_assoc] using ih.diff (true,l)

theorem jets.axes_p (h : jets w j a b f) (s : List (Fin 2)) :
    jets w j a (b+s.length) (axes false s f) := by
  induction s with
  | nil => exact h
  | cons l s ih =>
    simpa [axes,dxSlots,dpSlots,Nat.add_assoc] using ih.diff (false,l)

def scale (r : ℕ) : ℂ := (-Complex.I)^r / (Nat.factorial r : ℂ)

def adjointCoefficient (side : Bool) (r : ℕ) : Expr :=
  scale r • ∑ t : Fin r → Fin 2,
    axes true (List.ofFn t) (axes false (List.ofFn t) (testSymbol side))

theorem adjoint_jets (side : Bool) (r : ℕ) :
    jets (.input side true) r 0 0 (adjointCoefficient side r) := by
  apply jets.smul
  apply jets.sum
  intro t _
  apply jets.adjoint
  simpa only [List.length_ofFn,Nat.zero_add] using
    (((test_jets side true).axes_p (List.ofFn t)).axes_x (List.ofFn t))

def productCoefficient (r : ℕ) (f g : Expr) : Expr :=
  scale r • ∑ t : Fin r → Fin 2,
    axes false (List.ofFn t) f * axes true (List.ofFn t) g

theorem product_jets (hf : jets w i 0 0 f) (hg : jets v j 0 0 g) (r : ℕ) :
    jets (.mul w v) (i+j+r) 0 0 (productCoefficient r f g) := by
  apply jets.smul
  apply jets.sum
  intro t _
  have h₁ := hf.axes_p (List.ofFn t)
  have h₂ := hg.axes_x (List.ofFn t)
  rw [List.length_ofFn] at h₁ h₂
  exact jets.compose (r:=r) (a:=0) (b:=0) (c:=0) (d:=0) h₁ h₂

def coefficients (s : ℕ → Expr) : Word → ℕ → Expr
  | .spectral, j => s j
  | .input side true, j => adjointCoefficient side j
  | .input side false, j => if j = 0 then testSymbol side else 0
  | .mul w v, j =>
    ∑ i ∈ Finset.range (j+1), ∑ l ∈ Finset.range (j-i+1),
      productCoefficient (j-i-l) (coefficients s w i) (coefficients s v l)

theorem coefficients_jets (s : ℕ → Expr) (hs : ∀ i, jets .spectral i 0 0 (s i))
    (w : Word) (j : ℕ) : jets w j 0 0 (coefficients s w j) := by
  induction w generalizing j with
  | spectral => exact hs j
  | input side adj =>
    cases adj
    · rw [coefficients]
      split
      · subst j
        exact test_jets side false
      exact jets.zero
    exact adjoint_jets side j
  | mul w v hw hv =>
    rw [coefficients]
    apply jets.sum
    intro i hi
    apply jets.sum
    intro l hl
    rw [Finset.mem_range] at hi hl
    have h := product_jets (hw i) (hv l) (j-i-l)
    rw [show i+l+(j-i-l) = j by omega] at h
    exact h

theorem coefficients_table (s : ℕ → Expr) (hs : ∀ i, jets .spectral i 0 0 (s i))
    (w : Word) (L N : ℕ) :
    ∃ M : ℕ, ∃ g : Chart → Fin M → ℂ,
      (∀ c C : ℝ, 0 < c → ContinuousOn g (box c C)) ∧
      ∀ x, admissible x → ∀ i < L, ∀ k ≤ N, ∀ z,
        Identity g w x.1 x.2.1 x.2.2 z (i+2) k (coefficients s w (i+2) x) := by
  apply assemble_table (fun i => coefficients s w (i+2))
  intro i k t
  simpa only [Nat.zero_add] using (coefficients_jets s hs w (i.val+2)).2 k.val t

#print axioms test_jets
#print axioms coefficients_table
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end




/-! Uniformity on the full medium family follows from the coordinate
calculus, including words with no test factor. These estimates concern
only the local coefficients. -/
noncomputable section
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

def controlled (c C B : ℝ) (j : ℕ) (x : Sample) :=
  admissible x ∧ Coefficient c C B j x.1 ∧ FixedJets j B x.2.1 ∧ FixedJets j B x.2.2

variable {w : Word} {f : Expr} {j k a b N : ℕ} {c C B : ℝ} {x : Sample}

theorem controlled.leaf_bound (hx : controlled c C B j x)
    (z : Pair) (l : Leaf) (hl : l.count ≤ j) :
    ordinary x.1 x.2.1 x.2.2 z l ≤ max C B := by
  rcases hx with ⟨h,hm,h₁,h₂⟩
  cases l with
  | field n =>
    cases n with
    | zero =>
      have hp := h.2.1 z.1
      rw [ordinary,norm_iteratedFDeriv_zero,Real.norm_of_nonneg hp.le]
      exact (hm.values _).2.trans (le_max_left _ _)
    | succ n =>
      exact (hm.jets (n+1) (by omega) hl z.1).trans (le_max_right _ _)
  | input side s =>
    let q := if side then x.2.2 else x.2.1
    have hq : FixedJets j B q := by unfold q; split <;> assumption
    have haxis (i : Fin s.n) : ‖s.axis i‖ = 1 := by
      unfold Slots.axis
      split <;> simp [Prod.norm_def,PiLp.norm_single]
    have hh := (iteratedFDeriv ℝ s.n q z).le_opNorm s.axis
    simp only [haxis,Finset.prod_const_one,mul_one] at hh
    exact hh.trans ((hq _ hl z).trans (le_max_right _ _))

theorem controlled.weight_bound (hx : controlled c C B j x) (hB : 0 < B)
    (z : Pair) (d : List Entry) (hd : ∀ e ∈ d, e.1.count ≤ j) :
    ‖weight x z d‖ ≤ (max C B)^d.length := by
  induction d with
  | nil => simp [weight]
  | cons e d ih =>
    have hv := (factor_le (m:=x.1) (a:=x.2.1) (b:=x.2.2) (z:=z) e).trans
      (hx.leaf_bound z _ (hd e (by simp)))
    have he : weight x z (e::d) = (factor x.1 x.2.1 x.2.2 z e : ℂ) * weight x z d := by
      simp only [weight,List.map_cons,List.prod_cons,Complex.ofReal_mul]
    rw [he,norm_mul,Complex.norm_real,List.length_cons,pow_succ']
    exact mul_le_mul hv (ih fun u hu => hd _ (List.mem_cons_of_mem _ hu))
      (norm_nonneg _) (hB.le.trans (le_max_right _ _))

theorem linearCombination.uniform (h : linearCombination w k a b f)
    (hj : 2*k+a+b ≤ j) (hc : 0 < c) (hB : 0 < B) (C : ℝ) :
    ∃ D : ℝ, ∀ x, controlled c C B j x → ∀ z, ‖f x z‖ ≤ D := by
  obtain ⟨n,g,d,ht,hg,he⟩ := h
  obtain ⟨E,hE,hg'⟩ := coefficient_bound (fun y l => g l y)
    (continuousOn_pi.2 (hg c C hc))
  refine ⟨∑ l, E * (max C B)^(d l).length,?_⟩
  intro x hx z
  rw [he x hx.1 z]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum ?_
  intro l _
  rw [norm_mul]
  exact mul_le_mul (hg' _ (hx.2.1.values _) _ l)
    (hx.weight_bound hB z _ (fun e hu =>
      ((ht l).derivative_order (List.mem_map_of_mem hu)).trans hj))
    (norm_nonneg _) hE

theorem jets.uniform_order (hf : jets w k 0 0 f) (hj : 2*k+N ≤ j)
    (hc : 0 < c) (hB : 0 < B) (C : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ x, controlled c C B j x → ∀ z,
      ‖iteratedFDeriv ℝ N (f x) z‖ ≤ D := by
  have h (t : Fin N → Coord) :
      ∃ D : ℝ, ∀ x, controlled c C B j x → ∀ z, ‖partialAt t f x z‖ ≤ D :=
    (hf.2 N t).uniform (by have := spatial_le t; omega) hc hB C
  choose A hA using h
  refine ⟨∑ t, |A t|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro x hx z
  apply ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  intro v
  rw [contract,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro t _
  rw [norm_mul,Complex.norm_real,norm_prod]
  exact mul_le_mul ((hA t x hx z).trans (le_abs_self _))
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => readCoord_le _ _))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (abs_nonneg _)

theorem jets.uniform (hf : jets w k 0 0 f) (hj : 2*k+N ≤ j)
    (hc : 0 < c) (hB : 0 < B) (C : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ x, controlled c C B j x → Seminorm N D (f x) := by
  have h (n : Fin (N+1)) :
      ∃ D ≥ (0:ℝ), ∀ x, controlled c C B j x → ∀ z,
        ‖iteratedFDeriv ℝ n.val (f x) z‖ ≤ D :=
    hf.uniform_order (by omega) hc hB C
  choose A hA he using h
  refine ⟨∑ n, A n, Finset.sum_nonneg (fun n _ => hA n),?_⟩
  intro x hx
  refine ⟨hf.1 x hx.1,?_⟩
  intro n hn z
  exact (he ⟨n,by omega⟩ x hx z).trans
    (Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ _))

#print axioms jets.uniform
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Collect the ordered Taylor products with no extension of a
per-pair remainder to a higher power. Indices i+j beyond the truncation
are covered by the order-zero bound, with no division by ε. -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

private theorem triangle_support (N n : ℕ) (h : n < N) (F : ℕ → ℕ → Op) :
    (∑ i ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n-i+1), F i l) =
      ∑ i ∈ Finset.range N, ∑ l ∈ Finset.range N, if i+l ≤ n then F i l else 0 := by
  calc
    _ = ∑ i ∈ Finset.range (n+1), ∑ l ∈ Finset.range N,
        if i+l ≤ n then F i l else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.mem_range] at hi
      calc
        _ = ∑ l ∈ Finset.range (n-i+1), if i+l ≤ n then F i l else 0 := by
          refine Finset.sum_congr rfl ?_
          intro l hl
          rw [Finset.mem_range] at hl
          rw [if_pos (by omega)]
        _ = _ := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro l _ hl
          rw [Finset.mem_range] at hl
          rw [if_neg (by omega)]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      rw [Finset.mem_range] at hi
      exact Finset.sum_eq_zero fun l _ => if_neg (by omega)

theorem triple_sum (N n : ℕ) (h : n ≤ N) (F : ℕ → ℕ → ℕ → Op) :
    (∑ i ∈ Finset.range N, ∑ l ∈ Finset.range N,
       ∑ r ∈ Finset.range (n-i-l), F i l r) =
    ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+1),
       ∑ l ∈ Finset.range (k-i+1), F i l (k-i-l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (n:=n),← ih (by omega),
      triangle_support N n (by omega) (fun i l => F i l (n-i-l)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro l _
    by_cases hl : i+l ≤ n
    · rw [if_pos hl,show n+1-i-l = n-i-l+1 by omega,Finset.sum_range_succ]
    rw [if_neg hl,show n+1-i-l = 0 by omega,show n-i-l = 0 by omega,add_zero]

def collect (C : ℕ → ℕ → ℕ → Op) (k : ℕ) : Op :=
  ∑ i ∈ Finset.range (k+1), ∑ l ∈ Finset.range (k-i+1), C i l (k-i-l)

theorem poly_collect (ε : ℝ) (C : ℕ → ℕ → ℕ → Op) (n : ℕ) :
    poly ε (collect C) n =
    ∑ i ∈ Finset.range n, ∑ l ∈ Finset.range n, (ε^(i+l)) • poly ε (C i l) (n-i-l) := by
  let F := fun i l r => (ε^(i+l+r)) • C i l r
  symm
  calc
    _ = ∑ i ∈ Finset.range n, ∑ l ∈ Finset.range n,
        ∑ r ∈ Finset.range (n-i-l), F i l r := by
      simp only [poly,Finset.smul_sum,smul_smul,F,pow_add]
    _ = _ := by
      rw [triple_sum n n le_rfl]
      unfold poly collect
      simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      refine Finset.sum_congr rfl ?_
      intro i hi
      refine Finset.sum_congr rfl ?_
      intro l hl
      rw [Finset.mem_range] at hi hl
      unfold F
      rw [show i+l+(k-i-l) = k by omega]

theorem poly_difference (ε : ℝ) (A B : ℕ → Op) (C : ℕ → ℕ → ℕ → Op) (n : ℕ) :
    poly ε A n * poly ε B n - poly ε (collect C) n =
    ∑ i ∈ Finset.range n, ∑ l ∈ Finset.range n,
      (ε^(i+l)) • (A i*B l-poly ε (C i l) (n-i-l)) := by
  rw [poly_collect,poly,poly,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,smul_sub]

theorem poly_product_bound {ε K : ℝ} (he : ε ∈ Set.Icc (0:ℝ) 1) (hK : 0 ≤ K)
    (A B : ℕ → Op) (C : ℕ → ℕ → ℕ → Op) (n : ℕ)
    (h : ∀ i < n, ∀ l < n,
      ‖A i*B l - poly ε (C i l) (n-i-l)‖ ≤ K*ε^(n-i-l)) :
    ‖poly ε A n * poly ε B n - poly ε (collect C) n‖ ≤
      (n:ℝ)^2*K*ε^n := by
  rw [poly_difference]
  have hn : 0 ≤ ε := he.1
  calc
    _ ≤ ∑ _i ∈ Finset.range n, ∑ _l ∈ Finset.range n, K*ε^n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro i hi
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro l hl
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hn _)]
      calc
        _ ≤ ε^(i+l)*(K*ε^(n-i-l)) :=
          mul_le_mul_of_nonneg_left (h i (Finset.mem_range.mp hi) l (Finset.mem_range.mp hl))
            (pow_nonneg hn _)
        _ = K*ε^(i+l+(n-i-l)) := by rw [pow_add ε (i+l)]; ring
        _ ≤ K*ε^n := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hn he.2 (by omega)) hK
    _ = _ := by simp; ring

theorem ordered_product_error {ε K M P R S : ℝ} (he : ε ∈ Set.Icc (0:ℝ) 1)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (X Y : Op) (A B : ℕ → Op) (C : ℕ → ℕ → ℕ → Op) (n : ℕ)
    (hX : ‖X-poly ε A n‖ ≤ R*ε^n) (hY : ‖Y-poly ε B n‖ ≤ S*ε^n)
    (h₁ : ‖poly ε A n‖ ≤ M) (h₂ : ‖Y‖ ≤ P)
    (h : ∀ i < n, ∀ l < n,
      ‖A i*B l-poly ε (C i l) (n-i-l)‖ ≤ K*ε^(n-i-l)) :
    ‖X*Y-poly ε (collect C) n‖ ≤ (R*P+M*S+(n:ℝ)^2*K)*ε^n := by
  have h₃ := poly_product_bound he hK A B C n h
  have hu : X*Y-poly ε (collect C) n = (X-poly ε A n)*Y + poly ε A n*(Y-poly ε B n)
      + (poly ε A n*poly ε B n-poly ε (collect C) n) := by
    rw [sub_mul,mul_sub]
    abel
  rw [hu]
  refine (norm_add_le _ _).trans ?_
  apply le_trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hX h₂ (norm_nonneg _) ((norm_nonneg _).trans hX)))
    ((norm_mul_le _ _).trans (mul_le_mul h₁ hY (norm_nonneg _) hM)))) h₃)
  exact le_of_eq (by ring)

#print axioms triple_sum
#print axioms ordered_product_error
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Match the compact complex left action to the actual physical
Fourier convention, including the sign of the first correction. -/
noncomputable section
open Set MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open Helmholtz.P1S4Mode Helmholtz.P1S4Test
open scoped ContDiff Real
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

variable {ε : ℝ} {Q : Quantizer} {a : Symbol}

theorem complex_fourier (hε : 0 < ε)
    (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) :
    FourierActs a ε (leftComplex ε a) := by
  let u := Complex.reCLM ∘ a
  let v := Complex.imCLM ∘ a
  obtain ⟨R,hu⟩ := compact_part Complex.reCLM ha hk
  obtain ⟨S,hv⟩ := compact_part Complex.imCLM ha hk
  intro f
  filter_upwards [hu.eval hε f,hv.eval hε f,Lp.coeFn_add (action ε u f)
    (Complex.I • action ε v f),Lp.coeFn_smul Complex.I (action ε v f)] with x hx hy he hi
  have h : (fun ξ : Plane => mode x ξ * a (x,(2*π*ε) • ξ) * (𝓕 f : State) ξ) =
      P1S4Test.integrand ε u f x + Complex.I • P1S4Test.integrand ε v f x := by
    funext ξ
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,P1S4Test.integrand,u,v,
      Function.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply]
    let z := a (x,(2*π*ε) • ξ)
    have hz : (z.re:ℂ) + Complex.I * (z.im:ℂ) = z := by
      rw [mul_comm,Complex.re_add_im]
    change mode x ξ * z * _ = mode x ξ * (z.re:ℂ) * _ +
      Complex.I * (mode x ξ * (z.im:ℂ) * _)
    linear_combination -mode x ξ * ((𝓕 f : State) ξ) * hz
  dsimp only
  rw [h]
  have hp := hy.1.smul Complex.I
  refine ⟨hx.1.add hp,?_⟩
  change (action ε u f + Complex.I • action ε v f) x = _
  rw [he,Pi.add_apply,hi,Pi.smul_apply,hx.2,hy.2,integral_add' hx.1 hp]
  simp only [Pi.smul_apply,integral_smul]

theorem left_identification (hQ : Left Q) (hε : 0 < ε)
    (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) :
    Q ε a = leftComplex ε a :=
  hQ.fourier ε hε _ _ ha hk (complex_fourier hε ha hk)

theorem real_left (hε : 0 < ε) (f : Pair → ℝ) :
    leftComplex ε (realSymbol f) = action ε f := by
  have hr : (fun z => ((f z:ℂ)).re) = f := rfl
  have hi : (fun z => ((f z:ℂ)).im) = (0 : Pair → ℝ) := rfl
  unfold leftComplex realSymbol
  rw [hr,hi,action_zero hε,smul_zero,add_zero]

theorem imaginary_left (hε : 0 < ε) (f : Pair → ℝ)
    (he : ∀ z, a z = -Complex.I * (f z:ℂ))
    (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) :
    leftComplex ε a = -Complex.I • action ε f := by
  have hr : (fun z => (a z).re) = (0 : Pair → ℝ) := by
    funext z
    simp [he]
  have hi : (fun z => (a z).im) = -f := by
    funext z
    simp [he]
  obtain ⟨R,hf⟩ := compact_part (-Complex.imCLM) ha hk
  have hf' : Limited R f := by
    have heq : (-Complex.imCLM) ∘ a = f := by
      funext z
      simp [he]
    rwa [heq] at hf
  have hn : action ε (-f) = -action ε f := by
    simpa only [zero_sub,action_zero hε] using action_sub hε (Limited.zero R) hf'
  rw [leftComplex,hr,hi,action_zero hε,zero_add,hn,smul_neg,neg_smul]

theorem leading_polynomial (hQ : Left Q) (hε : 0 < ε)
    (u : ℕ → Symbol) (A : First) (L : ℕ)
    (h₀ : u 0 = realSymbol A.principal)
    (h₁ : ∀ z, u 1 z = -Complex.I * (A.secondary z:ℂ))
    (hu : ∀ j < L+2, ContDiff ℝ ∞ (u j) ∧ HasCompactSupport (u j)) :
    poly ε (fun i => Q ε (u i)) (L+2) =
      First.operator ε A + ∑ i ∈ Finset.range L, ε^(i+2) • leftComplex ε (u (i+2)) := by
  have h : poly ε (fun i => Q ε (u i)) (L+2) =
      ∑ i ∈ Finset.range (2+L), ε^i • leftComplex ε (u i) := by
    rw [Nat.add_comm 2,poly]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h₃ := hu i (Finset.mem_range.mp hi)
    rw [left_identification hQ hε h₃.1 h₃.2]
  have h₃ := hu 1 (by omega)
  rw [h,Finset.sum_range_add,Finset.sum_range_succ,Finset.sum_range_one,pow_zero,one_smul,
      pow_one,h₀,real_left hε,imaginary_left hε A.secondary h₁ h₃.1 h₃.2,
      smul_comm ε (-Complex.I),neg_smul,← sub_eq_add_neg,First.operator]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Nat.add_comm 2 i]

#print axioms complex_fourier
#print axioms leading_polynomial
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! A local translation formula on the compact chart. Differentiating
the formula at zero produces scalar coefficient fields smooth even at
the face t = 0, without dividing by t there. -/
noncomputable section
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

abbrev Move := ℝ × Plane

def lengthSq (y : Chart) (v : Move) : ℝ :=
  1 - ‖y.2.2‖^2 + ‖y.2.2 + y.2.1 • v.2‖^2

def translate (y : Chart) (v : Move) : Chart :=
  let r := (Real.sqrt (lengthSq y v))⁻¹
  (y.1+v.1, r*y.2.1, r • (y.2.2+y.2.1 • v.2))

theorem translate_zero (y : Chart) : translate y 0 = y := by
  simp [translate,lengthSq]

theorem translate_chart (s : ℝ) (ξ : Plane) (v : Move) :
    translate (chart s ξ) v = chart (s+v.1) (ξ+v.2) := by
  let t := (Real.sqrt (1+‖ξ‖^2))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have he : t^2 * (1+‖ξ‖^2) = 1 := by
    unfold t
    rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  have hu : lengthSq (chart s ξ) v = t^2 * (1+‖ξ+v.2‖^2) := by
    change 1 - ‖t • ξ‖^2 + ‖t • ξ + t • v.2‖^2 = _
    rw [← smul_add,norm_smul,norm_smul,Real.norm_of_nonneg ht.le,mul_pow,mul_pow]
    nlinarith
  have hr : (Real.sqrt (lengthSq (chart s ξ) v))⁻¹ * t =
      (Real.sqrt (1+‖ξ+v.2‖^2))⁻¹ := by
    rw [hu,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le,mul_inv_rev,mul_assoc,
      inv_mul_cancel₀ ht.ne',mul_one]
  let r := (Real.sqrt (lengthSq (chart s ξ) v))⁻¹
  change (s+v.1, r*t, r • (t • ξ + t • v.2)) = _
  rw [← smul_add,smul_smul]
  unfold r
  rw [hr]
  rfl

theorem translate_smooth (y : Chart) :
    ContDiffAt ℝ ∞ (Function.uncurry translate) (y,0) := by
  have hl : ContDiffAt ℝ ∞ (Function.uncurry lengthSq) (y,0) := by
    unfold Function.uncurry lengthSq
    have h₀ : ContDiffAt ℝ ∞ (fun a : Chart × Move => a.1.2.2) (y,0) := by fun_prop
    have h₁ : ContDiffAt ℝ ∞ (fun a : Chart × Move => a.1.2.2 + a.1.2.1 • a.2.2) (y,0) := by fun_prop
    exact (contDiffAt_const.sub (h₀.norm_sq ℝ)).add (h₁.norm_sq ℝ)
  have he : lengthSq y 0 = 1 := by simp [lengthSq]
  have hr : ContDiffAt ℝ ∞
      (fun z : Chart × Move => (Real.sqrt (lengthSq z.1 z.2))⁻¹) (y,0) := by
    exact (hl.sqrt (by simp [Function.uncurry,he])).inv (by simp [Function.uncurry,he])
  unfold Function.uncurry translate
  dsimp only
  exact (contDiffAt_fst.fst.add contDiffAt_snd.fst).prodMk
    ((hr.mul contDiffAt_fst.snd.fst).prodMk
      (hr.smul (contDiffAt_fst.snd.snd.add
        (contDiffAt_fst.snd.fst.smul contDiffAt_snd.snd))))

def regular (l : Chart → ℂ) :=
  ∀ c C : ℝ, 0 < c → ∀ y ∈ box c C, ContDiffAt ℝ ∞ l y

def drift (l : Chart → ℂ) (v : Move) (y : Chart) :=
  fderiv ℝ (l ∘ translate y) 0 v

variable {l : Chart → ℂ} {x : Sample} {z : Pair}

theorem regular.drift (hl : regular l) (v : Move) : regular (drift l v) := by
  intro c C hc y hy
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun q => l ∘ translate q)) (y,0) :=
    (show ContDiffAt ℝ ∞ l (Function.uncurry translate (y,0)) by
      simpa only [Function.uncurry,translate_zero] using hl c C hc y hy).comp _
        (translate_smooth y)
  have h' : ContDiffAt ℝ ∞ (fun q => fderiv ℝ (l ∘ translate q) 0) y :=
    h.fderiv contDiffAt_const (by simp)
  exact h'.clm_apply contDiffAt_const

theorem regular.at_base (hl : regular l) (hx : admissible x) (z : Pair) :
    ContDiffAt ℝ ∞ l (base x z) :=
  hl _ _ (hx.2.1 z.1) _ (chart_mem (Set.left_mem_Icc.mpr le_rfl) z.2)

def increment (x : Sample) (z w : Pair) : Move :=
  (x.1 w.1 - x.1 z.1, w.2-z.2)

theorem base_formula (x : Sample) (z : Pair) :
    base x = translate (base x z) ∘ increment x z := by
  funext w
  rw [Function.comp_apply,base,base,translate_chart]
  simp [increment]

def scalar (l : Chart → ℂ) : Expr := fun x => l ∘ base x

theorem regular.smooth (hl : regular l) : smoothOnSamples (scalar l) := by
  intro x hx
  apply contDiff_iff_contDiffAt.mpr
  intro z
  apply (hl.at_base hx z).comp z
  rw [base_formula x z]
  have hi : ContDiffAt ℝ ∞ (increment x z) z :=
    ((hx.1.contDiffAt.comp _ contDiffAt_fst).sub contDiffAt_const).prodMk
      (contDiffAt_snd.sub contDiffAt_const)
  have he : increment x z z = 0 := by simp [increment]
  have hr : ContDiffAt ℝ ∞ (translate (base x z)) 0 :=
    (translate_smooth _).comp (0 : Move)
      (contDiffAt_const.prodMk (contDiffAt_id (x:=(0:Move))))
  exact (show ContDiffAt ℝ ∞ (translate (base x z)) (increment x z z) by rw [he]; exact hr).comp z hi

theorem scalar_derivative (hl : regular l) (hx : admissible x) (z u : Pair) :
    fderiv ℝ (scalar l x) z u =
      drift l (fderiv ℝ x.1 z.1 u.1,u.2) (base x z) := by
  have he : increment x z z = 0 := by simp [increment]
  have hr : ContDiffAt ℝ ∞ (translate (base x z)) 0 :=
    (translate_smooth _).comp (0 : Move)
      (contDiffAt_const.prodMk (contDiffAt_id (x:=(0:Move))))
  have hd : ContDiffAt ℝ ∞ (l ∘ translate (base x z)) (increment x z z) := by
    rw [he]
    exact (show ContDiffAt ℝ ∞ l (translate (base x z) 0) by
      rw [translate_zero]; exact hl.at_base hx z).comp _ hr
  have hm := (hx.1.differentiable (by simp) z.1).hasFDerivAt
  have ha := (hm.comp z hasFDerivAt_fst).sub_const (x.1 z.1)
  have hb := (hasFDerivAt_snd (𝕜:=ℝ) (p:=z)).sub_const z.2
  have h := (hd.differentiableAt (by simp)).hasFDerivAt.comp z (ha.prodMk hb)
  have hh : scalar l x = (l ∘ translate (base x z)) ∘ increment x z :=
    congrArg (fun p => l ∘ p) (base_formula x z)
  rw [hh]
  change fderiv ℝ ((l ∘ translate (base x z)) ∘ increment x z) z u = _
  exact (congrArg (fun A : Pair →L[ℝ] ℂ => A u) h.fderiv).trans
    (show fderiv ℝ (l ∘ translate (base x z)) (increment x z z)
      (fderiv ℝ x.1 z.1 u.1,u.2) = _ by rw [he]; rfl)

theorem scalar_x (hl : regular l) (hx : admissible x) (z : Pair) (i : Fin 2) :
    diff (true,i) (scalar l) x z =
      drift l (1,0) (base x z) * (fderiv ℝ x.1 z.1 (axis i) : ℂ) := by
  rw [diff,scalar_derivative hl hx]
  let a := fderiv ℝ x.1 z.1 (axis i)
  change drift l (a,0) _ = _
  have he : ((a,(0:Plane)) : Move) = a • ((1,0):Move) := by simp
  rw [he,drift,map_smul,Complex.real_smul,mul_comm]
  rfl

theorem scalar_p (hl : regular l) (hx : admissible x) (z : Pair) (i : Fin 2) :
    diff (false,i) (scalar l) x z = drift l (0,axis i) (base x z) := by
  rw [diff,scalar_derivative hl hx]
  simp [direction]

#print axioms scalar_x
#print axioms scalar_p
#print axioms regular.drift
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! The medium factors are the actual coordinate derivatives of m. -/
noncomputable section
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

abbrev FieldLetter := ℕ × (ℕ → Fin 2)

def raise (i : Fin 2) (A : FieldLetter) : FieldLetter :=
  (A.1+1,fun n => match n with
    | 0 => i
    | j+1 => A.2 j)

def bare (A : FieldLetter) (m : Plane → ℝ) (x : Plane) :=
  iteratedFDeriv ℝ A.1 m x (fun i => axis (A.2 i.val))

def atom (A : FieldLetter) : Expr := fun x z => (bare A x.1 z.1 : ℂ)

def letters : List FieldLetter → Expr
  | [] => 1
  | A::d => atom A * letters d

def asEntry (A : FieldLetter) : Entry := (.field A.1,A.2)

variable {x : Sample} {m : Plane → ℝ}

theorem bare_succ (hm : ContDiff ℝ ∞ m) (k : ℕ) (s : ℕ → Fin 2) (q : Plane) :
    bare (k+1,s) m q =
      fderiv ℝ (bare (k,fun i => s (i+1)) m) q (axis (s 0)) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k m) q :=
    (contDiff_infty.mp hm (k+1)).differentiable_iteratedFDeriv (m:=k)
      (by exact_mod_cast Nat.lt_succ_self k) q
  exact hd.iteratedFDeriv_succ_apply_left'
    (m:=fun i => axis (s i.val))

theorem bare_smooth (hm : ContDiff ℝ ∞ m) (A : FieldLetter) :
    ContDiff ℝ ∞ (bare A m) := by
  obtain ⟨k,s⟩ := A
  induction k generalizing s with
  | zero => exact hm
  | succ k ih =>
    have he : bare (k+1,s) m =
        fun q => fderiv ℝ (bare (k,fun i => s (i+1)) m) q (axis (s 0)) :=
      funext (bare_succ hm k s)
    rw [he]
    exact ((ih (fun i => s (i+1))).fderiv_right (m:=∞) le_rfl).clm_apply contDiff_const

theorem atom_smooth (A : FieldLetter) : smoothOnSamples (atom A) := by
  intro x hx
  exact Complex.ofRealCLM.contDiff.comp ((bare_smooth hx.1 A).comp contDiff_fst)

theorem atom_diff (A : FieldLetter) (hx : admissible x) (e : Coord) (z : Pair) :
    diff e (atom A) x z = (fderiv ℝ (bare A x.1) z.1 (direction e).1 : ℂ) := by
  have h := ((bare_smooth hx.1 A).differentiable (by simp) z.1).hasFDerivAt.comp z
    (hasFDerivAt_fst (𝕜:=ℝ) (p:=z))
  have hh := Complex.ofRealCLM.hasFDerivAt.comp z h
  exact congrArg (fun L : Pair →L[ℝ] ℂ => L (direction e)) hh.fderiv

theorem atom_x (A : FieldLetter) (hx : admissible x) (i : Fin 2) :
    diff (true,i) (atom A) x = atom (raise i A) x := by
  funext z
  rw [atom_diff A hx]
  exact congrArg Complex.ofReal
    (bare_succ hx.1 A.1 (raise i A).2 z.1).symm

theorem atom_p (A : FieldLetter) (hx : admissible x) (i : Fin 2) :
    diff (false,i) (atom A) x = 0 := by
  funext z
  rw [atom_diff A hx]
  simp [direction]

theorem letters_smooth (d : List FieldLetter) : smoothOnSamples (letters d) := by
  induction d with
  | nil => exact fun _ _ => contDiff_const
  | cons A d ih => exact (atom_smooth A).mul ih

theorem letters_append (a b : List FieldLetter) : letters (a++b) = letters a * letters b := by
  induction a with
  | nil => simp [letters]
  | cons A a ih => simp [letters,ih,mul_assoc]

theorem letters_weight (d : List FieldLetter) (x : Sample) (z : Pair) :
    weight x z (d.map asEntry) = letters d x z := by
  induction d with
  | nil => simp [weight,letters]
  | cons A d ih =>
    change weight x z (asEntry A :: d.map asEntry) = _
    rw [show weight x z (asEntry A :: d.map asEntry) =
        atom A x z * weight x z (d.map asEntry) by
          simp only [weight,List.map_cons,List.prod_cons,Complex.ofReal_mul]; rfl,ih]
    rfl

theorem diff_one (e : Coord) (x : Sample) : diff e 1 x = 0 := by
  funext z
  change fderiv ℝ (fun _ : Pair => (1:ℂ)) z (direction e) = 0
  simp

theorem letters_p (d : List FieldLetter) (hx : admissible x) (i : Fin 2) :
    diff (false,i) (letters d) x = 0 := by
  induction d with
  | nil => exact diff_one _ _
  | cons A d ih =>
    rw [letters,differentiate_product _ (atom_smooth A x hx) (letters_smooth d x hx)]
    simp only [Pi.add_apply,Pi.mul_apply,atom_p A hx i,ih,zero_mul,mul_zero,zero_add]

#print axioms atom_x
#print axioms letters_p
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Spatial differentiation raises one and only one medium order,
including the case where the derivative falls on the scalar itself.
The chart handles every momentum derivative within the scalar family. -/
noncomputable section
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

inductive spanInverse (j a : ℕ) : Expr → Prop
  | zero : spanInverse j a 0
  | mono {l : Chart → ℂ} {d : List FieldLetter}
      (hl : regular l) (hd : Inverse j a (d.map Prod.fst)) :
      spanInverse j a (scalar l * letters d)
  | add {f g} (hf : spanInverse j a f) (hg : spanInverse j a g) :
      spanInverse j a (f+g)
  | congr {f g} (hf : spanInverse j a f) (he : ∀ x, admissible x → f x = g x) :
      spanInverse j a g

variable {j a : ℕ} {f g : Expr} {l : Chart → ℂ}

theorem spanInverse.smooth (hf : spanInverse j a f) : smoothOnSamples f := by
  induction hf with
  | zero => exact fun _ _ => contDiff_const
  | mono hl hd => exact hl.smooth.mul (letters_smooth _)
  | add _ _ ih₁ ih₂ => exact fun x hx => (ih₁ x hx).add (ih₂ x hx)
  | congr _ he ih => exact fun x hx => he x hx ▸ ih x hx

theorem spanInverse.coordinate (hf : spanInverse j a f) (p : ℕ) :
    linearCombination .spectral j a p f := by
  induction hf with
  | zero =>
    refine ⟨0,fun _ _ => 0,fun _ => [],fun s => Fin.elim0 s,
      fun _ _ _ _ => continuousOn_const,?_⟩
    simp
  | @mono l d hl hd =>
    refine ⟨1,fun _ => l,fun _ => d.map asEntry,?_,?_,?_⟩
    · intro s
      rw [List.map_map]
      have he : Prod.fst ∘ asEntry = Leaf.field ∘ (Prod.fst : FieldLetter → ℕ) := rfl
      rw [he,← List.map_map]
      exact .spectral p hd
    · intro c C hc s y hy
      exact (hl c C hc y hy).continuousAt.continuousWithinAt
    intro x hx z
    simp only [Fin.sum_univ_one,letters_weight,Pi.mul_apply,scalar,Function.comp_apply]
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | congr _ he ih => exact ih.congr (fun x hx z => congrFun (he x hx) z)

theorem letters_x (hl : regular l) (i : Fin 2) (d b : List FieldLetter)
    (hd : Inverse j a ((b++d).map Prod.fst)) :
    spanInverse j (a+1) (scalar l * letters b * diff (true,i) (letters d)) := by
  induction d generalizing b with
  | nil =>
    apply spanInverse.zero.congr
    intro x hx
    simp [letters,diff_one]
  | cons A d ih =>
    have he : Inverse j a (((b++[A])++d).map Prod.fst) := by
      simpa using hd
    have h₁ : Inverse j (a+1) ((b++(raise i A)::d).map Prod.fst) := by
      rw [List.map_append,List.map_cons] at hd ⊢
      exact .product hd
    apply ((spanInverse.mono hl h₁).add (ih (b++[A]) he)).congr
    intro x hx
    rw [letters,Pi.mul_apply _ (diff (true,i) (atom A * letters d)),
      differentiate_product _ (atom_smooth A x hx) (letters_smooth d x hx)]
    funext y
    simp only [letters_append,letters,Pi.mul_apply,Pi.add_apply,atom_x A hx i,Pi.one_apply]
    ring

def firstLetter (i : Fin 2) : FieldLetter := (1,fun _ => i)

theorem firstLetter_eq (i : Fin 2) (x : Sample) (z : Pair) :
    atom (firstLetter i) x z = (fderiv ℝ x.1 z.1 (axis i) : ℂ) := by
  unfold atom firstLetter bare
  dsimp only
  rw [iteratedFDeriv_one_apply]

theorem spanInverse.dx (hf : spanInverse j a f) (i : Fin 2) :
    spanInverse j (a+1) (diff (true,i) f) := by
  induction hf with
  | zero =>
    apply spanInverse.zero.congr
    intro x hx
    funext z
    simp [diff]
  | @mono l d hl hd =>
    have h₁ : Inverse j (a+1) (((firstLetter i)::d).map Prod.fst) := .chain hd
    apply ((spanInverse.mono (hl.drift (1,0)) h₁).add (letters_x hl i d [] hd)).congr
    intro x hx
    rw [differentiate_product _ (hl.smooth x hx) (letters_smooth d x hx)]
    funext z
    simp only [letters,Pi.add_apply,Pi.mul_apply,Pi.one_apply,scalar_x hl hx,
      firstLetter_eq]
    simp only [scalar,Function.comp_apply]
    ring
  | add hf hg ih₁ ih₂ =>
    apply (ih₁.add ih₂).congr
    intro x hx
    funext z
    simp only [diff,Pi.add_apply]
    rw [fderiv_add (hf.smooth x hx |>.differentiable (by simp) z)
      (hg.smooth x hx |>.differentiable (by simp) z)]
    rfl
  | congr _ he ih =>
    apply ih.congr
    intro x hx
    funext z
    simp only [diff,he x hx]

theorem spanInverse.dp (hf : spanInverse j a f) (i : Fin 2) :
    spanInverse j a (diff (false,i) f) := by
  induction hf with
  | zero =>
    apply spanInverse.zero.congr
    intro x hx
    funext z
    simp [diff]
  | @mono l d hl hd =>
    apply (spanInverse.mono (hl.drift (0,axis i)) hd).congr
    intro x hx
    rw [differentiate_product _ (hl.smooth x hx) (letters_smooth d x hx)]
    funext z
    simp only [Pi.add_apply,Pi.mul_apply,letters_p d hx,Pi.zero_apply,mul_zero,add_zero,
      scalar_p hl hx]
    rfl
  | add hf hg ih₁ ih₂ =>
    apply (ih₁.add ih₂).congr
    intro x hx
    funext z
    simp only [diff,Pi.add_apply]
    rw [fderiv_add (hf.smooth x hx |>.differentiable (by simp) z)
      (hg.smooth x hx |>.differentiable (by simp) z)]
    rfl
  | congr _ he ih =>
    apply ih.congr
    intro x hx
    funext z
    simp only [diff,he x hx]

theorem spanInverse.shifts (hf : spanInverse j a f) (k : ℕ) (t : Fin k → Coord) :
    spanInverse j (a+spatial t) (partialAt t f) := by
  induction k generalizing a f with
  | zero =>
    rw [show spatial t = 0 by simp [spatial],Nat.add_zero]
    exact hf
  | succ k ih =>
    let s := Fin.init t
    let e := t (Fin.last k)
    have ht : t = (Fin.snoc s e : Fin (k+1) → Coord) := (Fin.snoc_init_self t).symm
    have h : spanInverse j (a+dxSlots e) (diff e f) := by
      obtain ⟨b,i⟩ := e
      cases b
      · exact hf.dp i
      exact hf.dx i
    rw [ht,spatial_snoc,← Nat.add_assoc,Nat.add_right_comm a (spatial s)]
    exact (ih h s).congr (fun x hx => (partial_snoc s e (hf.smooth x hx)).symm)

theorem spanInverse.jets (hf : spanInverse j 0 f) : jets .spectral j 0 0 f := by
  refine ⟨hf.smooth,?_⟩
  intro k t
  exact (hf.shifts k t).coordinate _

theorem table_from_inverse (s : ℕ → Expr) (hs : ∀ i, spanInverse i 0 (s i))
    (w : Word) (L N : ℕ) :
    ∃ M : ℕ, ∃ g : Chart → Fin M → ℂ,
      (∀ c C : ℝ, 0 < c → ContinuousOn g (box c C)) ∧
      ∀ x, admissible x → ∀ i < L, ∀ k ≤ N, ∀ z,
        Identity g w x.1 x.2.1 x.2.2 z (i+2) k (coefficients s w (i+2) x) :=
  coefficients_table s (fun i => (hs i).jets) w L N

#print axioms spanInverse.dx
#print axioms spanInverse.dp
#print axioms table_from_inverse
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Rational parametrix coefficients before and after the scalar
Cauchy integral. A pole of index p has order p+1. Expressions carry
the actual medium jets and numerator powers explicitly. -/
noncomputable section
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

variable {j a k r : ℕ} {f : Expr} {l u : Chart → ℂ}

theorem regular.mul (hl : regular l) (hu : regular u) : regular (l*u) :=
  fun c C hc y hy => (hl c C hc y hy).mul (hu c C hc y hy)

theorem regular.const (z : ℂ) : regular (fun _ => z) :=
  fun _ _ _ _ _ => contDiffAt_const

theorem spanInverse.scale (hf : spanInverse j a f) (hl : regular l) :
    spanInverse j a (scalar l * f) := by
  induction hf with
  | zero => rw [mul_zero]; exact .zero
  | @mono u d hu hd =>
    rw [← mul_assoc]
    exact .mono (hl.mul hu) hd
  | add _ _ ih₁ ih₂ => rw [mul_add]; exact ih₁.add ih₂
  | congr _ he ih =>
    exact ih.congr (fun x hx => by rw [Pi.mul_apply,Pi.mul_apply,he x hx])

theorem spanInverse.chain (hf : spanInverse j a f) (i : Fin 2) :
    spanInverse j (a+1) (atom (firstLetter i) * f) := by
  induction hf with
  | zero => rw [mul_zero]; exact .zero
  | @mono u d hu hd =>
    rw [mul_left_comm]
    exact .mono (d:=firstLetter i::d) hu (.chain hd)
  | add _ _ ih₁ ih₂ => rw [mul_add]; exact ih₁.add ih₂
  | congr _ he ih =>
    exact ih.congr (fun x hx => by rw [Pi.mul_apply,Pi.mul_apply,he x hx])

theorem spanInverse.solve (hf : spanInverse j k f) (d : List FieldLetter)
    (hd : Piece r (d.map Prod.fst)) (hp : 0 < r+k) (hk : r+k ≤ 2) :
    spanInverse (j+r+k) 0 (letters d * f) := by
  induction hf with
  | zero => rw [mul_zero]; exact .zero
  | @mono u e hu he =>
    rw [mul_left_comm,← letters_append]
    exact .mono hu (by rw [List.map_append]; exact .solve hd he hp hk)
  | add _ _ ih₁ ih₂ => rw [mul_add]; exact ih₁.add ih₂
  | congr _ he ih =>
    exact ih.congr (fun x hx => by rw [Pi.mul_apply,Pi.mul_apply,he x hx])

theorem regular.principal (hl : regular l) : spanInverse 0 0 (scalar l) := by
  have h : spanInverse 0 0 (scalar l * letters []) := .mono hl .principal
  simpa [letters] using h

theorem denom_pos {y : Chart} {c C : ℝ} (hc : 0 < c) (hy : y ∈ box c C) :
    0 < denom y := (lt_min one_pos hc).trans_le (denom_lower hy)

theorem parameter_smooth {y : Chart} {c C : ℝ} (hc : 0 < c) (hy : y ∈ box c C) :
    ContDiffAt ℝ ∞ parameter y := by
  unfold parameter
  apply ContDiffAt.div
  · fun_prop
  · unfold denom
    fun_prop
  exact (denom_pos hc hy).ne'

def qchart (y : Chart) := (parameter y : ℂ)
def quotient (y : Chart) := ((y.1 / denom y : ℝ) : ℂ)

theorem qchart_regular : regular qchart := by
  intro c C hc y hy
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (parameter_smooth hc hy)

theorem quotient_regular : regular quotient := by
  intro c C hc y hy
  have h : ContDiffAt ℝ ∞ denom y := by unfold denom; fun_prop
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp _
    (contDiffAt_fst.div h (denom_pos hc hy).ne')

theorem diffq_regular (i : Fin 2) :
    spanInverse 0 1 (diff (true,i) (scalar qchart)) :=
  qchart_regular.principal.dx i

def chartProfile (f : ℝ → ℂ) (y : Chart) := f (parameter y)

theorem chartProfile_regular {f : ℝ → ℂ} (h : ContDiff ℝ ∞ f) :
    regular (chartProfile f) := fun _ _ hc _ hy =>
  h.contDiffAt.comp _ (parameter_smooth hc hy)

theorem chartProfile_principal (f : ℝ → ℂ) {x : Sample} (hx : admissible x) (z : Pair) :
    scalar (chartProfile f) x z = f (reciprocal x.1 z) := by
  exact congrArg f (parameter_eq _ _ (hx.2.1 z.1))

theorem iterated_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (p : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv p f) := by
  induction p with
  | zero => simpa
  | succ p ih =>
    rw [iteratedDeriv_succ]
    exact ContDiff.deriv' (n:=∞) ih

structure Pole where
  power : ℕ
  index : ℕ
  coeff : Expr

def Pole.value (r : Pole) (z : ℂ) : Expr := fun x y =>
  z^r.power / (z-qchart (base x y))^(r.index+1) * r.coeff x y

def Pole.good (j a : ℕ) (r : Pole) :=
  spanInverse j a r.coeff ∧ r.power ≤ j ∧ (0 < j → 0 < r.power) ∧ r.index ≤ 2*j+a

def Pole.profile (r : Pole) (f : ℝ → ℂ) (y : Chart) : ℂ :=
  iteratedDeriv r.index (fun t : ℝ => (t:ℂ)^(r.power-1)*f t)
    (parameter y) / (Nat.factorial r.index : ℂ)

theorem Pole.regular_profile (r : Pole) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    regular (r.profile f) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => (t:ℂ)^(r.power-1)*f t) :=
    (Complex.ofRealCLM.contDiff.pow _).mul hf
  intro c C hc y hy
  exact ((iterated_smooth h r.index).contDiffAt.comp _ (parameter_smooth hc hy)).div_const _

def Pole.spatial (i : Fin 2) (r : Pole) : List Pole :=
  [⟨r.power,r.index,diff (true,i) r.coeff⟩,
   ⟨r.power,r.index+1,scalar (fun y =>
        ((r.index+1:ℕ):ℂ)*drift qchart (1,0) y) * (atom (firstLetter i)*r.coeff)⟩]

theorem Pole.spatial_good {b : Pole} (h : Pole.good j a b) (i : Fin 2) :
    ∀ t ∈ b.spatial i, Pole.good j (a+1) t := by
  intro t ht
  simp only [spatial,List.mem_cons,List.not_mem_nil,or_false] at ht
  obtain ⟨hs,h₁,h₂,h₃⟩ := h
  rcases ht with rfl | rfl
  · exact ⟨hs.dx i,h₁,h₂,by dsimp; omega⟩
  exact ⟨(hs.chain i).scale ((regular.const _).mul (qchart_regular.drift _)),
    h₁,h₂,by dsimp; omega⟩

/-- One subtraction of the leading inverse followed by the differentiated
piece of the differential symbol, after the common powers of t and z
have been taken out. -/
def Pole.solve (l : Chart → ℂ) (d : List FieldLetter) (b : Pole) : Pole :=
  ⟨b.power+1,b.index+1,scalar l * (letters d * b.coeff)⟩

theorem Pole.solve_good {b : Pole} (h : Pole.good j k b) (hl : regular l)
    {d : List FieldLetter} (hd : Piece r (d.map Prod.fst))
    (hp : 0 < r+k) (hk : r+k ≤ 2) :
    Pole.good (j+r+k) 0 (b.solve l d) := by
  obtain ⟨hs,h₁,h₂,h₃⟩ := h
  refine ⟨(hs.solve d hd hp hk).scale hl,?_,?_,?_⟩ <;> dsimp [solve] <;> omega

def Pole.integrated (f : ℝ → ℂ) (j : ℕ) (b : Pole) : Expr :=
  scalar (fun y => ((y.2.1:ℂ)^(j+2)) * b.profile f y) * b.coeff

theorem Pole.integrated_span {b : Pole} (h : Pole.good j 0 b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : spanInverse j 0 (b.integrated f j) := by
  have ht : regular (fun y => (y.2.1:ℂ)^(j+2)) := by
    intro c C hc y hy
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd.fst).pow _
  exact h.1.scale (ht.mul (b.regular_profile hf))

#print axioms Pole.solve_good
#print axioms Pole.integrated_span
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Construct the actual formal coefficients by the two-term recurrence.
The first diagonal consists of the first differential symbol and
one momentum derivative of the principal symbol. The second diagonal
includes the square, the Laplacian, the derivative of the first symbol
and the second derivative of the principal one. -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

abbrev Band := List Pole

def valid (j a : ℕ) (b : Band) : Prop := ∀ r ∈ b, Pole.good j a r

def spatialBand (i : Fin 2) (b : Band) := b.flatMap (Pole.spatial i)
def raiseBand (l : Chart → ℂ) (d : List FieldLetter) (b : Band) := b.map (Pole.solve l d)

def kernel (c : ℂ) (k : ℕ) (y : Chart) := quotient y * c / (y.1:ℂ)^k

def velocity (c : ℂ) (k : ℕ) (i : Fin 2) (y : Chart) :=
  kernel c k y * (y.2.2 i : ℂ)

theorem kernel_regular (z : ℂ) (k : ℕ) : regular (kernel z k) := by
  intro c C hc y hy
  have h : 0 < y.1 := hc.trans_le hy.1.1
  have he : (y.1:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have h₁ : ContDiffAt ℝ ∞ (fun w : Chart => (w.1:ℂ)^k) y :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst).pow k
  unfold kernel
  simp only [div_eq_mul_inv]
  exact ((quotient_regular c C hc y hy).mul (contDiffAt_const (c:=z))).mul
    (h₁.inv (pow_ne_zero k he))

theorem velocity_regular (z : ℂ) (k : ℕ) (i : Fin 2) : regular (velocity z k i) := by
  intro c C hc y hy
  exact (kernel_regular z k c C hc y hy).mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.contDiffAt.comp _ contDiffAt_snd.snd))

variable {j a r : ℕ} {b u : Band} {l : Chart → ℂ}

theorem valid.add (h : valid j a b) (g : valid j a u) : valid j a (b++u) := by
  intro t ht
  rcases List.mem_append.mp ht with ht|ht
  · exact h _ ht
  exact g _ ht

theorem valid.spatial (h : valid j a b) (i : Fin 2) : valid j (a+1) (spatialBand i b) := by
  intro t ht
  obtain ⟨s,hs,h₁⟩ := List.mem_flatMap.mp ht
  exact Pole.spatial_good (h _ hs) i _ h₁

theorem valid.raise (h : valid j a b) (hl : regular l)
    {d : List FieldLetter} (hd : Piece r (d.map Prod.fst)) (hp : 0 < r+a) (hk : r+a ≤ 2) :
    valid (j+r+a) 0 (raiseBand l d b) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact Pole.solve_good (h _ hs) hl hd hp hk

def firstBand (i : Fin 2) (b : Band) :=
  raiseBand (velocity (-Complex.I) 2 i) [firstLetter i] b ++
  raiseBand (velocity (2*Complex.I) 1 i) [] (spatialBand i b)

def secondBand (i : Fin 2) (b : Band) :=
  raiseBand (kernel (-1/2) 2) [raise i (firstLetter i)] b ++
  raiseBand (kernel (3/4) 3) [firstLetter i,firstLetter i] b ++
  raiseBand (kernel (-1) 2) [firstLetter i] (spatialBand i b) ++
  raiseBand (kernel 1 1) [] (spatialBand i (spatialBand i b))

theorem valid.first (h : valid j 0 b) (i : Fin 2) : valid (j+1) 0 (firstBand i b) := by
  apply valid.add
  · exact h.raise (velocity_regular _ _ _) (d:=[firstLetter i]) .first (by decide) (by decide)
  exact (h.spatial i).raise (velocity_regular _ _ _) (d:=[]) .principal (by decide) (by decide)

theorem valid.second (h : valid j 0 b) (i : Fin 2) : valid (j+2) 0 (secondBand i b) := by
  apply valid.add
  · apply valid.add
    · apply valid.add
      · exact h.raise (kernel_regular _ _) (d:=[LocalDegree.raise i (firstLetter i)]) .laplace
          (by decide) (by decide)
      exact h.raise (kernel_regular _ _) (d:=[firstLetter i,firstLetter i]) .square
        (by decide) (by decide)
    exact (h.spatial i).raise (kernel_regular _ _) (d:=[firstLetter i]) .first
      (by decide) (by decide)
  exact ((h.spatial i).spatial i).raise (kernel_regular _ _) (d:=[]) .principal
    (by decide) (by decide)

def initial : Band := [⟨0,0,scalar quotient⟩]
def firstBoth (b : Band) := firstBand 0 b ++ firstBand 1 b
def secondBoth (b : Band) := secondBand 0 b ++ secondBand 1 b

def bands : ℕ → Band
  | 0 => initial
  | 1 => firstBoth initial
  | j+2 => firstBoth (bands (j+1)) ++ secondBoth (bands j)

theorem valid_initial : valid 0 0 initial := by
  intro t ht
  simp only [initial,List.mem_singleton] at ht
  subst t
  exact ⟨quotient_regular.principal,le_rfl,fun h => h,le_rfl⟩

theorem valid_bands (n : ℕ) : valid n 0 (bands n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact valid_initial
  | one => exact (valid_initial.first 0).add (valid_initial.first 1)
  | more n h g =>
    rw [bands]
    exact ((g.first 0).add (g.first 1)).add ((h.second 0).add (h.second 1))

theorem terminal_poles {n : ℕ} (i : Fin 2) {t : Pole}
    (h : t ∈ spatialBand i (spatialBand i (bands n))) :
    t.power ≤ n ∧ t.index ≤ 2*n+2 :=
  let ht := ((valid_bands n).spatial i).spatial i t h
  ⟨ht.2.1,ht.2.2.2⟩

def spectralCoefficient (f : ℝ → ℂ) : ℕ → Expr
  | 0 => scalar (chartProfile f)
  | j+1 => ((bands (j+1)).map (Pole.integrated f (j+1))).sum

theorem integrated_sum {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h : valid j 0 b) :
    spanInverse j 0 ((b.map (Pole.integrated f j)).sum) := by
  induction b with
  | nil => exact .zero
  | cons t b ih =>
    rw [List.map_cons,List.sum_cons]
    exact (Pole.integrated_span (h t (by simp)) hf).add
      (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)))

theorem spectral_span {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (i : ℕ) :
    spanInverse i 0 (spectralCoefficient f i) := by
  cases i with
  | zero => exact (chartProfile_regular hf).principal
  | succ i => exact integrated_sum hf (valid_bands (i+1))

theorem actual_table {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (w : Word) (L N : ℕ) :
    ∃ M : ℕ, ∃ g : Chart → Fin M → ℂ,
      (∀ c C : ℝ, 0 < c → ContinuousOn g (box c C)) ∧
      ∀ x, admissible x → ∀ i < L, ∀ k ≤ N, ∀ z,
        Identity g w x.1 x.2.1 x.2.2 z (i+2) k
          (coefficients (spectralCoefficient f) w (i+2) x) :=
  table_from_inverse _ (spectral_span hf) w L N

#print axioms valid_bands
#print axioms actual_table
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Compactness follows from the presence of a single differentiated
test. The spectral factors need no compact support. -/
noncomputable section
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

variable {w : Word} {x : Sample} {u v : Expr}

theorem axes_compact (h : HasCompactSupport (u x)) (s : Bool) (t : List (Fin 2)) :
    HasCompactSupport (axes s t u x) := by
  induction t with
  | nil => exact h
  | cons i t ih => exact ih.fderiv_apply ℝ (direction (s,i))

theorem sum_compact {ι : Type} (s : Finset ι) (f : ι → Expr)
    (h : ∀ i ∈ s, HasCompactSupport (f i x)) :
    HasCompactSupport ((∑ i ∈ s, f i) x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact HasCompactSupport.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem scale_compact (h : HasCompactSupport (u x)) (c : ℂ) :
    HasCompactSupport ((c • u) x) := by
  exact (show HasCompactSupport ((fun _ : Pair => c) * u x) from h.mul_left)

theorem product_compact (h : HasCompactSupport (u x) ∨ HasCompactSupport (v x)) (j : ℕ) :
    HasCompactSupport (productCoefficient j u v x) := by
  apply scale_compact
  apply sum_compact
  intro t _
  rcases h with h|h
  · exact (axes_compact h false (List.ofFn t)).mul_right
  exact (axes_compact h true (List.ofFn t)).mul_left

theorem coefficients_compact (s : ℕ → Expr) (hw : w.localized)
    (ha : HasCompactSupport x.2.1) (hb : HasCompactSupport x.2.2) (j : ℕ) :
    HasCompactSupport (coefficients s w j x) := by
  induction w generalizing j with
  | spectral => exact False.elim hw
  | input side adj =>
    have ht : HasCompactSupport (testFunction side x) := by
      unfold testFunction
      split
      · exact hb
      exact ha
    have hh : HasCompactSupport (testSymbol side x) :=
      ht.comp_left Complex.ofReal_zero
    cases adj
    · rw [coefficients]
      split
      · exact hh
      exact HasCompactSupport.zero
    rw [coefficients,adjointCoefficient]
    apply scale_compact
    apply sum_compact
    intro t _
    exact axes_compact (axes_compact hh false (List.ofFn t)) true (List.ofFn t)
  | mul w v ih ig =>
    rw [coefficients]
    apply sum_compact
    intro i _
    apply sum_compact
    intro l _
    apply product_compact
    exact Or.imp (fun h => ih h i) (fun h => ig h l) hw

theorem explicit_symbols {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hw : w.localized) (L N : ℕ) :
    ∃ M : ℕ, ∃ g : Chart → Fin M → ℂ,
      (∀ c C : ℝ, 0 < c → ContinuousOn g (box c C)) ∧
      ∀ x, admissible x → HasCompactSupport x.2.1 → HasCompactSupport x.2.2 →
      ∀ i < L,
        let u := coefficients (spectralCoefficient f) w (i+2) x
        ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
          ∀ k ≤ N, ∀ z, Identity g w x.1 x.2.1 x.2.2 z (i+2) k u := by
  obtain ⟨M,g,hg,he⟩ := actual_table hf w L N
  refine ⟨M,g,hg,?_⟩
  intro x hx ha hb i hi
  exact ⟨(coefficients_jets _ (fun j => (spectral_span hf j).jets) w (i+2)).1 x hx,
    coefficients_compact _ hw ha hb _,he x hx i hi⟩

#print axioms coefficients_compact
#print axioms explicit_symbols
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Off the original spectral support every integrated pole vanishes.
The derivative bound uses the same medium constant for all points. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

variable {f : ℝ → ℂ} {x : Sample} {z : Pair}

theorem Pole.profile_zero (p : Pole) {y : Chart} (hy : parameter y ∉ tsupport f) :
    p.profile f y = 0 := by
  have he : (fun t : ℝ => (t:ℂ)^(p.power-1)*f t) =ᶠ[𝓝 (parameter y)] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with t ht
    change f t = 0 at ht
    rw [ht,mul_zero]
  rw [profile,he.iteratedDeriv_eq p.index,iteratedDeriv_fun_const_zero,zero_div]

theorem integrated_zero (b : Band) (n : ℕ) (hx : admissible x)
    (hz : reciprocal x.1 z ∉ tsupport f) :
    ((b.map (Pole.integrated f n)).sum) x z = 0 := by
  have hy : parameter (base x z) ∉ tsupport f := by
    rw [base,parameter_eq _ _ (hx.2.1 z.1)]
    exact hz
  induction b with
  | nil => rfl
  | cons p b ih =>
    rw [List.map_cons,List.sum_cons,Pi.add_apply,Pi.add_apply,ih,add_zero]
    simp only [Pole.integrated,Pi.mul_apply,scalar,Function.comp_apply,
      p.profile_zero hy,mul_zero,zero_mul]

theorem spectral_support (j : ℕ) (hx : admissible x)
    (hz : reciprocal x.1 z ∉ tsupport f) :
    spectralCoefficient f j x z = 0 := by
  cases j with
  | zero =>
    rw [spectralCoefficient,chartProfile_principal _ hx]
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds
  | succ j => exact integrated_zero _ _ hx hz

theorem uniform_spectrum (f : 𝓢(ℝ,ℂ)) (n N j : ℕ) (hj : 2*n+N ≤ j)
    (c C B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ D ≥ (0:ℝ), ∀ x, controlled c C B j x → ∀ i < n,
      Seminorm N D (spectralCoefficient f i x) ∧
      ∀ z ∉ spectralRegion x.1 f, spectralCoefficient f i x z = 0 := by
  have h (i : Fin n) :
      ∃ D ≥ (0:ℝ), ∀ x, controlled c C B j x → Seminorm N D (spectralCoefficient f i.val x) :=
    (spectral_span f.smooth' i.val).jets.uniform (by omega) hc hB C
  choose A hA he using h
  refine ⟨∑ i, A i,Finset.sum_nonneg (fun i _ => hA i),?_⟩
  intro x hx i hi
  have hi' := he ⟨i,hi⟩ x hx
  refine ⟨⟨hi'.smooth,?_⟩,fun z hz => spectral_support _ hx.1 hz⟩
  intro k hk z
  exact (hi'.jets k hk z).trans
    (Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ _))

#print axioms spectral_support
#print axioms uniform_spectrum
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! The list operations on rational symbols have the required analytic
meanings at nonreal z. In particular, a spatial differentiation really
produces the second, higher pole in Pole.spatial. -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

variable {z : ℂ} {x : Sample} {j a : ℕ} {b : Band}

def poleKernel (z : ℂ) (l p : ℕ) (q : ℂ) := z^l / (z-q)^(p+1)

theorem poleKernel_deriv (z q : ℂ) (l p : ℕ) (h : z-q ≠ 0) :
    HasDerivAt (poleKernel z l p)
      (((p+1:ℕ):ℂ) * poleKernel z l (p+1) q) q := by
  have h₁ := ((hasDerivAt_id' q).const_sub z).pow (p+1)
  have h₂ := (hasDerivAt_const q (z^l)).div h₁ (pow_ne_zero _ h)
  convert h₂ using 1 <;> try rfl
  unfold poleKernel
  simp only [Pi.pow_apply,zero_mul,zero_sub,Nat.add_sub_cancel]
  rw [pow_succ _ (p+1),pow_succ _ p]
  field_simp

theorem qchart_nonreal (hz : z.im ≠ 0) (y : Chart) : z-qchart y ≠ 0 := by
  intro h
  apply hz
  rw [sub_eq_zero.mp h]
  rfl

def bandValue (b : Band) (z : ℂ) : Expr := (b.map (fun r => r.value z)).sum

theorem band_append (b u : Band) (z : ℂ) :
    bandValue (b++u) z = bandValue b z + bandValue u z := by
  rw [bandValue,List.map_append,List.sum_append]
  rfl

theorem pole_differentiable {r : Pole} (hr : Pole.good j a r) (hz : z.im ≠ 0)
    (hx : admissible x) (y : Pair) : DifferentiableAt ℝ (r.value z x) y := by
  have hu := ((qchart_regular.smooth x hx).differentiable (by simp) y).hasFDerivAt
  have hv := (poleKernel_deriv z _ r.power r.index (qchart_nonreal hz (base x y))).comp_hasFDerivAt y hu
  exact hv.differentiableAt.mul ((hr.1.smooth x hx).differentiable (by simp) y)

theorem pole_spatial {r : Pole} (hr : Pole.good j a r) (hz : z.im ≠ 0)
    (hx : admissible x) (i : Fin 2) :
    bandValue (r.spatial i) z x = diff (true,i) (r.value z) x := by
  funext y
  have hu := ((qchart_regular.smooth x hx).differentiable (by simp) y).hasFDerivAt
  have hv := (poleKernel_deriv z _ r.power r.index (qchart_nonreal hz (base x y))).comp_hasFDerivAt y hu
  have h := hv.mul ((hr.1.smooth x hx).differentiable (by simp) y).hasFDerivAt
  change _ = fderiv ℝ ((poleKernel z r.power r.index ∘ scalar qchart x) * r.coeff x) y
    (direction (true,i))
  rw [h.fderiv]
  have he := scalar_x qchart_regular hx y i
  unfold diff at he
  simp only [bandValue,Pole.spatial,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Pi.add_apply,Pole.value,Pi.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,he,firstLetter_eq,diff]
  simp only [Function.comp_apply,scalar,poleKernel]
  ring

theorem band_differentiable (hb : valid j a b) (hz : z.im ≠ 0)
    (hx : admissible x) (y : Pair) : DifferentiableAt ℝ (bandValue b z x) y := by
  induction b with
  | nil => exact differentiableAt_const _
  | cons r b ih =>
    change DifferentiableAt ℝ (r.value z x + bandValue b z x) y
    exact (pole_differentiable (hb r (by simp)) hz hx y).add
      (ih (fun t ht => hb t (List.mem_cons_of_mem _ ht)))

theorem band_spatial (hb : valid j a b) (hz : z.im ≠ 0) (hx : admissible x) (i : Fin 2) :
    bandValue (spatialBand i b) z x = diff (true,i) (bandValue b z) x := by
  induction b with
  | nil =>
    funext y
    simp [bandValue,spatialBand,diff]
  | cons r b ih =>
    have hr := hb r (by simp)
    have hg : valid j a b := fun t ht => hb t (List.mem_cons_of_mem _ ht)
    rw [spatialBand,List.flatMap_cons,band_append,Pi.add_apply,pole_spatial hr hz hx]
    rw [show List.flatMap (Pole.spatial i) b = spatialBand i b from rfl,ih hg]
    funext y
    change _ = fderiv ℝ (r.value z x + bandValue b z x) y (direction (true,i))
    rw [fderiv_add (pole_differentiable hr hz hx y) (band_differentiable hg hz hx y)]
    rfl

theorem raised_value (b : Band) (l : Chart → ℂ) (d : List FieldLetter) (z : ℂ)
    (x : Sample) (y : Pair) :
    bandValue (raiseBand l d b) z x y =
      (z / (z-qchart (base x y))) * scalar l x y * letters d x y * bandValue b z x y := by
  induction b with
  | nil => simp [bandValue,raiseBand]
  | cons r b ih =>
    change (r.solve l d).value z x y + bandValue (raiseBand l d b) z x y =
      _ * (r.value z x y + bandValue b z x y)
    rw [ih]
    simp only [Pole.solve,Pole.value,Pi.mul_apply,pow_succ,div_eq_mul_inv,mul_inv_rev]
    ring

#print axioms pole_spatial
#print axioms band_spatial
#print axioms raised_value
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Check the first differential coefficient against the mixed trace
in the ordinary left calculus, before passing to operator estimates. -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

variable {x : Sample} {φ : ℝ → ℝ}

theorem q_smooth (hx : admissible x) : ContDiff ℝ ∞ (reciprocal x.1) := by
  have h₁ : ContDiff ℝ ∞ (fun z : Pair => x.1 z.1) := hx.1.comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun z : Pair => ‖z.2‖^2) := contDiff_snd.norm_sq ℝ
  exact h₁.div (h₁.add h₂)
    (fun z => (add_pos_of_pos_of_nonneg (hx.2.1 z.1) (sq_nonneg _)).ne')

theorem axis_line (q : Plane) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => q+t • axis i) (axis i) 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add q

theorem momentum_q (hx : admissible x) (i : Fin 2) (z : Pair) :
    dir (0,axis i) (reciprocal x.1) z =
      -2*z.2 i * (reciprocal x.1 z)^2 / x.1 z.1 := by
  have hp := hx.2.1 z.1
  have hr := axis_line z.2 i
  have h₁ := (hasDerivAt_const (0:ℝ) z.1).prodMk hr
  have h₂ := ((q_smooth hx).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h₁
  have h₃ := hasDerivAt_const (0:ℝ) (x.1 z.1)
  have hv := hr.norm_sq
  have h₄ := h₃.div (h₃.add hv) (by simp; positivity)
  have he := h₂.unique h₄
  simp only [zero_smul,add_zero,EuclideanSpace.inner_single_right,axis,
    Real.inner_apply,one_mul,mul_one] at he
  unfold dir
  unfold axis
  rw [he]
  simp only [Pi.add_apply,zero_smul,add_zero,starRingEnd_apply,star_trivial]
  unfold reciprocal
  field_simp
  ring

theorem momentum_profile (hx : admissible x) (hf : ContDiff ℝ ∞ φ) (i : Fin 2) :
    dir (0,axis i) (φ ∘ reciprocal x.1) =
      fun z => -2*z.2 i * deriv φ (reciprocal x.1 z) * reciprocal x.1 z ^ 2 / x.1 z.1 := by
  funext z
  have h := ((hf.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
    ((q_smooth hx).differentiable (by simp) z).hasFDerivAt).fderiv
  unfold dir
  rw [h,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have he := momentum_q hx i z
  unfold dir at he
  rw [he]
  ring

theorem mixed_profile (hx : admissible x) (hf : ContDiff ℝ ∞ φ) (i : Fin 2) (z : Pair) :
    dir (axis i,0) (dir (0,axis i) (φ ∘ reciprocal x.1)) z =
      let q := reciprocal x.1 z
      let q' := dir (axis i,0) (reciprocal x.1) z
      let m := x.1 z.1
      let m' := fderiv ℝ x.1 z.1 (axis i);
      -2*z.2 i * (deriv (deriv φ) q * q' * q^2 / m +
        deriv φ q * (2*q*q'/m - q^2*m'/m^2)) := by
  have hp := (hx.2.1 z.1).ne'
  let γ : ℝ → Pair := fun t => (z.1+t • axis i,z.2)
  have hg : HasDerivAt γ (axis i,0) 0 :=
    (axis_line z.1 i).prodMk (hasDerivAt_const (0:ℝ) z.2)
  have hg₀ : γ 0 = z := by simp [γ]
  have hq := ((q_smooth hx).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hg
  have hd : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (n:=∞) hf
  have ht := (hd.differentiable (by simp) _).hasDerivAt.comp 0 hq
  have hm := (hx.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (axis_line z.1 i)
  have he := ((ht.const_mul (-2*z.2 i)).mul (hq.pow 2)).div hm (by simp [hp])
  have hs := dir_smooth (hf.comp (q_smooth hx)) (0,axis i)
  have h := (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hg
  rw [momentum_profile hx hf] at h
  have hc := h.unique he
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply,hg₀,zero_smul,add_zero,Nat.cast_ofNat,
    Nat.reduceSub,pow_one] at hc
  rw [momentum_profile hx hf]
  unfold dir
  rw [hc]
  try dsimp
  try rw [hg₀]
  field_simp
  ring

#print axioms mixed_profile
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! The order-one integrated symbol equals minus i/2 times the mixed
trace of the spectral profile. This checks both the left convention
and the outer z⁻¹ in the normalized resolvent. -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

variable {x : Sample} {φ : ℝ → ℝ}

def liftR (φ : ℝ → ℝ) := fun t => (φ t : ℂ)

theorem real_derivative (hf : ContDiff ℝ ∞ φ) :
    deriv (liftR φ) = liftR (deriv φ) := by
  funext t
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (hf.differentiable (by simp) t).hasDerivAt).deriv

theorem real_coefficient₁ (hf : ContDiff ℝ ∞ φ) (u : Expr) (y : Chart) :
    Pole.profile ⟨1,1,u⟩ (liftR φ) y = ((deriv φ (parameter y) : ℝ) : ℂ) := by
  simp only [Pole.profile,Nat.sub_self,pow_zero,one_mul,
    iteratedDeriv_succ,iteratedDeriv_zero,real_derivative hf]
  norm_num [Nat.factorial,liftR]

theorem real_coefficient₂ (hf : ContDiff ℝ ∞ φ) (u : Expr) (y : Chart) :
    Pole.profile ⟨1,2,u⟩ (liftR φ) y = ((deriv (deriv φ) (parameter y) : ℝ) : ℂ) / 2 := by
  have hd : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (n:=∞) hf
  simp only [Pole.profile,Nat.sub_self,pow_zero,one_mul,
    iteratedDeriv_succ,iteratedDeriv_zero,real_derivative hf,real_derivative hd]
  norm_num [Nat.factorial,liftR]

theorem q_x (hx : admissible x) (i : Fin 2) (z : Pair) :
    diff (true,i) (scalar qchart) x z =
      (dir (axis i,0) (reciprocal x.1) z : ℂ) := by
  have he : scalar qchart x = Complex.ofRealCLM ∘ reciprocal x.1 :=
    funext (fun w => congrArg Complex.ofReal (parameter_eq x.1 w (hx.2.1 w.1)))
  rw [diff,he]
  exact congrArg (fun L : Pair →L[ℝ] ℂ => L (axis i,0))
    (Complex.ofRealCLM.hasFDerivAt.comp z
      ((q_smooth hx).differentiable (by simp) z).hasFDerivAt).fderiv

theorem parameter_quotient (y : Chart) :
    (y.2.1 : ℂ)^2 * quotient y = qchart y := by
  simp only [quotient,qchart,parameter,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
  ring

theorem quotient_x (hx : admissible x) (i : Fin 2) (z : Pair) :
    ((base x z).2.1:ℂ)^2 * diff (true,i) (scalar quotient) x z =
      (dir (axis i,0) (reciprocal x.1) z : ℂ) := by
  let γ : ℝ → Pair := fun t => (z.1+t • axis i,z.2)
  have hg : HasDerivAt γ (axis i,0) 0 :=
    (axis_line z.1 i).prodMk (hasDerivAt_const (0:ℝ) z.2)
  have hg₀ : γ 0 = z := by simp [γ]
  have hq := ((qchart_regular.smooth x hx).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hg
  have hd := ((quotient_regular.smooth x hx).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hg
  have he : (fun t => ((base x z).2.1:ℂ)^2 * (scalar quotient x ∘ γ) t) =
      scalar qchart x ∘ γ := funext (fun t => parameter_quotient (base x (γ t)))
  have hh := hd.const_mul (((base x z).2.1:ℂ)^2)
  rw [he] at hh
  have h := hh.unique hq
  rw [hg₀] at h
  rw [← q_x hx i z]
  exact h

private theorem pole_first_identity
    (s u t ξ D D' q q' F G : ℂ) (hq : t^2*D=q) (hd : t^2*D'=q') :
    t^3 * F * ((D * (-Complex.I) / s^2 * (t*ξ)) * (u * D)) +
      (t^3 * F * ((D * (2*Complex.I) / s^1 * (t*ξ)) * D') +
       t^3 * (G/2) * ((D * (2*Complex.I) / s^1 * (t*ξ)) * (q' * D))) =
    -Complex.I/2 * (-2*ξ * (G*q'*q^2/s + F*(2*q*q'/s-q^2*u/s^2))) := by
  subst q q'
  ring

def poleOne (i : Fin 2) (f : ℝ → ℂ) : Expr :=
  ((firstBand i initial).map (Pole.integrated f 1)).sum

theorem poleOne_eq (hx : admissible x) (hf : ContDiff ℝ ∞ φ) (i : Fin 2) (z : Pair) :
    poleOne i (liftR φ) x z =
      -Complex.I/2 * (dir (axis i,0) (dir (0,axis i) (φ ∘ reciprocal x.1)) z : ℂ) := by
  let y := base x z
  have h₀ : ((base x z).2.1:ℂ)^2 * quotient (base x z) = (reciprocal x.1 z : ℂ) := by
    rw [parameter_quotient,qchart,base,parameter_eq _ _ (hx.2.1 z.1)]
  have h₁ := quotient_x hx i z
  have h₂ : drift qchart (1,0) (base x z) * (fderiv ℝ x.1 z.1 (axis i) : ℂ) =
      (dir (axis i,0) (reciprocal x.1) z : ℂ) :=
    (scalar_x qchart_regular hx z i).symm.trans (q_x hx i z)
  have hv : ((base x z).2.2 i : ℂ) = ((base x z).2.1:ℂ) * (z.2 i:ℂ) := by
    simp only [base,chart,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  have he : parameter (base x z) = reciprocal x.1 z := parameter_eq _ _ (hx.2.1 z.1)
  rw [mixed_profile hx hf]
  simp only [poleOne,initial,firstBand,raiseBand,spatialBand,Pole.solve,Pole.spatial,
    List.map_append,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,add_zero,
    Pole.integrated,Pi.add_apply,Pi.mul_apply,letters,Pi.one_apply,one_mul,mul_one,
    real_coefficient₁ hf,real_coefficient₂ hf,firstLetter_eq,Nat.reduceAdd,
    Nat.cast_one]
  have hs : scalar (velocity (-Complex.I) 2 i) x z =
      quotient y * (-Complex.I) / (x.1 z.1:ℂ)^2 * ((y.2.1:ℂ) * (z.2 i:ℂ)) := by
    change quotient y * (-Complex.I) / (x.1 z.1:ℂ)^2 * ((base x z).2.2 i:ℂ) = _
    rw [hv]
  have ht : scalar (velocity (2*Complex.I) 1 i) x z =
      quotient y * (2*Complex.I) / (x.1 z.1:ℂ)^1 * ((y.2.1:ℂ) * (z.2 i:ℂ)) := by
    change quotient y * (2*Complex.I) / (x.1 z.1:ℂ)^1 * ((base x z).2.2 i:ℂ) = _
    rw [hv]
  rw [hs,ht]
  have hq : scalar (fun y => drift qchart (1,0) y) x z *
      ((fderiv ℝ x.1 z.1 (axis i) : ℂ) * scalar quotient x z) =
      (dir (axis i,0) (reciprocal x.1) z : ℂ) * scalar quotient x z := by
    rw [← mul_assoc,← h₂]
    rfl
  simp only [hq,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_ofNat]
  simp only [scalar,Function.comp_apply,he] at h₁ ⊢
  exact pole_first_identity _ _ _ _ _ _ _ _ _ _ h₀ h₁

theorem spectral_first (hx : admissible x) (hf : ContDiff ℝ ∞ φ) (z : Pair) :
    spectralCoefficient (liftR φ) 1 x z =
      -Complex.I/2 * (mixedTrace (φ ∘ reciprocal x.1) z : ℂ) := by
  have he : spectralCoefficient (liftR φ) 1 =
      poleOne 0 (liftR φ) + poleOne 1 (liftR φ) := by
    change ((firstBoth initial).map _).sum = _
    rw [firstBoth,List.map_append,List.sum_append]
    rfl
  rw [he,Pi.add_apply,Pi.add_apply,poleOne_eq hx hf,poleOne_eq hx hf,
    ← mul_add,← Complex.ofReal_add,mixedTrace,Fin.sum_univ_two]
  rfl

#print axioms spectral_first
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Identify exactly the two retained terms before the higher-order
table. Both calculations distinguish the ordered product from its
adjoint. -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

variable {x : Sample} {φ : ℝ → ℝ} {f g : Expr} {a b : Pair → ℝ}

theorem product_zero (f g : Expr) : productCoefficient 0 f g = f*g := by
  simp [productCoefficient,scale,axes]

theorem adjoint_zero (r : Bool) : adjointCoefficient r 0 = testSymbol r := by
  simp [adjointCoefficient,scale,axes]

theorem sum_one (v : List (Fin 2) → Expr) :
    (∑ t : Fin 1 → Fin 2, v (List.ofFn t)) = ∑ i : Fin 2, v [i] := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm
    (fun t => v (List.ofFn t))]
  simp [List.ofFn_succ,Equiv.funUnique]

theorem product_one (f g : Expr) :
    productCoefficient 1 f g =
      -Complex.I • ∑ i : Fin 2, diff (false,i) f * diff (true,i) g := by
  rw [productCoefficient,sum_one (fun s => axes false s f * axes true s g)]
  simp [scale,axes]

theorem adjoint_one (r : Bool) :
    adjointCoefficient r 1 =
      -Complex.I • ∑ i : Fin 2, diff (true,i) (diff (false,i) (testSymbol r)) := by
  rw [adjointCoefficient,sum_one (fun s => axes true s (axes false s (testSymbol r)))]
  simp [scale,axes]

theorem mul_zero_coeff (s : ℕ → Expr) (w v : Word) :
    coefficients s (.mul w v) 0 = coefficients s w 0 * coefficients s v 0 := by
  rw [coefficients]
  simp [product_zero]

theorem mul_one_coeff (s : ℕ → Expr) (w v : Word) :
    coefficients s (.mul w v) 1 =
      productCoefficient 1 (coefficients s w 0) (coefficients s v 0) +
      coefficients s w 0 * coefficients s v 1 + coefficients s w 1 * coefficients s v 0 := by
  rw [coefficients]
  simp [Finset.sum_range_succ,product_zero]

theorem real_diff (e : Coord) (he : f x = realSymbol a) (ha : ContDiff ℝ ∞ a) :
    diff e f x = realSymbol (dir (direction e) a) := by
  funext z
  rw [diff,he]
  exact congrArg (fun L : Pair →L[ℝ] ℂ => L (direction e))
    (Complex.ofRealCLM.hasFDerivAt.comp z (ha.differentiable (by simp) z).hasFDerivAt).fderiv

theorem adjoint_trace (hx : admissible x) (r : Bool) (z : Pair) :
    adjointCoefficient r 1 x z = -Complex.I * (mixedTrace (testFunction r x) z : ℂ) := by
  have hp (i : Fin 2) :
      diff (false,i) (testSymbol r) x =
        realSymbol (dir (direction (false,i)) (testFunction r x)) :=
    real_diff _ rfl (test_smooth _ hx)
  have hq (i : Fin 2) :=
    real_diff (true,i) (hp i) (dir_smooth (test_smooth r hx) _)
  rw [adjoint_one,Fin.sum_univ_two,mixedTrace,Fin.sum_univ_two]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,hq,Complex.ofReal_add]
  rfl

theorem product_trace (h₁ : f x = realSymbol a) (h₂ : g x = realSymbol b)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (z : Pair) :
    productCoefficient 1 f g x z =
      -Complex.I * (inner ℝ (dp a z) (dx b z) : ℂ) := by
  rw [product_one,Fin.sum_univ_two,PiLp.inner_apply,Fin.sum_univ_two]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply,real_diff _ h₁ ha,
    real_diff _ h₂ hb,realSymbol,Real.inner_apply,Complex.ofReal_mul,Complex.ofReal_add,
    (components ha z 0).2,(components ha z 1).2,(components hb z 0).1,(components hb z 1).1]
  unfold direction
  dsimp

theorem leading (hx : admissible x) (hf : ContDiff ℝ ∞ φ) (w : Word) :
    let A := w.first (φ ∘ reciprocal x.1) x.2.1 x.2.2
    let s := spectralCoefficient (liftR φ)
    ContDiff ℝ ∞ A.principal ∧ coefficients s w 0 x = realSymbol A.principal ∧
      ∀ z, coefficients s w 1 x z = -Complex.I * (A.secondary z : ℂ) := by
  induction w with
  | spectral =>
    refine ⟨hf.comp (q_smooth hx),funext (fun z => chartProfile_principal _ hx z),?_⟩
    intro z
    rw [coefficients,spectral_first hx hf]
    simp only [Word.first,First.profile,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  | input r adj =>
    have hq := test_smooth r hx
    cases adj
    · refine ⟨hq,rfl,?_⟩
      intro z
      simp [coefficients,Word.first]
    refine ⟨hq,?_,fun z => adjoint_trace hx r z⟩
    rw [coefficients,adjoint_zero]
    rfl
  | mul a b ha hb =>
    obtain ⟨ha₁,ha₂,ha₃⟩ := ha
    obtain ⟨hb₁,hb₂,hb₃⟩ := hb
    refine ⟨ha₁.mul hb₁,?_,?_⟩
    · funext z
      rw [mul_zero_coeff,Pi.mul_apply,ha₂,hb₂]
      simp [Word.first,First.product,realSymbol]
    intro z
    rw [mul_one_coeff]
    simp only [Pi.add_apply,Pi.mul_apply,product_trace ha₂ hb₂ ha₁ hb₁ z,ha₂,hb₂,ha₃,hb₃,
      Word.first,First.product,realSymbol,Complex.ofReal_add,Complex.ofReal_mul]
    ring

#print axioms leading
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end


/-! Uniformity of the ordered expansion, with the derivative loss fixed
before choosing any medium or test. Only the single-profile remainder
and the ordinary Taylor estimates enter this step. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff InnerProduct SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {Q : Quantizer} {c C B ε : ℝ} {j d n : ℕ} {x : Sample}

/-- Left product and adjoint estimates in ordinary coordinates.
Use Zworski 4.14 and the finite integration by parts argument in
OrdinarySix.md. The r = 0 case of the product is just boundedness. -/
def LeftTaylor (Q : Quantizer) (d : ℕ) :=
  ∀ n : ℕ, ∀ B > (0:ℝ), ∃ D > (0:ℝ), ∀ ε, InRange ε →
  (∀ r ≤ n, ∀ f g : Expr, ∀ x, Seminorm (d+r+8) B (f x) →
      Seminorm (d+r+8) B (g x) →
      ‖Q ε (f x) * Q ε (g x) -
        poly ε (fun k => Q ε (productCoefficient k f g x)) r‖ ≤ D*ε^r) ∧
  (∀ side x, Seminorm (d+2*n+8) B (testSymbol side x) →
      HasCompactSupport (testSymbol side x) →
      ‖(Q ε (testSymbol side x))† -
        poly ε (fun k => Q ε (adjointCoefficient side k x)) n‖ ≤ D*ε^n)

/-- Target of the separate resolvent argument. This is a proof obligation
for the medium, not an additional external theorem. -/
def profileError (Q : Quantizer) (f : 𝓢(ℝ,ℂ)) (n j : ℕ) :=
  ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B → ∃ D > (0:ℝ),
    ∀ ε, InRange ε → ∀ x, controlled c C B j x →
    ∀ J, IsResolvent x.1 ε J → IsSelfAdjoint J →
    ‖smooth J f - poly ε (fun k => Q ε (spectralCoefficient f k x)) n‖ ≤ D*ε^n

def wordPoly (Q : Quantizer) (f : 𝓢(ℝ,ℂ)) (w : Word) (x : Sample) (ε : ℝ) (n : ℕ) :=
  poly ε (fun k => Q ε (coefficients (spectralCoefficient f) w k x)) n

theorem lower_seminorm {a : Symbol} {D : ℝ} (h : Seminorm j B a)
    (hd : d ≤ j) (hB : B ≤ D) : Seminorm d D a :=
  ⟨h.smooth,fun i hi z => (h.jets i (hi.trans hd) z).trans hB⟩

theorem controlled.lower (h : controlled c C B j x) (hd : d ≤ j) :
    controlled c C B d x :=
  ⟨h.1,⟨h.2.1.smooth,h.2.1.values,fun i hi hi' => h.2.1.jets i hi (hi'.trans hd)⟩,
    h.2.2.1.lower hd le_rfl,h.2.2.2.lower hd le_rfl⟩

theorem word_seminorm (f : 𝓢(ℝ,ℂ)) (w : Word) (hj : d+2*n+8 ≤ j)
    (hc : 0 < c) (hB : 0 < B) (C : ℝ) :
    ∃ D > (0:ℝ), ∀ x, controlled c C B j x → ∀ i < n,
      Seminorm (d+(n-i)+8) D (coefficients (spectralCoefficient f) w i x) := by
  have h (i : Fin n) :
      ∃ D ≥ (0:ℝ), ∀ x, controlled c C B j x →
        Seminorm (d+(n-i.val)+8) D (coefficients (spectralCoefficient f) w i.val x) :=
    (coefficients_jets _ (fun k => (spectral_span f.smooth' k).jets) w i.val).uniform
      (by omega) hc hB C
  choose A hA he using h
  have hs : 0 ≤ ∑ i, A i := Finset.sum_nonneg (fun i _ => hA i)
  refine ⟨(∑ i, A i)+1,by linarith,?_⟩
  intro x hx i hi
  exact lower_seminorm (he ⟨i,hi⟩ x hx) le_rfl
    ((Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ _)).trans
      (le_add_of_nonneg_right one_pos.le))

theorem word_bounded (f : 𝓢(ℝ,ℂ)) (w : Word) (hQ : Products Q)
    (n : ℕ) :
    ∃ k : ℕ, ∀ j ≥ k, ∀ c C B : ℝ, 0 < c → 0 < B →
      ∃ M > (0:ℝ), ∀ ε, InRange ε → ∀ x, controlled c C B j x →
        ‖wordPoly Q f w x ε n‖ ≤ M := by
  obtain ⟨d,D,hD,hcv⟩ := hQ.cv
  refine ⟨d+2*n+8,?_⟩
  intro j hj c C B hc hB
  obtain ⟨A,hA,ha⟩ := word_seminorm f w hj hc hB C
  refine ⟨n*(D*A)+1,by positivity,?_⟩
  intro ε he x hx
  unfold wordPoly poly
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range n, D*A := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg he.1.le _)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ he.1.le he.2)).trans
          (hcv ε he A hA.le _ (lower_seminorm (ha x hx i (Finset.mem_range.mp hi))
            (by omega) le_rfl))
    _ ≤ _ := by simpa using le_add_of_nonneg_right (a := (n:ℝ)*(D*A)) one_pos.le

theorem word_collect (hQ : Linear Q) (he : InRange ε)
    (f : 𝓢(ℝ,ℂ)) (w v : Word) (x : Sample) (n : ℕ) :
    wordPoly Q f (.mul w v) x ε n =
    poly ε (collect (fun i l r => Q ε (productCoefficient r
      (coefficients (spectralCoefficient f) w i)
      (coefficients (spectralCoefficient f) v l) x))) n := by
  obtain ⟨A,hA⟩ := hQ ε he.1
  unfold wordPoly poly
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [coefficients,collect,Finset.sum_apply,hA,map_sum]

theorem input_eq (hL : Left Q) (he : InRange ε) (side : Bool)
    (hx : admissible x) (ha : HasCompactSupport x.2.1) (hb : HasCompactSupport x.2.2) :
    Q ε (testSymbol side x) = action ε (testFunction side x) ∧
    HasCompactSupport (testSymbol side x) := by
  have hk : HasCompactSupport (testSymbol side x) := by
    have ht : HasCompactSupport (testFunction side x) := by
      cases side
      · exact ha
      exact hb
    exact ht.comp_left Complex.ofReal_zero
  refine ⟨?_,hk⟩
  rw [left_identification hL he.1 ((test_jets side false).1 _ hx) hk]
  exact real_left he.1 (testFunction side x)

theorem plain_input (hQ : Linear Q) (he : InRange ε) (side : Bool)
    (f : 𝓢(ℝ,ℂ)) (x : Sample) (hn : 0 < n) :
    wordPoly Q f (.input side false) x ε n = Q ε (testSymbol side x) := by
  obtain ⟨A,hA⟩ := hQ ε he.1
  unfold wordPoly poly
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · simp [coefficients]
  intro i _ hi
  simp [coefficients,hi,hA]

theorem operator_from_poly {X Y : Op} {A D : ℝ}
    (he : InRange ε) (hD : 0 ≤ D) (hX : ‖X-Y‖ ≤ D*ε^n) (hY : ‖Y‖ ≤ A) :
    ‖X‖ ≤ D+A :=
  (norm_le_norm_sub_add X Y).trans (add_le_add
    (hX.trans (mul_le_of_le_one_right hD (pow_le_one₀ he.1.le he.2))) hY)

theorem word_error (hQ : Products Q) (hL : Left Q) (ht : LeftTaylor Q d)
    (f : 𝓢(ℝ,ℂ)) (hn : 0 < n) (hf : profileError Q f n j) (w : Word) :
    ∃ k : ℕ, ∀ p ≥ k, ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B →
      ∃ R > (0:ℝ), ∀ ε, InRange ε → ∀ x, controlled c C B p x →
      HasCompactSupport x.2.1 → HasCompactSupport x.2.2 →
      ∀ J, IsResolvent x.1 ε J → IsSelfAdjoint J →
      ‖w.operator ε (smooth J f) x.2.1 x.2.2 - wordPoly Q f w x ε n‖ ≤ R*ε^n := by
  induction w with
  | spectral =>
    refine ⟨j,?_⟩
    intro p hp c C B hc hC hB
    obtain ⟨R,hR,hr⟩ := hf c C B hc hC hB
    refine ⟨R,hR,?_⟩
    intro ε he x hx _ _ J hJ hs
    simpa only [wordPoly,Word.operator,coefficients] using hr ε he x (hx.lower hp) J hJ hs
  | input side adj =>
    refine ⟨d+2*n+8,?_⟩
    intro p hp c C B hc _ hB
    obtain ⟨A,hA,ha⟩ := (test_jets side adj).uniform
      (j:=p) (N:=d+2*n+8) (by omega) hc hB C
    obtain ⟨R,hR,hr⟩ := ht n (A+1) (by linarith)
    refine ⟨R,hR,?_⟩
    intro ε he x hx ha' hb' J _ _
    obtain ⟨heq,hk⟩ := input_eq hL he side hx.1 ha' hb'
    cases adj
    · rw [plain_input hQ.linear he side f x hn,heq]
      change ‖action ε (testFunction side x) - action ε (testFunction side x)‖ ≤ _
      rw [sub_self,norm_zero]
      exact mul_nonneg hR.le (pow_nonneg he.1.le _)
    have h := (hr ε he).2 side x
      (lower_seminorm (ha x hx) le_rfl (le_add_of_nonneg_right one_pos.le)) hk
    rw [heq] at h
    simpa only [wordPoly,Word.operator,coefficients,if_true,testFunction] using h
  | mul w v ihw ihv =>
    obtain ⟨k,hk⟩ := ihw
    obtain ⟨l,hl⟩ := ihv
    obtain ⟨i,hi⟩ := word_bounded f w hQ n
    obtain ⟨o,ho⟩ := word_bounded f v hQ n
    refine ⟨max (max k l) (max (max i o) (d+2*n+8)),?_⟩
    intro p hp c C B hc hC hB
    obtain ⟨R,hR,hr⟩ := hk p (by omega) c C B hc hC hB
    obtain ⟨S,hS,hs⟩ := hl p (by omega) c C B hc hC hB
    obtain ⟨M,hM,hm⟩ := hi p (by omega) c C B hc hB
    obtain ⟨P,hP,hp'⟩ := ho p (by omega) c C B hc hB
    obtain ⟨A,hA,ha⟩ := word_seminorm f w (j:=p) (n:=n) (d:=d) (by omega) hc hB C
    obtain ⟨F,hF,hf'⟩ := word_seminorm f v (j:=p) (n:=n) (d:=d) (by omega) hc hB C
    obtain ⟨K,hK,hprod⟩ := ht n (max A F) (hA.trans_le (le_max_left _ _))
    refine ⟨R*(S+P)+M*S+(n:ℝ)^2*K,by positivity,?_⟩
    intro ε he x hx ha' hb' J hJ hs'
    have hX := hr ε he x hx ha' hb' J hJ hs'
    have hY := hs ε he x hx ha' hb' J hJ hs'
    have hP' := operator_from_poly he hS.le hY (hp' ε he x hx)
    rw [Word.operator,word_collect hQ.linear he]
    refine ordered_product_error ⟨he.1.le,he.2⟩ hK.le hM.le hS.le _ _ _ _ _ _
      hX hY (hm ε he x hx) hP' ?_
    intro a ia b ib
    exact (hprod ε he).1 (n-a-b) (by omega) _ _ x
      (lower_seminorm (ha x hx a ia) (by omega) (le_max_left _ _))
      (lower_seminorm (hf' x hx b ib) (by omega) (le_max_right _ _))

theorem six_of_profile_error (hQ : Products Q) (hL : Left Q) (ht : LeftTaylor Q d)
    (hp : ∀ f : 𝓢(ℝ,ℂ), HasCompactSupport (f : ℝ → ℂ) →
      ∀ n : ℕ, 0 < n → ∃ j, profileError Q f n j) : OrderedFormula := by
  apply ordinary_of_compact
  intro w hw f hk hf L N
  obtain ⟨j,hj⟩ := hp f hk (L+2) (by omega)
  obtain ⟨k,hr⟩ := word_error hQ hL ht f (n:=L+2) (by omega) hj w
  have hw' := hw
  obtain ⟨M,g,hg,hu⟩ := explicit_symbols f.smooth' hw' L N
  refine ⟨k,M,g,?_⟩
  intro c C B hc hC hB
  obtain ⟨D,hD,hd⟩ := hr k le_rfl c C B hc hC hB
  refine ⟨hg c C hc,D,hD,?_⟩
  intro ε he m hm J hJ hs a b ha ha' hb hb' ja jb
  let x : Sample := (m,a,b)
  have hx : controlled c C B k x :=
    ⟨⟨hm.smooth,fun t => hc.trans_le (hm.values t).1,ha,hb⟩,hm,ja,jb⟩
  let u := fun i => coefficients (spectralCoefficient f) w i x
  refine ⟨fun i => u (i+2),hu x hx.1 ha' hb',?_⟩
  have heq : liftR (fun t => (f t).re) = f := by
    funext t
    apply Complex.ext
    · rfl
    have hi := congrArg Complex.im (hf t)
    change -(f t).im = (f t).im at hi
    change (0:ℝ) = (f t).im
    linarith
  have hφ : ContDiff ℝ ∞ (fun t => (f t).re) := Complex.reCLM.contDiff.comp f.smooth'
  have h₀ := leading hx.1 hφ w
  dsimp only at h₀
  rw [heq] at h₀
  have hsmooth (i : ℕ) (_ : i < L+2) : ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i) :=
    ⟨(coefficients_jets _ (fun r => (spectral_span f.smooth' r).jets) w i).1 x hx.1,
      coefficients_compact _ hw' ha' hb' i⟩
  have h := hd ε he x hx ha' hb' J hJ hs
  unfold wordPoly at h
  rw [leading_polynomial hL he.1 u (w.first ((fun t => (f t).re) ∘ reciprocal m) a b)
    L h₀.2.1 h₀.2.2 hsmooth] at h
  exact h

#print axioms six_of_profile_error
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end



/-! Uniform non-real resolvent estimates on the full phase space. -/
noncomputable section
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {j a k p d N E : ℕ} {c C B R : ℝ} {r : Pole} {x : Sample} {z : ℂ}

def Pole.step₀ (r : Pole) (e : Coord) : Pole :=
  ⟨r.power,r.index,diff e r.coeff⟩

def Pole.step₁ (r : Pole) (e : Coord) : Pole :=
  ⟨r.power,r.index+1,
    scalar (fun _ => ((r.index+1:ℕ):ℂ)) * (diff e (scalar qchart) * r.coeff)⟩

theorem Pole.step₀_span (hr : spanInverse j a r.coeff) (e : Coord) :
    spanInverse j (a+dxSlots e) (r.step₀ e).coeff := by
  obtain ⟨u,i⟩ := e
  cases u
  · exact hr.dp i
  exact hr.dx i

theorem Pole.step₁_span (hr : spanInverse j a r.coeff) (e : Coord) :
    spanInverse j (a+dxSlots e) (r.step₁ e).coeff := by
  apply spanInverse.scale _ (regular.const _)
  obtain ⟨u,i⟩ := e
  cases u
  · exact (hr.scale (qchart_regular.drift (0,axis i))).congr (fun x hx => by
      funext y
      simp only [Pi.mul_apply,scalar_p qchart_regular hx]
      rfl)
  exact ((hr.chain i).scale (qchart_regular.drift (1,0))).congr (fun x hx => by
    funext y
    simp only [Pi.mul_apply,scalar_x qchart_regular hx,firstLetter_eq,scalar,Function.comp_apply]
    ring)

theorem Pole.smooth (hr : spanInverse j a r.coeff) (hz : z.im ≠ 0) (hx : admissible x) :
    ContDiff ℝ ∞ (r.value z x) := by
  have h : ContDiff ℝ ∞ (fun y => z - scalar qchart x y) :=
    contDiff_const.sub (qchart_regular.smooth x hx)
  have h₁ : ContDiff ℝ ∞ (fun y => (z - scalar qchart x y)^(r.index+1)) := h.pow _
  have h₂ := h₁.inv (fun y => pow_ne_zero _ (qchart_nonreal hz (base x y)))
  unfold Pole.value
  simp only [div_eq_mul_inv]
  exact (contDiff_const.mul h₂).mul (hr.smooth x hx)

theorem Pole.derivative (hr : spanInverse j a r.coeff) (hz : z.im ≠ 0)
    (hx : admissible x) (e : Coord) :
    diff e (r.value z) x = (r.step₀ e).value z x + (r.step₁ e).value z x := by
  funext y
  have hu := ((qchart_regular.smooth x hx).differentiable (by simp) y).hasFDerivAt
  have hv := ((poleKernel_deriv z _ r.power r.index (qchart_nonreal hz (base x y))).hasFDerivAt.restrictScalars ℝ).comp y hu
  have h := hv.mul ((hr.smooth x hx).differentiable (by simp) y).hasFDerivAt
  change fderiv ℝ ((poleKernel z r.power r.index ∘ scalar qchart x) * r.coeff x) y
    (direction e) = _
  rw [h.fderiv]
  simp only [Pole.step₀,Pole.step₁,Pole.value,Pi.add_apply,Pi.mul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul,Function.comp_apply,scalar,poleKernel,diff]
  ring

def strip (R : ℝ) (z : ℂ) : Prop := ‖z‖ ≤ R ∧ 0 < |z.im| ∧ |z.im| ≤ 1

theorem weighted_pole (hR : 1 ≤ R) (hz : strip R z) (y : Chart)
    (l p E : ℕ) (he : p+1 ≤ E) :
    |z.im|^E * ‖poleKernel z l p (qchart y)‖ ≤ R^l := by
  have hi := hz.2.1
  have hq : |z.im| ≤ ‖z-qchart y‖ := by
    simpa [qchart] using Complex.abs_im_le_norm (z-qchart y)
  have h := (pow_le_pow_of_le_one hi.le hz.2.2 he).trans
    (pow_le_pow_left₀ hi.le hq (p+1))
  rw [poleKernel,norm_div,norm_pow,norm_pow,← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos (hi.trans_le hq) _)).mpr
  rw [mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.1 _) h (pow_nonneg hi.le _)
    (pow_nonneg (zero_le_one.trans hR) _)

theorem partial_pole (t : Fin k → Coord) (hr : spanInverse j a r.coeff)
    (hp : r.index+1+k ≤ E) (hd : 2*j+a+k ≤ d) (hc : 0 < c) (hB : 0 < B)
    (hR : 1 ≤ R) (C : ℝ) :
    ∃ D : ℝ, ∀ z, strip R z → ∀ x, controlled c C B d x → ∀ y,
      |z.im|^E * ‖partialAt t (r.value z) x y‖ ≤ D := by
  induction k generalizing r a with
  | zero =>
    obtain ⟨D,hD⟩ := (hr.coordinate 0).uniform (j:=d) (by omega) hc hB C
    refine ⟨R^r.power * |D|,?_⟩
    intro z hz x hx y
    change |z.im|^E * ‖poleKernel z r.power r.index (qchart (base x y)) * r.coeff x y‖ ≤ _
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul (weighted_pole hR hz _ _ _ _ hp)
      ((hD x hx y).trans (le_abs_self _)) (norm_nonneg _)
      (pow_nonneg (zero_le_one.trans hR) _)
  | succ k ih =>
    let s := Fin.init t
    let e := t (Fin.last k)
    have ht : t = (Fin.snoc s e : Fin (k+1) → Coord) := (Fin.snoc_init_self t).symm
    have he : dxSlots e ≤ 1 := by simp [dxSlots]; split <;> omega
    obtain ⟨D,hD⟩ := ih s (Pole.step₀_span hr e) (by simp only [Pole.step₀]; omega) (by omega)
    obtain ⟨F,hF⟩ := ih s (Pole.step₁_span hr e) (by simp only [Pole.step₁]; omega) (by omega)
    refine ⟨D+F,?_⟩
    intro z hz x hx y
    have hn := abs_pos.mp hz.2.1
    have h₀ := Pole.smooth (Pole.step₀_span hr e) hn hx.1
    have h₁ := Pole.smooth (Pole.step₁_span hr e) hn hx.1
    have eq : partialAt t (r.value z) x =
        partialAt s ((r.step₀ e).value z) x + partialAt s ((r.step₁ e).value z) x := by
      rw [ht,partial_snoc s e (Pole.smooth hr hn hx.1),← partial_add s h₀ h₁]
      funext u
      unfold partialAt
      rw [Pole.derivative hr hn hx.1,Pi.add_apply]
    rw [eq,Pi.add_apply]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hz.2.1.le _)).trans
    rw [mul_add]
    exact add_le_add (hD z hz x hx y) (hF z hz x hx y)

theorem pole_order (k : ℕ) (hr : spanInverse j a r.coeff)
    (hp : r.index+1+k ≤ E) (hd : 2*j+a+k ≤ d) (hc : 0 < c) (hB : 0 < B)
    (hR : 1 ≤ R) (C : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ z, strip R z → ∀ x, controlled c C B d x → ∀ y,
      ‖iteratedFDeriv ℝ k (r.value z x) y‖ ≤ D / |z.im|^E := by
  choose A hA using fun t : Fin k → Coord => partial_pole t hr hp hd hc hB hR C
  refine ⟨∑ t, |A t|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro z hz x hx y
  have hi := hz.2.1
  apply ContinuousMultilinearMap.opNorm_le_bound
    (div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (pow_nonneg hi.le _))
  intro v
  rw [contract,Finset.sum_div,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro t _
  rw [norm_mul,Complex.norm_real,norm_prod]
  refine mul_le_mul ?_
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => readCoord_le _ _))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (div_nonneg (abs_nonneg _) (pow_nonneg hi.le _))
  apply (le_div_iff₀ (pow_pos hi _)).mpr
  rw [mul_comm]
  exact (hA t z hz x hx y).trans (le_abs_self _)

theorem pole_seminorm (N : ℕ) (hr : spanInverse j a r.coeff)
    (hp : r.index+1+N ≤ E) (hd : 2*j+a+N ≤ d) (hc : 0 < c) (hB : 0 < B)
    (hR : 1 ≤ R) (C : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ z, strip R z → ∀ x, controlled c C B d x →
      Seminorm N (D / |z.im|^E) (r.value z x) := by
  have h (i : Fin (N+1)) :
      ∃ D ≥ (0:ℝ), ∀ z, strip R z → ∀ x, controlled c C B d x → ∀ y,
        ‖iteratedFDeriv ℝ i.val (r.value z x) y‖ ≤ D / |z.im|^E :=
    pole_order i.val hr (by omega) (by omega) hc hB hR C
  choose A hA he using h
  refine ⟨∑ i, A i,Finset.sum_nonneg (fun i _ => hA i),?_⟩
  intro z hz x hx
  refine ⟨Pole.smooth hr (abs_pos.mp hz.2.1) hx.1,?_⟩
  intro k hk y
  exact (he ⟨k,by omega⟩ z hz x hx y).trans
    (div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ _))
      (pow_nonneg hz.2.1.le _))

theorem seminorm_add {A F : ℝ} {u v : Symbol} (hu : Seminorm N A u) (hv : Seminorm N F v) :
    Seminorm N (A+F) (u+v) := by
  refine ⟨hu.smooth.add hv.smooth,?_⟩
  intro k hk y
  have h₁ := contDiff_infty.mp hu.smooth k
  have h₂ := contDiff_infty.mp hv.smooth k
  rw [iteratedFDeriv_add h₁ h₂]
  exact (norm_add_le _ _).trans (add_le_add (hu.jets k hk y) (hv.jets k hk y))

theorem band_seminorm {b : Band} (N : ℕ) (hb : valid j a b)
    (hp : 2*j+a+1+N ≤ E) (hd : 2*j+a+N ≤ d) (hc : 0 < c) (hB : 0 < B)
    (hR : 1 ≤ R) (C : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ z, strip R z → ∀ x, controlled c C B d x →
      Seminorm N (D / |z.im|^E) (bandValue b z x) := by
  induction b with
  | nil =>
    refine ⟨0,le_rfl,?_⟩
    intro z hz x hx
    refine ⟨contDiff_const,?_⟩
    intro k hk y
    simp [bandValue]
  | cons r b ih =>
    have ht := hb r (by simp)
    obtain ⟨D,hD,h₁⟩ := pole_seminorm N ht.1 (E:=E) (by have := ht.2.2.2; omega)
      hd hc hB hR C
    obtain ⟨F,hF,h₂⟩ := ih (fun u hu => hb u (List.mem_cons_of_mem _ hu))
    refine ⟨D+F,add_nonneg hD hF,?_⟩
    intro z hz x hx
    rw [add_div]
    exact seminorm_add (h₁ z hz x hx) (h₂ z hz x hx)

theorem valid.scale {b : Band} {l : Chart → ℂ} (h : valid j a b) (hl : regular l) :
    valid j a (b.map (fun r => { r with coeff := scalar l * r.coeff })) := by
  intro u hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact ⟨(h r hr).1.scale hl,(h r hr).2⟩

theorem band_scale (b : Band) (l : Chart → ℂ) (z : ℂ) :
    bandValue (b.map (fun r => { r with coeff := scalar l * r.coeff })) z =
      scalar l * bandValue b z := by
  induction b with
  | nil => simp [bandValue]
  | cons r b ih =>
    change ({r with coeff := scalar l * r.coeff} : Pole).value z +
      bandValue (b.map (fun r => { r with coeff := scalar l * r.coeff })) z =
      scalar l * (r.value z + bandValue b z)
    rw [ih,mul_add]
    congr 1
    funext x y
    simp only [Pi.mul_apply,Pole.value]
    ring

theorem band_scaled_seminorm {b : Band} {l : Chart → ℂ} (N : ℕ)
    (hb : valid j a b) (hl : regular l)
    (hp : 2*j+a+1+N ≤ E) (hd : 2*j+a+N ≤ d) (hc : 0 < c) (hB : 0 < B)
    (hR : 1 ≤ R) (C : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ z, strip R z → ∀ x, controlled c C B d x →
      Seminorm N (D / |z.im|^E) (scalar l x * bandValue b z x) := by
  obtain ⟨D,hD,h⟩ := band_seminorm N (hb.scale hl) hp hd hc hB hR C
  refine ⟨D,hD,?_⟩
  intro z hz x hx
  simpa only [band_scale,Pi.mul_apply] using h z hz x hx

#print axioms band_scaled_seminorm
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end


noncomputable section
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {j a k p d N E n : ℕ} {c C B R ε : ℝ} {x : Sample} {z : ℂ} {Q : Quantizer}
  {J : Op} {b : Band}

def tPower (j : ℕ) (y : Chart) := (y.2.1:ℂ)^j
def invFactor (j : ℕ) (y : Chart) := tPower j y / quotient y

theorem tPower_regular (j : ℕ) : regular (tPower j) := by
  intro c C hc y hy
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd.fst).pow _

theorem quotient_ne {y : Chart} (hc : 0 < c) (hy : y ∈ box c C) :
    quotient y ≠ 0 := by
  have h := div_pos (hc.trans_le hy.1.1) (denom_pos hc hy)
  unfold quotient
  exact_mod_cast h.ne'

theorem invFactor_regular (j : ℕ) : regular (invFactor j) := by
  intro c C hc y hy
  unfold invFactor
  simp only [div_eq_mul_inv]
  exact (tPower_regular j c C hc y hy).mul
    ((quotient_regular c C hc y hy).inv (quotient_ne hc hy))

/-- Multiply the normalized inverse coefficient by a₀. -/
def recovered (j : ℕ) (b : Band) (z : ℂ) : Expr :=
  z • (scalar (invFactor j) * bandValue b z) +
  (-1:ℂ) • (scalar (invFactor j * qchart) * bandValue b z)

theorem recovered_apply (j : ℕ) (b : Band) (z : ℂ) (x : Sample) (y : Pair) :
    recovered j b z x y =
      invFactor j (base x y) * (z-qchart (base x y)) * bandValue b z x y := by
  simp only [recovered,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,scalar,Function.comp_apply,smul_eq_mul]
  ring

theorem seminorm_scalar {D : ℝ} {u : Symbol} (hu : Seminorm N D u)
    (hD : 0 ≤ D) (hz : ‖z‖ ≤ R) : Seminorm N (R*D) (z • u) := by
  refine ⟨hu.smooth.const_smul z,?_⟩
  intro k hk y
  have h₁ := contDiff_infty.mp hu.smooth k
  rw [iteratedFDeriv_const_smul_apply (h₁.contDiffAt (x:=y)),norm_smul]
  exact mul_le_mul hz (hu.jets k hk y) (norm_nonneg _) ((norm_nonneg _).trans hz)

theorem recovered_seminorm (N : ℕ) (hb : valid j 0 b)
    (hp : 2*j+1+N ≤ E) (hd : 2*j+N ≤ d) (hc : 0 < c) (hB : 0 < B)
    (hR : 1 ≤ R) (C : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ z, strip R z → ∀ x, controlled c C B d x →
      Seminorm N (D / |z.im|^E) (recovered j b z x) := by
  obtain ⟨D,hD,ht⟩ := band_scaled_seminorm N hb (invFactor_regular j) hp hd hc hB hR C
  obtain ⟨F,hF,hv⟩ := band_scaled_seminorm N hb ((invFactor_regular j).mul qchart_regular)
    hp hd hc hB hR C
  have hR' : 0 ≤ R := zero_le_one.trans hR
  refine ⟨R*D+R*F,by positivity,?_⟩
  intro z hz x hx
  rw [add_div,mul_div_assoc,mul_div_assoc]
  exact seminorm_add
    (seminorm_scalar (ht z hz x hx) (div_nonneg hD (by positivity)) hz.1)
    (seminorm_scalar (hv z hz x hx) (div_nonneg hF (by positivity))
      (show ‖(-1:ℂ)‖ ≤ R by simpa))

def inverseSym (z : ℂ) (x : Sample) (j : ℕ) :=
  scalar (tPower (j+2)) x * bandValue (bands j) z x
def mainSym (z : ℂ) (x : Sample) (j : ℕ) := recovered j (bands j) z x
def firstSym (z : ℂ) (x : Sample) (j : ℕ) :=
  -recovered (j+1) (firstBoth (bands j)) z x
def secondSym (z : ℂ) (x : Sample) (j : ℕ) :=
  -recovered (j+2) (secondBoth (bands j)) z x

def Bop (Q : Quantizer) (ε : ℝ) (z : ℂ) (x : Sample) := Q ε ∘ inverseSym z x
def Fop (Q : Quantizer) (ε : ℝ) (z : ℂ) (x : Sample) := Q ε ∘ mainSym z x
def Gop (Q : Quantizer) (ε : ℝ) (z : ℂ) (x : Sample) := Q ε ∘ firstSym z x
def Hop (Q : Quantizer) (ε : ℝ) (z : ℂ) (x : Sample) := Q ε ∘ secondSym z x

theorem main_zero (hx : admissible x) (hz : z.im ≠ 0) :
    mainSym z x 0 = fun _ => 1 := by
  funext y
  have hq : quotient (base x y) ≠ 0 := quotient_ne (hx.2.1 y.1)
    (chart_mem (show x.1 y.1 ∈ Icc (x.1 y.1) (x.1 y.1) from ⟨le_rfl,le_rfl⟩) y.2)
  have hs := qchart_nonreal hz (base x y)
  rw [mainSym,recovered_apply,bands]
  simp only [initial,bandValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Pole.value,invFactor,tPower,scalar,Function.comp_apply,pow_zero,Nat.zero_add,pow_one]
  field_simp

theorem main_succ (hQ : Linear Q) (he : InRange ε) (z : ℂ) (x : Sample) (j : ℕ) :
    Fop Q ε z x (j+1) = -diagonal (Gop Q ε z x) (Hop Q ε z x) j := by
  obtain ⟨A,hA⟩ := hQ ε he.1
  cases j with
  | zero =>
    simp only [Fop,Gop,Function.comp_apply,diagonal,mainSym,firstSym,bands,hA,map_neg,neg_neg]
  | succ j =>
    have hm : mainSym z x (j+2) = -firstSym z x (j+1) + -secondSym z x j := by
      funext y
      simp only [mainSym,firstSym,secondSym,neg_neg,Pi.add_apply,recovered_apply,
        bands,band_append]
      ring
    simp only [Fop,Gop,Hop,Function.comp_apply,diagonal,hm,hA,map_add,map_neg]
    abel

theorem recovered_cv (hQ : Products Q) :
    ∃ N : ℕ, ∀ n d E : ℕ, 2*n+5+N ≤ E → 2*n+4+N ≤ d →
    ∀ c C B R : ℝ, 0 < c → 0 < B → 1 ≤ R →
    ∀ j ≤ n+2, ∀ b, valid j 0 b →
    ∃ D ≥ (0:ℝ), ∀ ε, InRange ε → ∀ z, strip R z → ∀ x, controlled c C B d x →
      ‖Q ε (-recovered j b z x)‖ ≤ D / |z.im|^E := by
  obtain ⟨N,F,hF,hcv⟩ := hQ.cv
  refine ⟨N,?_⟩
  intro n d E hp hd c C B R hc hB hR j hj b hb
  obtain ⟨D,hD,h⟩ := recovered_seminorm N hb (E:=E) (d:=d) (by omega) (by omega) hc hB hR C
  refine ⟨F*D,mul_nonneg hF.le hD,?_⟩
  intro ε he z hz x hx
  obtain ⟨A,hA⟩ := hQ.linear ε he.1
  rw [hA,map_neg,norm_neg,← hA,mul_div_assoc]
  exact hcv ε he _ (div_nonneg hD (by positivity)) _ (h z hz x hx)

theorem terminal_bound (hQ : Products Q) :
    ∃ N : ℕ, ∀ n d E : ℕ, 2*n+5+N ≤ E → 2*n+4+N ≤ d →
    ∀ c C B R : ℝ, 0 < c → 0 < B → 1 ≤ R →
    ∃ D ≥ (0:ℝ), ∀ ε, InRange ε → ∀ z, strip R z → ∀ x, controlled c C B d x →
      ‖diagonal (Gop Q ε z x) (Hop Q ε z x) n + ε • Hop Q ε z x n‖ ≤ D / |z.im|^E := by
  obtain ⟨N,h⟩ := recovered_cv hQ
  refine ⟨N,?_⟩
  intro n d E hp hd c C B R hc hB hR
  have h₀ := h n d E hp hd c C B R hc hB hR
  have hg := valid_bands n
  obtain ⟨D,hD,h₁⟩ := h₀ (n+1) (by omega) (firstBoth (bands n))
    ((hg.first 0).add (hg.first 1))
  obtain ⟨F,hF,h₂⟩ := h₀ (n+2) le_rfl (secondBoth (bands n))
    ((hg.second 0).add (hg.second 1))
  have h' := valid_bands (n-1)
  obtain ⟨A,hA,h₃⟩ := h₀ (n-1+2) (by omega) (secondBoth (bands (n-1)))
    ((h'.second 0).add (h'.second 1))
  refine ⟨D+A+F,by positivity,?_⟩
  intro ε he z hz x hx
  rw [add_div,add_div]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hu : ‖Gop Q ε z x n‖ ≤ D / |z.im|^E := h₁ ε he z hz x hx
    have hv : ‖Hop Q ε z x (n-1)‖ ≤ A / |z.im|^E := h₃ ε he z hz x hx
    cases n with
    | zero => exact hu.trans (le_add_of_nonneg_right (div_nonneg hA (by positivity)))
    | succ k => exact (norm_add_le _ _).trans (add_le_add hu hv)
  rw [norm_smul,Real.norm_of_nonneg he.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) he.2).trans (h₂ ε he z hz x hx)

def rowGraph (Q : Quantizer) (ε : ℝ) (z : ℂ) (x : Sample) (j : ℕ) :=
  ∀ v, Graph x.1 ε (Bop Q ε z x j v)
    (z⁻¹ • (row ε (Fop Q ε z x) (Gop Q ε z x) (Hop Q ε z x) j v +
    Bop Q ε z x j v) - Bop Q ε z x j v)

/-- Weighted norm estimate of the exact Cauchy remainder. -/
theorem terminal_error (hQ : Products Q) (hL : Left Q) :
    ∃ N : ℕ, ∀ n d E : ℕ, 2*n+5+N ≤ E → 2*n+4+N ≤ d →
    ∀ c C B R : ℝ, 0 < c → 0 < B → 1 ≤ R →
    ∃ D ≥ (0:ℝ), ∀ ε, InRange ε → ∀ z, strip R z → ∀ x, controlled c C B d x →
    ∀ J, IsResolvent x.1 ε J → IsSelfAdjoint J →
    (∀ j < n+1, rowGraph Q ε z x j) →
    ‖z⁻¹ • ((1:Op)+poly ε (Bop Q ε z x) (n+1)) - cauchy J z‖ ≤
      D * ε^(n+1) / |z.im|^(E+2) := by
  obtain ⟨N,h⟩ := terminal_bound hQ
  refine ⟨N,?_⟩
  intro n d E hp hd c C B R hc hB hR
  obtain ⟨D,hD,ht⟩ := h n d E hp hd c C B R hc hB hR
  refine ⟨D,hD,?_⟩
  intro ε he z hz x hx J hJ hs hg
  have hn := abs_pos.mp hz.2.1
  have h₀ : Fop Q ε z x 0 = 1 := by
    rw [Fop,Function.comp_apply,main_zero hx.1 hn,hL.one he.1]
  apply (inverse_remainder _ _ _ _ n hJ hs hn h₀ (fun j _ => main_succ hQ.linear he z x j)
    hg).trans
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg he.1.le _)]
  have hi := hz.2.1
  have hε := he.1
  calc
    _ ≤ |z.im|⁻¹ * (|z.im|⁻¹ * (1*(ε^(n+1)*(D / |z.im|^E)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (contraction hJ)
        (mul_le_mul_of_nonneg_left (ht ε he z hz x hx) (pow_nonneg he.1.le _))
        (by positivity) zero_le_one
    _ = _ := by rw [pow_add _ E]; field_simp <;> ring

#print axioms terminal_error
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end


noncomputable section
open Set MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev Zone (R : ℝ) := {z : ℂ // strip R z}
variable {R C : ℝ} {E : ℕ} {J : Op} {μ : Measure (Zone R)}
  {f : 𝓢(ℝ,ℂ)} {wei : Zone R → ℂ}

def greenKernel (wei : Zone R → ℂ) (z : Zone R) (t : ℂ) :=
  wei z * ((z:ℂ)-t)⁻¹

/-- Scalar classical Cauchy–Green. Take the almost analytic extension
of order E+1, supported in |Im z| ≤ 1. Restrict area measure to this
bounded support off the real axis and absorb -1/π in wei. The identity
applies to the extension multiplied by z^l (a holomorphic factor). -/
def ScalarGreen :=
  ∀ f : 𝓢(ℝ,ℂ), HasCompactSupport (f : ℝ → ℂ) → ∀ E : ℕ, 0 < E →
    ∃ R ≥ (1:ℝ), ∃ μ : Measure (Zone R), IsFiniteMeasure μ ∧
    ∃ wei : Zone R → ℂ, Continuous wei ∧ ∃ C > (0:ℝ),
    (∀ z, ‖wei z‖ ≤ C * |(z:ℂ).im|^E) ∧
    ∀ l p : ℕ, p < E → ∀ t : ℝ,
      (∫ z, wei z * poleKernel (z:ℂ) l p (t:ℂ) ∂μ) =
        iteratedDeriv p (fun s : ℝ => (s:ℂ)^l*f s) t / (p.factorial : ℂ)

theorem zone_distance (z : Zone R) (hs : IsSelfAdjoint J)
    {t : ℂ} (ht : t ∈ spectrum ℂ J) : (z:ℂ)-t ≠ 0 :=
  norm_pos_iff.mp (z.2.2.1.trans_le (spectrum_distance hs ht))

theorem green_cfc (hs : IsSelfAdjoint J) (z : Zone R) :
    cfc (greenKernel wei z) J = wei z • cauchy J (z:ℂ) := by
  unfold greenKernel cauchy
  rw [cfc_const_mul _ (fun t : ℂ => ((z:ℂ)-t)⁻¹) J
    ((continuous_const.sub continuous_id).continuousOn.inv₀
      (fun _ ht => zone_distance z hs ht))]

theorem green_formula [IsFiniteMeasure μ] (hs : IsSelfAdjoint J) (he : 0 < E)
    (hw : Continuous wei) (hc : 0 < C) (hb : ∀ z, ‖wei z‖ ≤ C * |(z:ℂ).im|^E)
    (hg : ∀ l p : ℕ, p < E → ∀ t : ℝ,
      (∫ z, wei z * poleKernel (z:ℂ) l p (t:ℂ) ∂μ) =
        iteratedDeriv p (fun s : ℝ => (s:ℂ)^l*f s) t / (p.factorial : ℂ)) :
    Integrable (fun z => wei z • cauchy J (z:ℂ)) μ ∧
    smooth J f = ∫ z, wei z • cauchy J (z:ℂ) ∂μ := by
  have hcont : ContinuousOn (Function.uncurry (greenKernel wei)) (univ ×ˢ spectrum ℂ J) := by
    exact (hw.comp continuous_fst).continuousOn.mul
      (((continuous_subtype_val.comp continuous_fst).sub continuous_snd).continuousOn.inv₀
        (fun z hz => zone_distance z.1 hs hz.2))
  have hbound : ∀ᵐ z ∂μ, ∀ t ∈ spectrum ℂ J, ‖greenKernel wei z t‖ ≤ C := by
    filter_upwards with z t ht
    rw [greenKernel,norm_mul,norm_inv,← div_eq_mul_inv]
    apply (div_le_iff₀ (norm_pos_iff.mpr (zone_distance z hs ht))).mpr
    apply (hb z).trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact (pow_le_of_le_one z.2.2.1.le z.2.2.2 (Nat.ne_of_gt he)).trans (spectrum_distance hs ht)
  have hi : HasFiniteIntegral (fun _ : Zone R => C) μ := (integrable_const _).hasFiniteIntegral
  have h₁ := integrable_cfc (greenKernel wei) _ J hcont hbound hi hs.isStarNormal
  have h₂ := cfc_integral (greenKernel wei) _ J hcont hbound hi hs.isStarNormal
  simp only [green_cfc hs] at h₁ h₂
  refine ⟨h₁,?_⟩
  rw [← h₂,smooth]
  apply cfc_congr
  intro t ht
  have h := hg 0 0 he t.re
  have heq : (fun z => greenKernel wei z t) =
      fun z => wei z * poleKernel (z:ℂ) 0 0 (t.re:ℂ) := by
    funext z
    simp only [greenKernel,poleKernel,← hs.mem_spectrum_eq_re ht,
      pow_zero,zero_add,pow_one,one_div]
  change f t.re = ∫ z : Zone R, greenKernel wei z t ∂μ
  rw [heq]
  simpa using h.symm

#print axioms green_formula
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end
