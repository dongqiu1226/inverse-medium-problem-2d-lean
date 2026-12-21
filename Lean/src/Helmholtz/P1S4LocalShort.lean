import Helmholtz.P1S4DTruncate
import Helmholtz.P1S4SliceCut
import Helmholtz.P1S4NormTrack
import Helmholtz.P1S4Spatial
import Helmholtz.P1S4Bounded
import Helmholtz.P1ShortJoin
import Helmholtz.P1S4TrackCharts

/-! Lemmas 4.2 and 4.4, C. Transport the adjoint local
operator exactly to an ordinary propagation experiment. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile Helmholtz.P1S4Resolvent
open scoped InnerProduct Real
namespace Helmholtz.P1S4Local

variable {R D κ : ℝ} {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b : Symbol}

def experiment (m : ℝ → Plane → ℝ) (b : Symbol) (χ : ℝ → ℝ)
    (p : Track R D) (κ e t : ℝ) : Op :=
  truncate 0 κ * operator (medium m p) χ e t * (gate (p e) b κ e)†

theorem conjugate_product (F : Op ≃⋆ₐ[ℂ] Op) {X Y Z V X' Y' Z' V' : Op}
    (hX : F X = X') (hY : F Y = Y') (hZ : F Z = Z') (hV : F V = V')
    (hs : X'† = X') : F ((Y * (Z * V) * X)†) = X' * (V'†) * (Y' * Z')† := by
  rw [← star_eq_adjoint] at hs
  simp only [← star_eq_adjoint,map_star,map_mul,hX,hY,hZ,hV,star_mul,hs,mul_assoc]

theorem transport {a : Plane → ℝ} {L e : ℝ} {x y u : Plane}
    (hL : 0 < L) (he : 0 < e) (hx : y+L • u = x) (hb : Pure b) (H : Profile χ)
    (hk : 0 < κ)
    (h₁ : IsResolvent a (e*L) (P1S4Resolvent.resolvent a (e*L)) ∧
      IsSelfAdjoint (P1S4Resolvent.resolvent a (e*L)))
    (h₂ : IsResolvent (zoom a y L) e (P1S4Resolvent.resolvent (zoom a y L) e) ∧
      IsSelfAdjoint (P1S4Resolvent.resolvent (zoom a y L) e)) (t : ℝ) :
    (unit y hL).conjStarAlgEquiv ((localOp (projection b (e*L) x *
      P1S4Calculus.propagator (P1S4Resolvent.resolvent a (e*L)) χ (e*L) (L*(-t)))
      x y (κ*L))†) =
    truncate 0 κ * P1S4Calculus.propagator
      (P1S4Resolvent.resolvent (zoom a y L) e) χ e t * (truncate u κ * projection b e x)† := by
  have h₃ := unit_wave y hL he H h₁.1 h₂.1 h₁.2 h₂.2 (-t)
  have h₄ := unit_project y x hL he hb
  have h₅ := unit_cutoff y u hL hk
  have h₆ := unit_cutoff y 0 hL hk
  rw [hx] at h₅
  rw [smul_zero,add_zero] at h₆
  have h := conjugate_product _ h₆ h₅ h₄ h₃ (cutoff_mult hk 0).selfAdjoint
  exact h.trans (congrArg (fun A : Op => truncate 0 κ * A * (truncate u κ * projection b e x)†)
    (wave_adjoint (P1S4Resolvent.resolvent (zoom a y L) e) χ e t))

theorem experiment_eq (hm : Smoothing m) (H : Profile χ) (hb : Pure b)
    (hR : 0 < R) (p : Track R D) (hk : 0 < κ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t,
      (unit (p e).y (p e).positive).conjStarAlgEquiv ((scaledOp m b χ p κ e (-t))†) =
        experiment m b χ p κ e t := by
  filter_upwards [self_mem_nhdsWithin,(small_parameter p).eventually (resolves hm),
    resolves (smooth hm hR p)] with e he h₁ h₂ t
  exact transport (a:=m ((p e).h e)) (e:=e) (p e).positive he (p e).physical hb H hk h₁ h₂ t

theorem experiment_norm (hm : Smoothing m) (H : Profile χ) (hb : Pure b)
    (hR : 0 < R) (p : Track R D) (hk : 0 < κ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t, ‖scaledOp m b χ p κ e t‖ = ‖experiment m b χ p κ e (-t)‖ := by
  filter_upwards [experiment_eq hm H hb hR p hk] with e he t
  rw [← he,neg_neg,StarAlgEquiv.norm_map,ContinuousLinearMap.adjoint.norm_map]

#print axioms conjugate_product
#print axioms transport
#print axioms experiment_eq
#print axioms experiment_norm
end Helmholtz.P1S4Local
end

/-! Lemma 4.2, C. A compact kernel estimate on one fixed
box gives the same operator estimate between masks whose
supports lie in the box. The kernel need not vanish outside. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Resolvent
namespace Helmholtz.P1S4Local

def box := closedBall (0:Plane) 6

def wide := truncate 0 3

def shade (z : Plane) := (cutoff 0 3 z:ℂ)

def shadeK (W : Pair → ℂ) (x y : Plane) := shade x * W (x,y) * shade y

theorem box_compact : IsCompact box := isCompact_closedBall _ _

theorem box_pos : 0 < volume.real box := by
  rw [box,P1S4Mean.volume_eq _ (by norm_num : (0:ℝ) < 6)]
  exact P1S4Mean.area_pos (by norm_num)

theorem shade_cont : Continuous shade := by
  unfold shade
  rw [cutoff,dif_pos (by norm_num : (0:ℝ) < 3)]
  exact Complex.continuous_ofReal.comp
    ((bump (by norm_num : (0:ℝ) < 3) 0).contDiff (n:=1)).continuous

theorem shade_one (x : Plane) : ‖shade x‖ ≤ 1 := by
  unfold shade
  let ht := bump (by norm_num : (0:ℝ) < 3) (0:Plane)
  rw [cutoff,dif_pos (by norm_num : (0:ℝ) < 3),Complex.norm_real,
    Real.norm_of_nonneg (ht.nonneg (x:=x))]
  exact ht.le_one

theorem shade_zero {x : Plane} (hx : x ∉ box) : shade x = 0 := by
  rw [box,mem_closedBall] at hx
  rw [shade,cutoff_zero (by norm_num : (0:ℝ) < 3) (by linarith : 2*3 ≤ dist x 0),
    Complex.ofReal_zero]

theorem wide_apply (f : State) : ∀ᵐ x ∂volume, wide f x = shade x * f x :=
  cutoff_mult (by norm_num : (0:ℝ) < 3) 0 f

theorem wide_compact (f : State) : wide f ∈ P1ShortJoin.compactSignals := by
  refine ⟨7,?_⟩
  filter_upwards [wide_apply f] with x hx hn
  have h : x ∉ box := by rw [box,mem_closedBall,dist_zero_right]; linarith
  rw [hx,shade_zero h,zero_mul]

variable {A : Op} {W : Pair → ℂ} {C : ℝ}

theorem shade_rep (hW : Represents A W) (f : State) :
    ∀ᵐ x ∂volume, Integrable (fun y => shadeK W x y * f y) ∧
      (wide*A*wide) f x = ∫ y, shadeK W x y * f y := by
  filter_upwards [hW (wide f) (wide_compact f),wide_apply (A (wide f))] with x hx hw
  have he : (fun y => shade x * (W (x,y)*wide f y)) =ᵐ[volume]
      (fun y => shadeK W x y * f y) := by
    filter_upwards [wide_apply f] with y hy
    simp only [hy,shadeK,mul_assoc]
  refine ⟨(hx.1.const_mul _).congr he,?_⟩
  change wide (A (wide f)) x = _
  rw [hw,hx.2,← integral_const_mul,integral_congr_ae he]

theorem shade_bound (hc : 0 ≤ C) (hb : ∀ z ∈ box ×ˢ box, ‖W z‖ ≤ C)
    (x y : Plane) : ‖shadeK W x y‖ ≤ C := by
  by_cases hx : x ∈ box
  · by_cases hy : y ∈ box
    · rw [shadeK,norm_mul,norm_mul]
      exact (mul_le_of_le_one_right (by positivity) (shade_one y)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (shade_one x)).trans (hb (x,y) ⟨hx,hy⟩))
    simp [shadeK,shade_zero hy,hc]
  simp [shadeK,shade_zero hx,hc]

theorem shade_norm (hW : Represents A W) (hcont : Continuous W) (hc : 0 < C)
    (hb : ∀ z ∈ box ×ˢ box, ‖W z‖ ≤ C) : ‖wide*A*wide‖ ≤ volume.real box*C := by
  have hm : Continuous (Function.uncurry (shadeK W)) :=
    ((shade_cont.comp continuous_fst).mul hcont).mul (shade_cont.comp continuous_snd)
  have hr (x) : P1S4Mask.Data box C (shadeK W x) :=
    ⟨(hm.comp (continuous_const.prodMk continuous_id)).measurable,
      fun y hy => by simp [shadeK,shade_zero hy], shade_bound hc.le hb x⟩
  have hs (y) : P1S4Mask.Data box C (fun x => shadeK W x y) :=
    ⟨(hm.comp (continuous_id.prodMk continuous_const)).measurable,
      fun x hx => by simp [shadeK,shade_zero hx],fun x => shade_bound hc.le hb x y⟩
  have hp := mul_pos box_pos hc
  apply opNorm_le_bound _ hp.le
  intro f
  have h := Nontrapping.schur (shadeK W) f _ hp hp.le hm.measurable
    (Eventually.of_forall fun x => ⟨((hr x).integrable box_compact).norm,(hr x).mass box_compact⟩)
    (Eventually.of_forall fun y => ⟨((hs y).integrable box_compact).norm,(hs y).mass box_compact⟩)
    (shade_rep hW f)
  rwa [← sq,Real.sqrt_sq hp.le] at h

#print axioms box_compact
#print axioms box_pos
#print axioms shade_cont
#print axioms shade_one
#print axioms shade_zero
#print axioms wide_apply
#print axioms wide_compact
#print axioms shade_rep
#print axioms shade_bound
#print axioms shade_norm
end Helmholtz.P1S4Local
end

/-! Lemma 4.4, C. The two cutoffs already localize the
input and output to the plateau of the larger mask. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Resolvent
open scoped InnerProduct
namespace Helmholtz.P1S4Local

variable {R D κ : ℝ}

theorem wide_product {x : Plane} (hx : ‖x‖ ≤ 1) (hk : 0 < κ) (hk' : κ ≤ 1) :
    wide * truncate x κ = truncate x κ := by
  ext f : 1
  apply Lp.ext
  filter_upwards [wide_apply (truncate x κ f),cutoff_mult hk x f] with y hy he
  change wide (truncate x κ f) y = _
  rw [hy]
  by_cases hm : dist y x < 2*κ
  · have h : dist y 0 ≤ 3 := by
      have ht := dist_triangle y x 0
      rw [dist_zero_right x] at ht
      linarith
    rw [shade,cutoff_one (by norm_num : (0:ℝ) < 3) h,Complex.ofReal_one,one_mul]
  rw [he,cutoff_zero hk (le_of_not_gt hm),Complex.ofReal_zero,zero_mul,mul_zero]

theorem wide_fixed {u v : Op} (hu : wide*u = u) (hv : wide*v = v) (A : Op) :
    wide * (u*A*v†) * wide = u*A*v† := by
  have hs : star wide = wide := (star_eq_adjoint _).trans
    (cutoff_mult (by norm_num : (0:ℝ) < 3) 0).selfAdjoint
  have h := congrArg star hv
  rw [star_mul,hs] at h
  rw [← star_eq_adjoint,← mul_assoc wide,← mul_assoc wide,hu,mul_assoc,h]

theorem experiment_fixed (m : ℝ → Plane → ℝ) (b : Symbol) (χ : ℝ → ℝ)
    (p : Track R D) (hk : 0 < κ) (hk' : κ ≤ 1) (e t : ℝ) :
    wide * experiment m b χ p κ e t * wide = experiment m b χ p κ e t := by
  have h : wide * gate (p e) b κ e = gate (p e) b κ e := by
    rw [gate,← mul_assoc,wide_product (p e).center_norm hk hk']
  exact wide_fixed (wide_product (x:=0) (by simp) hk hk') h _

#print axioms wide_product
#print axioms wide_fixed
#print axioms experiment_fixed
end Helmholtz.P1S4Local
end

/-! Lemma 4.4, C. Deduction from the preceding propagation lemma.
The only propagation assertion used here is the original interface
for the actual spectral operator with ordinary fixed compact boxes.
It is enough to take T = 1. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile Helmholtz.P1S4Resolvent
open Helmholtz.P1Path Helmholtz.P1S4Regular
open scoped InnerProduct
namespace Helmholtz.P1S4Local

variable {R D ε κ : ℝ} {m n : ℝ → Plane → ℝ} {Ψ Φ : ℝ → Flow}
    {χ : ℝ → ℝ} {b d : Symbol}

/-- A particular instance of the paper's Lemma 4.2.
Both the spatial testing set and the time interval are fixed. -/
def Propagation (χ : ℝ → ℝ) : Prop :=
  ∀ (m : ℝ → Plane → ℝ) (Ψ : ℝ → Flow) (b d : Interfaces.Kernel) (B D : ℝ → Op),
    Smoothing m → LimitUniqueness m →
    (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z)) →
    ContDiff ℝ (↑(⊤:ENat)) χ → HasCompactSupport χ → tsupport χ ⊆ Ioi 0 →
    Cutoff b B → Cutoff d D → ∀ ε > (0:ℝ), ∃ U W,
      PropagationInput m Ψ (operator m χ) U W b d B D χ (box ×ˢ box) 1 ε

theorem kernel_to_experiment (p : Track R D) (hk : 0 < κ) (hk' : κ ≤ 1)
    {U W : ℝ → ℝ → Pair → ℂ}
    (ht : PropagationInput (medium m p) (rescale Ψ p) (operator (medium m p) χ) U W
      (fun _ => final κ) (fun e => initial (p e) b κ)
      (fun _ => truncate 0 κ) (fun e => gate (p e) b κ e) χ (box ×ˢ box) 1 κ) :
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ 1 →
      separated m Ψ b χ p κ e t → ‖experiment m b χ p κ e t‖ ≤ C*e^j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hr,_,_,h⟩ := ht
  intro j
  obtain ⟨C,hC,hj⟩ := h 0 j
  refine ⟨volume.real box*C,mul_pos box_pos hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,hr,hj] with e he h₁ h₂ t hv hs
  have hp : 0 < e := he
  obtain ⟨_,hc,_,hw⟩ := h₁ t hv
  have h₃ : Represents (experiment m b χ p κ e t) (W e t) := hw
  have hb : ∀ z ∈ box ×ˢ box, ‖W e t z‖ ≤ C*e^j := by
    simpa only [norm_iteratedFDeriv_zero] using h₂ t hv hs
  have h₄ := shade_norm h₃ hc (mul_pos hC (pow_pos hp j)) hb
  rwa [experiment_fixed m b χ p hk hk',← mul_assoc] at h₄

theorem gain_of_propagation (hp : Propagation χ) (hm : Smoothing m)
    (hu : LimitUniqueness m)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hb : Pure b) (H : Profile χ) : Gain m b (core m b χ) := by
  apply from_tracks hm hb H
  intro R hR D _ ε he p
  obtain ⟨κ,hk,hk',hsep⟩ := fixed_enlargement hm hu hΨ hb H he hR p
  obtain ⟨U,W,hW⟩ := hp (medium m p) (rescale Ψ p) _ _ _ _
    (smooth hm hR p) (unique_scaled hm hu p) (scaled_trajectory hm hΨ p)
    H.smooth H.compact H.positive (final_cutoff hk) (gate_cutoff p hb hk) κ hk
  apply decay_from_norm hm H hb p hk
  intro j
  obtain ⟨C,hC,hj⟩ := kernel_to_experiment p hk hk' hW j
  refine ⟨C,hC,?_⟩
  filter_upwards [hsep,experiment_norm hm H hb hR p hk,hj] with e h₁ h₂ h₃ hs
  rw [h₂]
  exact h₃ _ (by rw [abs_neg]; exact (p e).span_abs) (h₁ hs)

theorem short_of_propagation (hprop : Propagation χ)
    (hm : Smoothing m) (hn : Smoothing n)
    (hu : LimitUniqueness m) (hv : LimitUniqueness n)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hΦ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (n h) z (fun t => Φ h t z))
    {l R c : ℝ} (hw : Cutoffs b d χ l R c) (hp : tsupport χ ⊆ Ioi 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ e f : Symbol, Pure e → Pure f →
    ∀ L : Plane → ℂ, Continuous L → HasCompactSupport L →
    ∀ ω : ℝ → ℂ, ContDiff ℝ 1 ω → HasCompactSupport ω → ω 0 = 1 →
    (∀ s, ω s ≠ 0 → |s| ≤ τ) →
    ShortGoal m n b d χ (integralOp (two m n b d e f χ ω))
      (integralOp (restricted m n b d χ L ω)) (quantization (fun y => L y^2)) := by
  have H : Profile χ := ⟨hw.χSmooth,hw.χCompact,hp⟩
  exact short_one hm hn hw hp
    (gain_of_propagation hprop hm hu hΨ ⟨hw.bSmooth,hw.bCompact⟩ H)
    (gain_of_propagation hprop hn hv hΦ ⟨hw.dSmooth,hw.dCompact⟩ H)

#print axioms kernel_to_experiment
#print axioms gain_of_propagation
#print axioms short_of_propagation
end Helmholtz.P1S4Local
end
