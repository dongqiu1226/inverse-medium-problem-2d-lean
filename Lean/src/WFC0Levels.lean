import WFC0Cells
import WFC0Fixed
import WFC3Detection

/-! The common output of Taylor assembly. This is a project intermediate
result and is never classified as a classical theorem. -/
noncomputable section
open Filter Set Helmholtz.Data Helmholtz.Instability Helmholtz.Instability.Strip
open scoped Topology
namespace Helmholtz.Critical.WFC0

variable {R P : ℕ} (h : LensData R P) {ε η r : ℝ} (F : Forward)

def Windows (ε r : ℝ) : Prop :=
  ∃ L : ℕ, ∀ J : ℕ, 3 ≤ J → 4*r^2 < (J:ℝ) → 4*(L:ℝ) < J →
    ∀ (p : ℕ → Pair ε) (c : ℝ), 0 < c →
    (∀ᶠ K : ℝ in atTop,
      let H := (⌈K⌉₊ : ℝ)
      let N := scaleAt J H
      let a := amplitude h.mass r J H
      let x := p ⌈K⌉₊
      c ≤ h.mass N ∧ Matches h N a x ∧ gap x = 2*a*h.mass N) →
    ∀ᶠ K : ℝ in atTop,
      let N := scaleAt J (⌈K⌉₊ : ℝ)
      FixedWindow gap (err F) (p ⌈K⌉₊) K N r ∧ N^2 ≤ K^(1/r^2 : ℝ)

theorem critical_level (he : 0 < ε) (hle : η ≤ ε/4) (ht : Tiny h η)
    (hr : 2 ≤ r) (hw : Windows h F ε r) :
    ∃ (p : ℕ → Pair ε) (N : ℝ → ℝ), ∀ᶠ K : ℝ in atTop,
      let x := p ⌈K⌉₊
      (FixedWindow gap (err F) x K (N K) r ∧ 2 ≤ r ∧ r ≤ N K ∧
        (N K)^2 ≤ K^(1/r^2 : ℝ)) ∧
      ‖actual.contrast x.val.1‖ < η ∧ ‖actual.contrast x.val.2‖ < η ∧
      HalfBand x.val.1 x.val.2 (N K) := by
  obtain ⟨L,hL⟩ := hw
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (4*r^2) (4*(L:ℝ)))
  obtain ⟨hj,hl⟩ := max_lt_iff.mp hJ
  have hj₀ : 3 ≤ J := by exact_mod_cast (by nlinarith : (3:ℝ) ≤ J)
  obtain ⟨c,hc,p,hp⟩ := cells h he hle ht hr hj
  have hf := hL J hj₀ hj hl p c hc
    (hp.mono (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩))
  have hn := scale_tends (by nlinarith : 0 < (J:ℝ))
  refine ⟨p,fun K => scaleAt J (⌈K⌉₊ : ℝ),?_⟩
  filter_upwards [hp,hf,hn.eventually (eventually_ge_atTop r),
    hn.eventually h.detect_onPair] with K hx hK hN hd
  obtain ⟨_,hm,hg,_,_,_,hu,hv⟩ := hx
  exact ⟨⟨hK.1,hr,hN,hK.2⟩,hu,hv,hd _ _ _ hm.1 hm.2 hg⟩

theorem fixed_levels {n₀ : Medium} (h₀ : ∀ z, n₀.n z = 1 + h.model.r z)
    (he : 0 < ε) (ht : Tiny h (ε/4)) {q : ℕ} (hq : 2 ≤ (q:ℝ))
    (hw : Windows h F ε q) :
    ∃ J : ℕ → ℕ, StrictMono J ∧ ∀ j : ℕ, ∃ p : ℕ → Pair ε,
      ∀ᶠ K : ℝ in atTop,
        let x := p ⌈K⌉₊
        let N := scaleAt (J j) (⌈K⌉₊ : ℝ)
        FixedWindow gap (err F) x K N q ∧ N^2 ≤ K^(1/((j:ℝ)+1)) ∧
        ∀ m ≤ j, 0 ≤ max (cj m x.val.1 n₀) (cj m x.val.2 n₀) ∧
          max (cj m x.val.1 n₀) (cj m x.val.2 n₀) ≤ (1/2:ℝ)^j := by
  obtain ⟨L,hL⟩ := hw
  obtain ⟨J,hmono,hJ⟩ := schedule q L
  refine ⟨J,hmono,?_⟩
  intro j
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hJ j
  obtain ⟨c,hc,p,hp⟩ := cells h he le_rfl ht hq h₁
  have hj₀ : 3 ≤ J j := by exact_mod_cast (by nlinarith : (3:ℝ) ≤ J j)
  have hf := hL (J j) hj₀ h₁ h₂ p c hc
    (hp.mono (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩))
  obtain ⟨D,hD,hd⟩ := near_background (ε:=ε) h h₀ j
  have hn := scale_tends (by nlinarith : 0 < (J j:ℝ))
  have ht' := fixed_level_threshold j (C:=D/(2*c)) (by linarith : 0 < (q:ℝ)) h₃ h₄
  refine ⟨p,?_⟩
  filter_upwards [hp,hf,ht',hn.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ)] with K hx hK hv hN hpos
  obtain ⟨hb,hm,_,_,ha,_⟩ := hx
  refine ⟨hK.1,hv.1,?_⟩
  intro m hmi
  refine ⟨le_max_of_le_left (cj_nonneg _ _ _),(hd _ hN _ ha _ hm m hmi).trans ?_⟩
  have hH := hpos.trans_le (Nat.le_ceil K)
  refine le_trans ?_ hv.2
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold amplitude
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hb (by norm_num))

#print axioms critical_level
#print axioms fixed_levels
end Helmholtz.Critical.WFC0
end
