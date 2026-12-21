import GeArcScales

/-!
Lemma 5.6, lines 1802–1813. Classification C.
The intermediate range s < 1 and ρ ≥ r is included using d in place
of ρ. This does not require an angular chart for points far apart.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def mainCost (b R M C : ℝ) := 36*price R M C + polyCost b M C

variable {b M C R ρ r κ s : ℝ}

theorem box_mono {a u v M T : ℝ} (hm : M ≤ T)
    (h : InBox a u v M) : InBox a u v T :=
  ⟨h.1.trans hm,h.2.1.trans hm,h.2.2.trans hm⟩

theorem Strong.mono {T : ℝ} {p : Amp b} (h : Strong p M ρ) (hm : M ≤ T) :
    Strong p T ρ :=
  ⟨box_mono hm h.1,fun x hx ↦
    ⟨(h.2 x hx).1.trans hm,(h.2 x hx).2.trans
      (mul_le_mul_of_nonneg_right hm (abs_nonneg x))⟩⟩

theorem price_pos (hR : 1 ≤ R) (hm : 0 ≤ M) (hc : 0 < C) :
    0 < price R M C := by
  have hr := zero_lt_one.trans_le hR
  unfold price
  positivity

theorem mainCost_pos (hb : 0 < b) (hR : 1 ≤ R) (hm : 0 ≤ M) (hc : 0 < C) :
    0 < mainCost b R M C :=
  add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (price_pos hR hm hc))
    (polyCost_nonneg hb hm hc.le)

theorem large_scaled (hF : FresnelLimit) (hb : 0 < b) (hc : JetBound b M C)
    (hc₀ : 0 < C) (hm : 0 ≤ M) (hr : 0 < ρ) (hR : ρ ≤ R) (hR₁ : 1 ≤ R)
    (hk : 1 ≤ |κ|) (hs : 1 ≤ s) (he : s = ρ*Real.sqrt |κ|)
    {p : Amp b} (hp : Strong p M ρ) :
    |κ|^2*width |κ| * ‖p.wave κ - approximation κ (p.f 0) (p.h 0)‖ ≤
      mainCost b R M C * loss |κ| s := by
  have hl := zero_lt_one.trans_le hk
  have hu := zero_lt_one.trans_le hs
  obtain ⟨ht,ht',hd⟩ := large_scale hs hl he
  have hx := large_real hF hb hc hc₀.le hm hr hR (width_pos hl)
    (width_pos hu) ht hd (width_scale hl) hk hp
  obtain ⟨hd',_,hv,_⟩ := loss_bounds hk hu
  unfold mainCost
  rw [add_mul]
  exact hx.trans (add_le_add
    (mul_le_mul_of_nonneg_left (ht'.trans hv)
      (mul_nonneg (by norm_num) (price_pos hR₁ hm hc₀).le))
    (by rw [mul_comm (polyCost b M C)]
        exact mul_le_mul_of_nonneg_right hd' (polyCost_nonneg hb hm hc₀.le)))

theorem Strong.far {d : ℝ} {p : Amp b} (h : Strong p M ρ) (hm : 0 ≤ M)
    (hr : 0 < r) (ht : r ≤ ρ) (hd : d ≤ 1) :
    Strong p (M + M/r) d := by
  have hu : M ≤ M + M/r := le_add_of_nonneg_right (by positivity)
  refine ⟨box_mono hu h.1,fun x hx ↦ ⟨(h.2 x hx).1.trans hu,?_⟩⟩
  have hz := abs_nonneg (p.h x - p.h 0)
  calc
    _ ≤ |p.h x - p.h 0| := mul_le_of_le_one_left hz hd
    _ ≤ (M*|x|)/r := (le_div_iff₀ hr).mpr (by
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_right ht hz).trans (h.2 x hx).2)
    _ = M/r*|x| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hm) (abs_nonneg _)

#print axioms box_mono
#print axioms Strong.mono
#print axioms price_pos
#print axioms mainCost_pos
#print axioms large_scaled
#print axioms Strong.far
end Helmholtz.Simple.FiniteMorse.RealArc
end
