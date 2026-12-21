import UniformTraces
import JointAnalysis

/- main.tex 2440–2458. A trace comparison along a sequence is
enough, even if its constants depend on the full source sequence.
No quantitative near-source remainder is input. The geometric strip
data, the incoming wavefront tests and the other chart pieces are
internal obligations. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)


open Helmholtz.Instability.Patch.WFC1
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {r p : ℕ} (h : LensData r p) (F : ℝ → DiskOp)
    (A : Op ℂ LocalOp) (q : Bool → Slice ℂ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def allSources (rev : Bool) (N k : ℝ) (v : GlobalWave) : Prop :=
  let M := diskModel h.model
  ∃ (y : Angle) (m : ℕ), m < 2*r ∧
    reachable r k (panels h N) (R M (F k))
      (projected M A (q rev) (F k) k⁻¹ y) rev m v

def StripInputs (J : ℕ) (rev : Bool) : Prop :=
  ∀ i < 2^r, ∀ j < 2^r, follows rev i j → i ≤ j+1 → j ≤ i+1 →
    ∀ a < 2^r, ∀ b < 2^r, i+b = a+j →
    ∀ (N k : ℕ → ℝ) (y : ℕ → GlobalWave),
      (∀ l, 1 ≤ N l ∧ k l ∈ Icc ((N l)^2) ((N l)^J) ∧
        allSources h F A q rev (N l) (k l) (y l)) →
      Tendsto N atTop atTop → StrictAnti (fun l => (k l)⁻¹) →
      Tendsto (fun l => (k l)⁻¹) atTop (𝓝 0) →
      let t := fun l => (k l)⁻¹
      let G := fun l => R (diskModel h.model) (F (k l))
      ∃ (e d : ℂ) (l u w c σ z : ℝ) (f g U : ℕ → Waves area),
      (diskModel h.model).Channel e d l u w c ∧ |σ| = 1 ∧ z ∈ Ioo l u ∧
      (∀ x, InStrip e d x l u w → ‖x‖ ≤ 5/2) ∧ Moderate t f ∧ Moderate t g ∧
      (∀ x ∈ tsupport (disk_pieces h b).χ, σ*z < σ*inner ℝ e x) ∧
      let M := diskModel h.model
      let V := fun m => G m (liftPatch (spacing r) a (y m))
      (∀ m, ∀ᵐ x ∂area, coordinates x ∈ tsupport (disk_pieces h b).χ →
        U m x = aligned (spacing r) j b (G m (liftPatch (spacing r) i (y m))) x) ∧
      Moderate t U ∧ Moderate t V ∧
      (∀ m, Weak insertTest (freeDifferential (t m)) (baseOp area coordinates M) (U m) (f m)) ∧
      (∀ m, Weak insertTest (freeDifferential (t m)) (baseOp area coordinates M) (V m) (g m)) ∧
      (∀ m, ∀ᵐ x ∂area, InStrip e d (coordinates x) l u w →
        f m x = aligned (spacing r) j b (liftPatch (spacing r) i (y m)) x ∧
        g m x = liftPatch (spacing r) a (y m) x) ∧
      (∀ x : ℂ × ℂ, InStrip e d x.1 l u w → c ≤ σ * inner ℝ e x.2 →
        inner ℝ e x.1 = z → x ∉ WF A t U ∧ x ∉ WF A t V) ∧
      Directional M A t U e d l u w σ c ∧ Directional M A t V e d l u w σ c

set_option maxHeartbeats 3500000 in
theorem near_from_strips (lee : LeeFlow (Phase ℂ))
    (hp : LocalPrinciple A lee) (hL : Localization A)
    (h₁ : InteriorRegularity) (h₂ : GreenTesting) (h₃ : GradientPlancherel)
    {J : ℕ} {rev : Bool} (hs : StripInputs h F A q J rev) (d : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ y, allSources h F A q rev N k y →
      NearSource r (panels h N) (R (diskModel h.model) (F k)) rev y (N^(-d)) := by
  refine uniform_near h J (fun k => R (diskModel h.model) (F k)) rev
    (allSources h F A q rev) ?_ d
  intro i hi j hj hf hij hji a ha b hb he N k y hy hN hanti hzero
  obtain ⟨e,d',l,u,w,c,σ,z,f,g,U,hch,hσ,hz,hdisc,hf',hg,hside,H⟩ :=
    hs i hi j hj hf hij hji a ha b hb he N k y hy hN hanti hzero
  have hk (m : ℕ) : 1 ≤ k m := (one_le_pow₀ (hy m).1).trans (hy m).2.1.1
  exact trace_comparison h lee (N:=N) (y:=y) (G:=fun m => R (diskModel h.model) (F (k m)))
    (t:=fun m => (k m)⁻¹) (U:=U) hj hb he
    (fun m => inv_pos.mpr (zero_lt_one.trans_le (hk m)))
    (fun m => inv_le_one_of_one_le₀ (hk m)) hanti hzero hp hL hch hσ hz hdisc hf' hg
    h₁ h₂ h₃ hside H

def DistantPieces (S : SphereChart E) (N k : ℝ) (x y : Angle) (n : ℕ)
    (rev : Bool) (ε : ℝ) : Prop :=
  let M := diskModel h.model
  let G := R M (F k)
  let P := panels h N
  let u := projected M A (q rev) (F k) k⁻¹ y
  let v := total M (F k) k⁻¹ (x+az π)
  let a := incoming r (spacing r) P u
  let O := reachable r k P G u rev
  (PacketCover h u k rev ε ∨
    ∀ j, j+1 < 2^r → DirectedChart S r k rev (a j) (a (j+1)) ε) ∧
  (∀ z, O n z → ∀ j, j+1 < 2^r →
    if rev then ReadChart S r k v z j (j+1) ε else ReadChart S r k v z (j+1) j ε) ∧
  ∀ m < n, ∀ z, O m z →
    (∀ i < 2^r, ∀ j, j+1 < 2^r → follows rev i j → follows rev i (j+1) →
      i ≠ j → i ≠ j+1 → DirectedChart S r k rev
        (traceAt r P G i z j) (traceAt r P G i z (j+1)) ε) ∧
    ∀ i < 2^r, ∀ j < 2^r, ¬follows rev i j → ‖P j (G (liftPatch (spacing r) i z))‖ ≤ ε

set_option maxHeartbeats 3500000 in
theorem control_from_strips (S : SphereChart E) (lee : LeeFlow (Phase ℂ))
    (hp : LocalPrinciple A lee) (hL : Localization A)
    (h₁ : InteriorRegularity) (h₂ : GreenTesting) (h₃ : GradientPlancherel)
    (strips : ∀ J : ℕ, 3 ≤ J → ∀ rev, StripInputs h F A q J rev)
    (others : ∀ j : ℕ, 3 ≤ j → ∀ a : ℝ, 0 < a →
      ∃ D N₀ : ℝ, 0 < D ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^j), ∀ x y,
      ∀ n : ℕ, (n+1)%2 = 1 → n+1 < 2*r →
      ‖readTerm (diskModel h.model) N k (F k) n x
        (offAxis (diskModel h.model) k (F k) A (q false) (q true) y)‖ ≤ D*N^(-a) ∧
      ∀ rev, DistantPieces h F A q S N k x y n rev (D*N^(-a))) :
    ChartControl h F A q S := by
  intro J hJ a ha
  obtain ⟨D,N₀,hD,h₀,H⟩ := others J hJ a ha
  have hnear := eventually_all.mpr (fun rev : Bool =>
    near_from_strips h F A q lee hp hL h₁ h₂ h₃ (strips J hJ rev) (a+1))
  obtain ⟨T,hT⟩ := eventually_atTop.1 hnear
  refine ⟨D,max N₀ (max T D⁻¹),hD,h₀.trans (le_max_left _ _),?_⟩
  intro N hN k hk x y n ho hn
  obtain ⟨hl,hh⟩ := max_le_iff.mp hN
  obtain ⟨ht,hd⟩ := max_le_iff.mp hh
  have hpos := zero_lt_one.trans_le (h₀.trans hl)
  have hc : N^(-(a+1)) ≤ D*N^(-a) := by
    have hi : N⁻¹ ≤ D := by
      simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hD) hd
    rw [show -(a+1) = -a + (-1) by ring,Real.rpow_add hpos,Real.rpow_neg_one,mul_comm]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  obtain ⟨hoff,hrest⟩ := H N hl k hk x y n ho hn
  refine ⟨hoff,?_⟩
  intro rev
  obtain ⟨hleft,hright,hvis⟩ := hrest rev
  refine ⟨hleft,hright,?_⟩
  intro m hm v hv
  refine ⟨?_,hvis m hm v hv⟩
  have htr := hT N ht rev k hk v ⟨y,m,by omega,hv⟩
  intro i hi j hj hf hij hji b hb c hc' he
  exact (htr i hi j hj hf hij hji b hb c hc' he).trans hc

end Helmholtz.Instability.P1HS.Cone.WFC1
end
