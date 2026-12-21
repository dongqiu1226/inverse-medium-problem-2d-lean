import FinishB2Frame
import FinishB1Single

/-! Compact interpolation of the actual priors. The pairs selected
by the C² test form a closed subset of the product of the compact
C⁴ closure with itself. We use a longer parameter interval to keep
all differentiations at 0 and 1 two-sided. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
open Helmholtz.Data (Medium energyError Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Interfaces.RayForms.OpticalPath (Path liftPhase)
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 1536
attribute [local instance] modelGroup modelSpace
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {R τ C : ℝ} {a b : Medium} {u v : Model} {f : Floor}

structure Live (f : Floor) (R : ℝ) (u : Model) (a : Medium) : Prop where
  simple : SimpleDisc a R
  read : readout u = a.n
  lower : ∀ x, f.d ≤ a.n x

theorem Live.agree (h : Live f R u a) : f.agrees u a := by
  funext x
  rw [Floor.value,h.read,f.lift_eq (h.lower x)]

theorem Live.disk (h : Live f R u a) : SmoothDisk a R :=
  Pencil.smooth h.simple (h.read ▸ (readout_spec u).1)

def Tiny (τ : ℝ) (u v : Model) :=
  ∀ j : ℕ, ∀ hj : j ≤ 2, ∀ x : Plane,
    ‖Pencil.sample j (by omega) x (u - v)‖ ≤ τ

def blend (u v : Model) (t : ℝ) := u + t • (v-u)

theorem blend_read (u v : Model) (t : ℝ) (x : Plane) :
    readout (blend u v t) x =
      readout u x + t * (readout v x - readout u x) := rfl

theorem tiny_step (h : Tiny τ u v) (hτ : 0 ≤ τ)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 2) (j : ℕ) (hj : j ≤ 2) (x : Plane) :
    ‖iteratedFDeriv ℝ j (readout (blend u v t)) x -
      iteratedFDeriv ℝ j (readout u) x‖ ≤ 2*τ := by
  rw [← sample_eq _ (show j ≤ 4 by omega),← sample_eq _ (show j ≤ 4 by omega),
      ← map_sub,blend,add_sub_cancel_left,map_smul,norm_smul,map_sub,norm_sub_rev]
  have hl := h j hj x
  rw [map_sub] at hl
  exact mul_le_mul (by rw [Real.norm_eq_abs,abs_le]; exact ⟨by linarith [ht.1],ht.2⟩)
    hl (norm_nonneg _) (by norm_num)

theorem bundle_global {g : Plane → ℝ} (hc : Continuous g) (hp : ∀ x, 0 < g x)
    (he : ∀ x, 1 ≤ ‖x‖ → g x = 1) : ∃ m : Medium, m.n = g := by
  have hk : HasCompactSupport (fun x => g x - 1) := by
    apply (isCompact_closedBall (0:Plane) 1).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra! hh
    exact hx (sub_eq_zero.mpr (he x hh.le))
  have hd : Continuous (fun x => g x - 1) := hc.sub continuous_const
  have h₂ : MemLp (fun x => g x - 1) 2 volume := hd.memLp_of_hasCompactSupport hk
  have hInf : MemLp (fun x => g x - 1) ⊤ volume := hd.memLp_of_hasCompactSupport hk
  exact ⟨⟨g,hc,hp,he,h₂.toLp _,hInf.toLp _,h₂.coeFn_toLp,hInf.coeFn_toLp⟩,rfl⟩

theorem live_blends (ho : SimpleOpen) (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) R) :
    ∃ f : Floor, ∃ τ : ℝ, 0 < τ ∧ ∀ k l, Tiny τ (familyCode hs k) (familyCode hs l) →
      ∀ t ∈ Icc (-1:ℝ) 2, ∃ m, Live f R (blend (familyCode hs k) (familyCode hs l) t) m := by
  obtain ⟨c,hc,_,hpos⟩ := uniform_positive hs hne
  obtain ⟨d,hd',hop⟩ := uniform_open_closed ho hs hd
  let f : Floor := ⟨c/2,half_pos hc⟩
  let τ := min (c/4) (d/4)
  have hτ : 0 < τ := by unfold τ; positivity
  refine ⟨f,τ,hτ,?_⟩
  intro k l h t ht
  let u := familyCode hs k
  let v := familyCode hs l
  let w := blend u v t
  have hu : readout u = (media hs k).n := read_code _ _
  have hv : readout v = (media hs l).n := read_code _ _
  have hp (x : Plane) : f.d ≤ readout w x := by
    have hb : ‖iteratedFDeriv ℝ 0 (readout (w-u)) x‖ ≤ 2*τ := by
      rw [← sample_eq _ (by norm_num : 0 ≤ 4),map_sub,sample_eq,sample_eq]
      exact tiny_step h hτ.le ht 0 (by norm_num) x
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hb
    change |readout w x - readout u x| ≤ 2*τ at hb
    rw [hu] at hb
    change c/2 ≤ _
    linarith [(abs_le.mp hb).1,hpos k x,show τ ≤ c/4 from min_le_left _ _]
  have he (x : Plane) (hx : 1 ≤ ‖x‖) : readout w x = 1 := by
    unfold w
    rw [blend_read,hu,hv,(media hs l).exterior _ hx,(media hs k).exterior _ hx]
    ring
  obtain ⟨m,hm⟩ := bundle_global (readout_spec w).1.continuous
    (fun x => f.pos.trans_le (hp x)) he
  refine ⟨m,?_,hm.symm,by rw [hm]; exact hp⟩
  apply hop k m (by rw [hm]; exact (readout_spec w).1.of_le (by norm_num))
  intro j hj x
  rw [hm,← hu]
  exact (tiny_step h hτ.le ht j hj x).trans_lt
    (by linarith [show τ ≤ d/4 from min_le_right _ _])

def blends (hs : SimpleFamily S) (τ : ℝ) :=
  (fun q : (Param S × Param S) × ℝ =>
    blend (familyCode hs q.1.1) (familyCode hs q.1.2) q.2) ''
    ({k : Param S × Param S | Tiny τ (familyCode hs k.1) (familyCode hs k.2)} ×ˢ
      Icc (-1:ℝ) 2)

theorem compact_blends (hs : SimpleFamily S) (τ : ℝ) : IsCompact (blends hs τ) := by
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  have hc : IsClosed {k : Param S × Param S |
      Tiny τ (familyCode hs k.1) (familyCode hs k.2)} := by
    simp only [Tiny,setOf_forall]
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro hj
    apply isClosed_iInter
    intro x
    exact isClosed_le (((Pencil.sample j (by omega) x).continuous.comp
      (((code_cont hs).comp continuous_fst).sub ((code_cont hs).comp continuous_snd))).norm)
      continuous_const
  exact (hc.isCompact.prod isCompact_Icc).image
    (((code_cont hs).comp (continuous_fst.comp continuous_fst)).add (continuous_snd.smul
      (((code_cont hs).comp (continuous_snd.comp continuous_fst)).sub
        ((code_cont hs).comp (continuous_fst.comp continuous_fst)))))

theorem price_cut (hτ : 0 < τ) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ X : ℝ, 0 ≤ X → X < δ → secondPriceE C X < τ := by
  have h : Continuous (secondPriceE C) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/2))
  have h₀ : secondPriceE C 0 < τ := by
    simpa [secondPriceE,Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0)] using hτ
  have hn : {x | secondPriceE C x < τ} ∈ 𝓝 (0:ℝ) :=
    (h.tendsto 0).eventually (Iio_mem_nhds h₀)
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min ε 1,lt_min hε one_pos,min_le_right _ _,?_⟩
  intro X hx hX
  exact hε' (mem_ball.mpr (by
    rw [dist_zero_right,Real.norm_of_nonneg hx]
    exact (lt_min_iff.mp hX).1))

theorem tiny_of_price (p : Scales.Prior (perturbE a b) C)
    (hu : readout u = a.n) (hv : readout v = b.n)
    (hs : secondJet (perturbE a b) ≤ τ) : Tiny τ u v := by
  intro j hj x
  have he : readout (u-v) = perturbE a b := by
    funext y
    change readout u y - readout v y = a.n y - b.n y
    rw [hu,hv]
  rw [sample_eq,he]
  apply (p.point (show j ≤ 4 by omega) x).trans
  apply le_trans _ hs
  interval_cases j
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  exact le_max_right _ _

structure Stock (R : ℝ) where
  floor : Floor
  K : Set Model
  compact : IsCompact K
  live : ∀ k ∈ K, ∃ n, Live floor R k n

structure Chord («σ» : Stock R) (a b : Medium) where
  start : Model
  stop : Model
  left : readout start = a.n
  right : readout stop = b.n
  mem : ∀ t ∈ Icc (-1:ℝ) 2, blend start stop t ∈ «σ».K

theorem stock (ho : SimpleOpen) (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) R) :
    ∃ «σ» : Stock R, ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ b ∈ S, energyError a b < δ →
      Nonempty (Chord «σ» a b) := by
  obtain ⟨f,τ,hτ,hℓ⟩ := live_blends ho hs hne hd
  let «σ» : Stock R := ⟨f,blends hs τ,compact_blends hs τ,by
    rintro _ ⟨⟨⟨k,l⟩,t⟩,⟨h,ht⟩,rfl⟩
    exact hℓ k l h t ht⟩
  obtain ⟨C,_,h⟩ := Scales.uniform hs
  obtain ⟨δ,hδ,hδ',hq⟩ := price_cut hτ (Scales.cost C)
  refine ⟨«σ»,δ,hδ,?_⟩
  intro a ha b hb he
  obtain ⟨k,rfl⟩ := covers hs ha
  obtain ⟨l,rfl⟩ := covers hs hb
  have hp := h _ ha _ hb
  have ht := tiny_of_price hp (read_code _ (media_spec hs k).2.2.1)
    (read_code _ (media_spec hs l).2.2.1)
    ((jet_sizes hp (he.le.trans hδ') le_rfl).2.trans (hq _ (norm_nonneg _) he).le)
  exact ⟨⟨familyCode hs k,familyCode hs l,read_code _ _,read_code _ _,fun t h' =>
    ⟨((k,l),t),⟨ht,h'⟩,rfl⟩⟩⟩

#print axioms stock
end Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
end
