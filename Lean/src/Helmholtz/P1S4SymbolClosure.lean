import Helmholtz.P1S4UniformAction
import Helmholtz.P1S4InnerProducts
import Helmholtz.P1S4PhasePartition
import Helmholtz.P1S4StaticUse

/-! Lemma 4.2, C. The time offset, the target and the signed
velocity are the only varying parameters for the outer wall.
Their compact range does not involve h or any flow derivative. -/
noncomputable section
open Set Filter Topology Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal
open scoped ContDiff
namespace Helmholtz.P1S4Test

abbrev Position := (Pair × Pair) × ℝ
def moving (r b g : ℝ) (q : Position) :=
  P1S4Principal.ball q.1.1 q.1.2 0 r b g q.2

theorem smooth_moving (r b g : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (moving r b g)) := by
  let f := fun z : Position × Pair => z.2 - (z.1.1.1 + (z.1.2-0) • z.1.1.2)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  let w := fun z : Position × Pair => (r+b*(0-z.1.2))^2
  have hw : ContDiff ℝ ∞ w := by unfold w; fun_prop
  exact (Real.smoothTransition.contDiff (n:=⊤)).comp
    ((hw.sub ((hf.fst.norm_sq ℝ).add (hf.snd.norm_sq ℝ))).div_const _)

def extent (r b : ℝ) (p : Position) :=
  |P1S4Principal.radius r b 0 p.2| + ‖P1S4Principal.center p.1.1 p.1.2 0 p.2‖

theorem moving_support (p : Position) (r b : ℝ) {g : ℝ} (hg : 0 < g) :
    Limited (extent r b p) (moving r b g p) := by
  obtain ⟨_,_,ha⟩ := ball_limited p.1.1 p.1.2 0 r b p.2 hg
  refine ⟨ha.self_of_nhds.smooth,?_⟩
  intro z hz
  by_contra he
  have ht : 0 < P1S4Principal.argument p.1.1 p.1.2 0 r b g p.2 z :=
    lt_of_not_ge fun hu => he (Real.smoothTransition.zero_of_nonpos hu)
  have h₁ : lengthSq (z-P1S4Principal.center p.1.1 p.1.2 0 p.2) <
      |P1S4Principal.radius r b 0 p.2|^2 := by
    rw [sq_abs]
    exact argument_pos hg ht
  have h₂ := compact_radius (abs_nonneg _) h₁
  exact hz.not_ge ((norm_le_norm_sub_add z
    (P1S4Principal.center p.1.1 p.1.2 0 p.2)).trans (add_le_add h₂.le le_rfl))

theorem Limited.extend {R S : ℝ} {a : Pair → ℝ} (ha : Limited R a) (h : R ≤ S) :
    Limited S a := ⟨ha.smooth,fun z hz => ha.vanish z (h.trans_lt hz)⟩

theorem compact_moving {K : Set Position} (hk : IsCompact K) (r b : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ h > 0, ‖action h (moving r b g p)‖ ≤ C := by
  have hf : Continuous (extent r b) := by
    unfold extent P1S4Principal.radius P1S4Principal.center
    fun_prop
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  refine uniform_family (a:=moving r b g) (R:=R) hk (smooth_moving r b g) ?_
  intro p hp
  have h := hR p hp
  rw [Real.norm_eq_abs] at h
  exact (moving_support p r b hg).extend ((le_abs_self _).trans h)

theorem tube_bound {K : Set Pair} (hk : IsCompact K) {V : Pair → Pair}
    {C d : ℝ} (hd : 0 < d) (hv : ∀ x ∈ K, ‖V x‖ ≤ C) (σ : ℝ) (N i : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ K, ∀ t, ∀ s ∈ Icc 0 (duration t d),
      ∀ h > 0, ‖action h (tube x V t d σ N i s)‖ ≤ D := by
  have h₁ := (hk.prod (isCompact_closedBall (0:Pair) C)).prod
    (isCompact_Icc (a:=-d) (b:=0))
  obtain ⟨D,hD,H⟩ := compact_moving h₁ (base (d^2) N i) (pace d σ)
    (gap_pos (sq_pos_of_pos hd) N)
  refine ⟨D,hD,?_⟩
  intro x hx t s hs h hh
  let τ := duration t d
  let p : Position := ((x,signed t (V x)),s-τ)
  have hp : p ∈ (K ×ˢ closedBall 0 C) ×ˢ Icc (-d) 0 := by
    have hτ : τ ≤ d := (duration_bound hd t).2
    refine ⟨⟨hx,?_⟩,show -d ≤ s-τ by linarith [hs.1],sub_nonpos.mpr hs.2⟩
    rw [mem_closedBall,dist_zero_right]
    exact (signed_norm t _).trans (hv x hx)
  have he : tube x V t d σ N i s =
      moving (base (d^2) N i) (pace d σ) (P1S4Principal.gap (d^2) N) p := by
    funext z
    simp only [tube,shell,moving,p,P1S4Principal.ball,argument,P1S4Principal.radius,
      P1S4Principal.center,τ,sub_zero,zero_sub,neg_sub]
  rw [he]
  exact H p hp h hh

#print axioms smooth_moving
#print axioms moving_support
#print axioms Limited.extend
#print axioms compact_moving
#print axioms tube_bound
end Helmholtz.P1S4Test
end

/-! Lemma 4.2, C. Only static operator estimates are left here.
The geometry, finite partition, bounds for the physical box
operators, and propagation are conclusions of the reduction. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean
open scoped InnerProduct ContDiff
namespace Helmholtz.P1S4Test

structure LocalEstimates {j : ℕ} (start goal : Pair → Prop)
    (α : Pair → ℝ) (z : Fin j → Pair) (b : Fin j → Pair → ℝ)
    (Y W : Pair → Pair) (B V Q L : Op) (t T d h E M σ : ℝ) where
  X : Op
  target : ‖B‖ ≤ E
  source : ‖V‖ ≤ E
  outer : ‖X‖ ≤ E
  initial : ∀ i, ¬ start (z i) → ‖action h (b i) * V‖ ≤ E*h^M
  terminal : ∀ i, ¬ goal (z i) → ‖B * action h (b i)‖ ≤ E*h^M
  spectral : ‖(1-X - action h α) * L‖ ≤ E*h^M
  far : ∀ τ ∈ Icc 0 T, Walls X V Q (speed h t) τ h E M
  products : ∀ i k, Products (action h (b k)) (action h (b i)) Q (z k) (z i) W
    (tube (z k) Y t d σ (order M)) t d h E M

def Analytic (m : ℝ → Plane → ℝ) (b c : Kernel) (B D : ℝ → Op)
    (χ : ℝ → ℝ) (T ε : ℝ) : Prop :=
  ∃ p : Program χ, ∀ σ a, Limit m σ a →
    ∃ (K : Set Pair) (α : Pair → ℝ) (r : ℝ),
      IsCompact K ∧ ContDiff ℝ ∞ α ∧ (∀ z, α z ≠ 0 → z ∈ K) ∧ 0 < r ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ (j : ℕ) (z : Fin j → Pair) (f : Fin j → Pair → ℝ),
        (∀ i, z i ∈ K) → (∀ i, ContDiff ℝ ∞ (f i)) →
        (∀ i y, f i y ≠ 0 → ‖y-z i‖ ≤ d^2) →
        ∀ v ∈ Icc (0:ℝ) 1, ∀ N : ℕ, ∀ᶠ E : ℝ in atTop,
          ∀ᶠ l in atTop, ∀ t, |t| ≤ T →
            let h := σ l
            let J := P1S4Resolvent.resolvent (m h) h
            Nonempty (LocalEstimates (start m c χ r ε h) (goal b ε h) α z f
              (Hamilton a) (Hamilton (m h)) (B h) (propagator J χ h 0 * (D h)†)
              (p.Q J) (p.L J h) t T d h E N v)

theorem uniform_boxes {j : ℕ} {z : Fin j → Pair} {f : Fin j → Pair → ℝ}
    {d : ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hs : ∀ i y, f i y ≠ 0 → ‖y-z i‖ ≤ d^2) :
    ∃ C : ℝ, ∀ h > 0, ∀ i, ‖action h (f i)‖ ≤ C := by
  have hl (i : Fin j) : Limited (d^2+‖z i‖) (f i) := by
    refine ⟨hf i,?_⟩
    intro y hy
    by_contra hn
    exact hy.not_ge ((norm_le_norm_sub_add y (z i)).trans (add_le_add (hs i y hn) le_rfl))
  choose V hV hv using fun i => action_fixed (hl i)
  exact ⟨∑ i, V i,fun h hh i => (hv i h hh).trans
    (Finset.single_le_sum (fun k _ => (hV k).le) (Finset.mem_univ i))⟩

#print axioms uniform_boxes
end Helmholtz.P1S4Test
end

/-! Lemma 4.2, C. The order of quantifiers is important.
The geometric mesh and a fixed finite decomposition are chosen
before the number of iterations or the frequency threshold. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean
open scoped InnerProduct
namespace Helmholtz.P1S4Test

theorem enlargement {K : Set Pair} (hK : IsCompact K) :
    ∃ L : Set Pair, IsCompact L ∧ K ⊆ L ∧ ∀ x ∈ K, ∀ z, ‖z-x‖ ≤ 1 → z ∈ L := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨closedBall 0 (1+R),isCompact_closedBall _ _,?_,?_⟩
  · intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact (hR _ hx).trans (le_add_of_nonneg_left zero_le_one)
  intro x hx z hz
  rw [mem_closedBall,dist_zero_right]
  exact (norm_le_norm_sub_add z x).trans (add_le_add hz (hR _ hx))

variable {m : ℝ → Plane → ℝ} {b c : Kernel} {B D : ℝ → Op}
    {χ : ℝ → ℝ} {T ε : ℝ}

set_option maxHeartbeats 800000 in
theorem Analytic.static (H : Analytic m b c B D χ T ε) : Static m b c B D χ T ε := by
  obtain ⟨p,hp⟩ := H
  refine ⟨p,?_⟩
  intro σ a hl
  obtain ⟨K,α,r,hK,hα,hs,hr,h₁⟩ := hp σ a hl
  obtain ⟨L,hL,hKL,hb⟩ := enlargement hK
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn
    (P1S4Jet.continuous hl.2.1 hl.2.2.1).continuousOn
  let C := |A|+12
  have hC : 0 < C := by unfold C; positivity
  have hv : ∀ z ∈ K, ‖Hamilton a z‖+12 ≤ C :=
    fun z hz => add_le_add ((hA z hz).trans (le_abs_self _)) le_rfl
  refine ⟨L,hL,?_⟩
  intro ν hw ho hz hY
  refine ⟨C,r,hC.le,hr,?_⟩
  have ht : Tendsto (fun d => C*d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=C)).mul
      (show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  have hν : Tendsto (fun d => ν (C*d)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [hz,Function.comp_def] using ho.tendsto.comp ht
  filter_upwards [h₁,geometry hl hL hw ho hz hY hC,self_mem_nhdsWithin,
    ht.eventually (Iio_mem_nhds zero_lt_one),hν.eventually (Iio_mem_nhds zero_lt_one)]
    with d he hg hd hd' hν'
  have hdp : 0 < d := hd
  have hbuf : ∀ x ∈ K, ∀ z, ‖z-x‖ ≤ C*d → z ∈ L :=
    fun x hx z hs => hb x hx z (hs.trans (show C*d < 1 from hd').le)
  have hs' : ν (C*d) ∈ Icc (0:ℝ) 1 :=
    ⟨hz.ge.trans (hw (mul_pos hC hdp).le),(show ν (C*d) < 1 from hν').le⟩
  obtain ⟨j,z,f,hz',hf,hf',hpart⟩ := partition_operator hK hα hs hdp
  obtain ⟨U,hU⟩ := uniform_boxes hf hf'
  refine ⟨j,?_⟩
  intro N
  obtain ⟨V,_,hV⟩ := tube_bound hK hdp (V:=Hamilton a) (C:=C)
    (fun x hx => (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 12)).trans (hv x hx))
    (ν (C*d)) (order N) 0
  obtain ⟨E,hE,h₀,h₂,h₃⟩ := ((he j z f hz' hf hf' _ hs' N).and
    ((eventually_ge_atTop (1:ℝ)).and ((eventually_ge_atTop U).and
      (eventually_ge_atTop V)))).exists
  refine ⟨E,h₀,?_⟩
  filter_upwards [hE,hg,hl.1.eventually self_mem_nhdsWithin] with l h₄ h₅ hh t ht'
  have hh' : 0 < σ l := hh
  obtain ⟨G⟩ := h₄ t ht'
  refine ⟨⟨G.X,fun i => action (σ l) (f i),z,fun i => hKL (hz' i),G.target,G.source,
    fun i => (hU _ hh' i).trans h₂,G.outer,G.initial,G.terminal,?_,G.far,?_⟩⟩
  · rw [hpart _ hh']
    exact G.spectral
  intro i k hn
  exact (G.products i k).walls
    (h₅ _ (hKL (hz' k)) (hbuf _ (hz' k)) (hv _ (hz' k)) _ t hn _) hdp hh'
    (zero_le_one.trans h₀) (fun s hs => (hV _ (hz' k) t s hs _ hh').trans h₃)

#print axioms enlargement
#print axioms Analytic.static
end Helmholtz.P1S4Test
end

/-! Lemmas 4.2, 4.4 and 4.7, C. The same local calculus
serves the general medium, its translated dilates, and the two
legs of the low-frequency product. -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Profile
namespace Helmholtz.P1S4Test

def LocalCalculus : Prop :=
  ∀ (m : ℝ → Plane → ℝ) (b c : Interfaces.Kernel) (B D : ℝ → Op) (χ : ℝ → ℝ) (T ε : ℝ),
    Smoothing m → Cutoff b B → Cutoff c D → Profile χ → 0 ≤ T → 0 < ε →
    Analytic m b c B D χ T ε

theorem LocalCalculus.calculus (h : LocalCalculus) : Calculus :=
  fun m b c B D χ T ε hm hb hc hχ hT he =>
    (h m b c B D χ T ε hm hb hc hχ hT he).static

#print axioms LocalCalculus.calculus
end Helmholtz.P1S4Test
end
