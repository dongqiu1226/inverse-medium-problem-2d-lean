import NextB3Support

/-! main.tex 1772–1774. Recover every endpoint condition in the
nonstationary integration by parts from the support of the two amplitudes. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1000000

def reducedPhase (F : Optics) (q : PairX) (x : ℝ) := F.phase q x / gapRadius q

variable {L δ core sep z T H M d : ℝ} {F : Optics} {q : PairX}
  {a : ℝ → ℝ} {b : ℝ → ℂ} {n : ℕ} {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem shift_deriv {f : ℝ → K} (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (fun x => f (x+t)) = fun x => deriv f (x+t) := by
  funext x
  have he := (hf (x+t)).hasDerivAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).add_const t)
  simpa only [Function.comp_def,ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply,one_smul] using he.deriv

theorem ctrl_shift {f : ℝ → K} (hf : Controlled n T f) (t : ℝ) :
    Controlled n T (fun x => f (x+t)) := by
  induction n generalizing f with
  | zero =>
    rw [Controlled]
    exact ⟨hf.cont.comp (continuous_id.add continuous_const),fun _ => hf.value _⟩
  | succ n ih =>
    rw [Controlled] at hf
    rw [Controlled,shift_deriv hf.1]
    exact ⟨hf.1.comp (differentiable_id.add (differentiable_const t)),
      ih hf.2.1,ih hf.2.2⟩

theorem ctrl_fst (ha : Controlled (n+1) T a) (l h : ℝ) :
    First a (deriv a) l h :=
  ⟨fun x _ => (ctrl_diff ha x).hasDerivAt,(ctrl_next ha).cont.continuousOn⟩

theorem ctrl_fstZ (hb : Controlled (n+1) T b) (l h : ℝ) :
    FirstZ b (deriv b) l h :=
  ⟨fun x _ => (ctrl_diff hb x).hasDerivAt,(ctrl_next hb).cont.continuousOn⟩

variable (w : Windows L core sep)

theorem at_edge {x : ℝ} (ha : tsupport a ⊆ patch L δ z) (hb : tsupport b ⊆ patch L δ z)
    (hx : x+z ∉ patch L δ z) :
    arcReal a z x = 0 ∧ deriv (arcReal a z) x = 0 ∧ arcComplex b z x = 0 := by
  have hn : x+z ∉ tsupport a := fun h => hx (ha h)
  refine ⟨by simp [arcReal,image_eq_zero_of_notMem_tsupport hn],?_,
    by unfold arcComplex; exact image_eq_zero_of_notMem_tsupport (show x+z ∉ tsupport b from fun h => hx (hb h))⟩
  have he : arcReal a z =ᶠ[𝓝 x] fun _ => 0 := by
    have hv : ∀ᶠ y in 𝓝 x, y+z ∉ tsupport a :=
      (continuousAt_id.add continuousAt_const).eventually
        (isClosed_closure.isOpen_compl.mem_nhds (show x+z ∈ (tsupport a)ᶜ from hn))
    filter_upwards [hv] with y hy
    simp [arcReal,image_eq_zero_of_notMem_tsupport hy]
  rw [he.deriv_eq]
  simp

theorem support_cut {l h t : ℝ} (ha : tsupport a ⊆ patch L δ z)
    (hb : tsupport b ⊆ patch L δ z) (hl : l ≤ h) (hh : h ≤ l+L)
    (hz : ∀ s ∈ Ioc h (l+L), s+t ∉ patch L δ z) :
    withinPeriod a b t l h L :=
  ⟨hl,hh,fun s hs => ⟨image_eq_zero_of_notMem_tsupport (show s+t ∉ tsupport a from
    fun h => hz s hs (ha h)),image_eq_zero_of_notMem_tsupport (show s+t ∉ tsupport b from
    fun h => hz s hs (hb h))⟩⟩

theorem away (ha : Controlled 3 T a) (hb : Controlled 1 T b)
    (hsa : tsupport a ⊆ patch L w.δ z) (hsb : tsupport b ⊆ patch L w.δ z)
    (hf : Controlled 3 H (reducedPhase F q))
    (hn : ∀ e, 2*w.η ≤ chord L z (F.endpoint q e))
    (hs : ∀ t, (∀ e, w.η ≤ chord L (F.endpoint q e) t) →
      d ≤ |deriv (reducedPhase F q) t|) (hT : T ≤ M) (hH : H ≤ M) :
    OffChart F q a b L w.r M d := by
  obtain ⟨hl,hr,he⟩ := w.edge z
  obtain ⟨hl₀,hl₁,hlb⟩ := at_edge hsa hsb hl
  obtain ⟨hr₀,hr₁,hrb⟩ := at_edge hsa hsb hr
  have hw : withinPeriod a b z (-w.r) w.r L :=
    support_cut hsa hsb (by linarith [w.radius]) (by linarith [w.short,w.small]) he
  have hf' := ctrl_shift hf z
  have hg : Controlled 3 T (arcReal a z) := (ctrl_shift ha z).complexify
  have hB : Controlled 1 T (arcComplex b z) := ctrl_shift hb z
  have hv := ctrl_next hf'
  have hv' := ctrl_next hv
  have hg' := ctrl_next hg
  refine ⟨fun e => image_eq_zero_of_notMem_tsupport (show F.endpoint q e ∉ tsupport a from
    fun h => w.outside (hn e) (hsa h)), z,_,_,_,_,_,_,hw,ctrl_fst hf' _ _,
    ⟨ctrl_fst hv _ _,ctrl_fst hv' _ _⟩,?_,ctrl_fstZ hg _ _,ctrl_fstZ hg' _ _,
    ⟨hl₀,hr₀⟩,⟨hl₁,hr₁⟩,?_,ctrl_fstZ hB _ _,⟨hlb,hrb⟩,?_⟩
  · intro x hx
    refine ⟨?_,(hv'.value x).trans hH,((ctrl_next hv').value x).trans hH⟩
    rw [shift_deriv (ctrl_diff hf)]
    exact hs _ fun e => w.slope_region (hn e) hx
  · exact fun x _ => ⟨(hg.value x).trans hT,(hg'.value x).trans hT,
      ((ctrl_next hg').value x).trans hT⟩
  exact fun x _ => ⟨(hB.value x).trans hT,((ctrl_next hB).value x).trans hT⟩

#print axioms ctrl_shift
#print axioms away
end Helmholtz.Simple.Upper.Adaptive
end
