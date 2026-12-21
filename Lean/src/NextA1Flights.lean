import NextA1Triplet

/-! The first and third legs travel backwards, the middle leg forwards.
Auxiliary frequency screens have radius twice the symbol box. The loss
in passing through the first insertion is below the fixed 64r gap. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set Filter Topology
open Helmholtz.P1Path Helmholtz.P1S4Actual Helmholtz.P1S4Moving
open Helmholtz.P1S4Reference Helmholtz.P1S4RawProp
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding (Fn)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (Motion FlowNear broken tests)

variable {m n : ℝ → Plane → ℝ} {w : Fn} {Z : Set Phase} {r T h : ℝ}

def RayLeg.hits (L : RayLeg m r) (h t : ℝ) :=
  FlowNear (m h) (2*r) t (tsupport (Function.uncurry L.c))
    (tsupport (Function.uncurry L.b))

theorem RayLeg.track (L : RayLeg m r) (cal : Calculus) (M : Motion m)
    (hT : 0 ≤ T) (hr : 0 < r) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ∀ z, D*h^N < ‖L.W h t z‖ → L.hits h t := by
  have ch := (cal m _ _ _ _ L.χ T r M.smooth L.out.cutoff L.incoming.cutoff
    L.energy hT hr).charts M.smooth M.flow
  have rapid := P1S4Global.rapid m M.smooth M.unique M.flow M.solves _ _ L.χ _ hT hr ch
  obtain ⟨D,hD,hk⟩ := (pair_data m T L.energy L.out L.incoming
    L.beginNear L.endNear).point_rapid rapid N
  refine ⟨D,hD,?_⟩
  filter_upwards [hk,Late.reverse_separated M hr (le_refl (2*r)) L.c L.b L.χ]
    with h h₁ h₂ t ht z hlarge
  by_contra hmiss
  exact hlarge.not_ge (h₁ t ht (h₂ t hmiss) z)

theorem Triplet.mismatch (K : Triplet m n Z r) (H : ChainReady w Z T r)
    (hm : C1Close (m h) w r) (hn : C1Close (n h) w r)
    (hdm : ContDiff ℝ 1 (m h)) (hdn : ContDiff ℝ 1 (n h))
    (t : Times) (ht : ∀ i, |t i| ≤ T) (ht₁ : 0 ≤ t 1)
    (hl : K.first.hits h (-(t 0))) (hc : K.second.hits h (t 1))
    (hr' : K.third.hits h (-(t 2)))
    (ha : dist K.first.stop.1 K.second.start.1 ≤ 4*r)
    (hb : dist K.second.stop.1 K.third.stop.1 ≤ 4*r) :
    5*r < ‖K.first.stop.2 - K.second.start.2‖ ∨
    5*r < ‖K.second.stop.2 + K.third.stop.2‖ := by
  have hr := H.pos
  obtain ⟨d,hd,hgap⟩ := H.gap
  rcases lt_or_ge (5*r) ‖K.first.stop.2 - K.second.start.2‖ with hp|hp
  · exact Or.inl hp
  have hlink : dist K.first.stop K.second.start ≤ 5*r :=
    transfer_constraint (by linarith) hp
  obtain ⟨x,hx,A,hA,B,hB,h₀,h₁⟩ := hl
  obtain ⟨y,hy,C,hC,D,hD,h₄,h₅⟩ := hr'
  obtain ⟨z,hz,E,hE,F,hF,h₂,h₃⟩ := hc
  have extend {u : Fn} (hu : C1Close u w r) : C1Close u w d :=
    fun p => ⟨(hu p).1.trans (by linarith),(hu p).2.trans (by linarith)⟩
  let Q := (K.z,-(t 0),t 1,-(t 2))
  have hQ : Q ∈ tests Z T :=
    ⟨K.active,abs_le.mp (by rw [abs_neg]; exact ht 0),⟨ht₁,(abs_le.mp (ht 1)).2⟩,
      abs_le.mp (by rw [abs_neg]; exact ht 2)⟩
  have hchain : broken w d Q K.second.stop K.third.stop := by
    refine ⟨m h,n h,m h,x,y,z,extend hm,extend hn,extend hm,hdm,hdn,hdm,hx,hy,hz,
      ?_,?_,?_,?_,?_⟩
    · change dist (x 0) K.z ≤ d
      linarith only [dist_triangle (x 0) A K.z,dist_triangle A K.first.start K.z,
        K.first.beginNear _ hA,K.output₁,h₀,hd,hr]
    · change dist (y 0) K.z ≤ d
      linarith only [dist_triangle (y 0) C K.z,dist_triangle C K.third.start K.z,
        K.third.beginNear _ hC,K.output₂,h₄,hd,hr]
    · change dist (z 0) (x (-(t 0))) ≤ d
      rw [dist_comm]
      linarith only [dist_triangle (x (-(t 0))) B (z 0),
        dist_triangle B K.first.stop (z 0),dist_triangle K.first.stop K.second.start (z 0),
        dist_triangle K.second.start E (z 0),K.first.endNear _ hB,hlink,
        show dist K.second.start E ≤ r by rw [dist_comm]; exact K.second.beginNear _ hE,
        show dist E (z 0) ≤ 2*r by rw [dist_comm]; exact h₂,h₁,hd,hr]
    · change dist K.second.stop (z (t 1)) ≤ d
      rw [dist_comm]
      linarith only [dist_triangle (z (t 1)) F K.second.stop,h₃,K.second.endNear _ hF,hd,hr]
    · change dist K.third.stop (y (-(t 2))) ≤ d
      rw [dist_comm]
      linarith only [dist_triangle (y (-(t 2))) D K.third.stop,h₅,K.third.endNear _ hD,hd,hr]
  rcases hgap Q hQ _ _ hchain with hs|hs
  · linarith
  exact Or.inr (by linarith)

end Helmholtz.Nontrapping.ShellGain.Early
end
