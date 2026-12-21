import LimitNontrapping
import CenteredSmoothing

/- One cutoff radius and one escape time work for every member, for
every sufficiently small smoothing scale and both time directions.
The original nonsmooth coefficient is retained in the comparison. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {S : Set (Plane → ℝ)} {C R ρ : ℝ}

theorem uniform_smoothing (hS : S.Nonempty)
    (hc : ∀ m ∈ S, Coefficient m C) (hf : ∀ m ∈ S, flatOutside m R)
    (hl : ∀ m ∈ boundedClosure S C R, leaves m R) (hρ : R < ρ) :
    ∃ T r₀ : ℝ, 0 < T ∧ 0 < r₀ ∧
      ∀ m ∈ S, ∀ r ∈ Ioc (0:ℝ) r₀, ∃ n : Plane → ℝ,
        ContDiff ℝ ∞ n ∧ Coefficient n C ∧ flatOutside n ρ ∧
        C1Close m n (C*r) ∧ (∀ x, |n x-m x| ≤ C*r^2) ∧
        ∀ X P : ℝ → Plane, solves n X P → ∀ a b : ℝ,
          energy n X P a = 1 → ‖X a‖ ≤ ρ → T ≤ |b-a| → ρ < ‖X b‖ := by
  obtain ⟨T,η,ht,hη,h⟩ := closure_escape hS hc hf hl hρ.le
  obtain ⟨z,hz⟩ := hS
  have hC := (hc z hz).cp
  refine ⟨T,min (ρ-R) (η/C),ht,lt_min (sub_pos.mpr hρ) (div_pos hη hC),?_⟩
  intro m hm r hr
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr.2
  have hb : C*r ≤ η := by rw [mul_comm]; exact (le_div_iff₀ hC).mp hr₂
  obtain ⟨n,hs,hn,ho,hj,hv⟩ := smooth_second_order (hc m hm) (hf m hm) hr.1
  have hn' : flatOutside n ρ := fun x hx => ho x (by linarith)
  refine ⟨n,hs,hn,hn',hj,hv,h m (in_boundedClosure (hc m hm) (hf m hm) hm) n C hn hn' ?_⟩
  exact fun x => ⟨(hj x).1.trans hb,(hj x).2.trans hb⟩

theorem compact_single_medium (m : Plane → ℝ) : compactC1 {m} := by
  intro f hf
  refine ⟨m,mem_singleton _,id,strictMono_id,?_⟩
  intro δ hδ
  refine Eventually.of_forall fun i x => ?_
  have he : f (id i) = m := hf (id i)
  simp only [he,sub_self,abs_zero,norm_zero]
  exact ⟨hδ.le,hδ.le⟩

theorem single_smoothing {m : Plane → ℝ} {C R ρ : ℝ} (hm : Coefficient m C)
    (hf : flatOutside m R) (hl : leaves m R) (hρ : R < ρ) :
    ∀ ε : ℝ, 0 < ε → ∃ n : Plane → ℝ, ContDiff ℝ ∞ n ∧ Coefficient n C ∧
      flatOutside n ρ ∧ C1Close m n ε ∧ leaves n ρ := by
  have hR : R ≤ ρ+1 := by linarith
  have hflat : flatOutside m (ρ+1) := fun x hx => hf x (lt_of_le_of_lt hR hx)
  have hexit := hl.enlarge hm hf hR
  obtain ⟨T,η,ht,hη,h⟩ := robust_escape (R := ρ) (C := C) (compact_single_medium m)
    (by intro a ha; rw [show a = m from ha]; exact hm) (by intro a ha; rw [show a = m from ha]; exact hflat)
    (by intro a ha; rw [show a = m from ha]; exact hexit) (singleton_nonempty m)
  intro ε hε
  obtain ⟨n,hs,hn,ho,hc⟩ := smooth_approx hm hf hρ (lt_min hε hη)
  have hh (δ : ℝ) (hd : min ε η ≤ δ) : C1Close m n δ :=
    fun x => ⟨(hc x).1.trans hd,(hc x).2.trans hd⟩
  refine ⟨n,hs,hn,ho,hh ε (min_le_left _ _),?_⟩
  intro X P hx he hz
  exact ⟨T,ht.le,h m (mem_singleton _) n C hn ho (hh η (min_le_right _ _))
    X P hx 0 T he hz (by rw [sub_zero,abs_of_pos ht])⟩

#print axioms uniform_smoothing
#print axioms compact_single_medium
#print axioms single_smoothing
end Helmholtz.Concentration.Virial
end
