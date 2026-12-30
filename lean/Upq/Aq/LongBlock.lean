import Upq.Aq.FallingRun
import Upq.Radii

/-! # Reaching the last endpoint when the first block extends below t -/

namespace Upq.Angular
open Multiset
variable {D R S W : Rows} {a b c t x y z : ℤ} {u v : Row} {r s : ℕ}


theorem Run.prepend (h : Run R (t+r) x) (hb : AtMost b R) :
    Run (portion b t r + R) t x := by
  induction r generalizing t with
  | zero => simpa [portion] using h
  | succ r ih =>
    rw [portion,cons_add]
    apply Run.step (atMost_add.mpr ⟨fun _ hm ↦ (portion_uniform b _ _ _ hm).le,hb⟩)
    apply ih
    rw [show t + 1 + r = t + ↑(r+1 : ℕ) by omega]
    exact h

theorem slices_le (hs : S ≤ D) (hr : R ≤ D) (hd : ∀ v ∈ S, v ∉ R) :
    S + R ≤ D := by
  apply Multiset.le_iff_count.mpr
  intro v
  rw [count_add]
  by_cases hv : v ∈ S
  · rw [count_eq_zero_of_notMem (hd v hv),add_zero]
    exact Multiset.le_iff_count.mp hs v
  · rw [count_eq_zero_of_notMem hv,zero_add]
    exact Multiset.le_iff_count.mp hr v

theorem Reach.prepend (h : Reach D (b-t+2) x) (hb : AtMost b D)
    (hp : portion b t (b-2*t+2).toNat ≤ D) (ht : 2*t < b) : Reach D t x := by
  obtain ⟨R,hr,hR⟩ := h
  let g := (b-2*t+2).toNat
  have e : b-t+2 = t+g := by unfold g; omega
  rw [e] at hR
  refine ⟨_,slices_le hp hr ?_,hR.prepend (hb.mono hr)⟩
  intro v hv hv'
  have h₁ := portion_upper _ _ _ _ hv
  have h₂ := hR.lower _ hv'
  unfold g at *
  omega

theorem long_block (hb : AtMost b D) (ht : 2*t < b)
    (hp : portion b t (b-2*t+2).toNat ≤ D) (hf : Falling D (b-t+1))
    (hu : u ∈ D) (hx : t ≤ u.u) : Reach D t u.u := by
  by_cases he : u.u < b-t+2
  · have hz : Reach D (b-t+2) (b-t+1) :=
      ⟨0,by simp,by rw [show b-t+1 = b-t+2-1 by omega]; exact Run.nil _⟩
    exact (hz.prepend hb hp ht).truncate (by omega) (by omega)
  have hh : Falling D (b-t+2) := fun L R hL hc s hs ↦ hf _ _ hL hc _ (by omega)
  apply Reach.prepend _ hb hp ht
  exact hh.reach (fun _ hm ↦ (hb _ hm).trans (by omega)) hu (by omega)

end Upq.Angular
