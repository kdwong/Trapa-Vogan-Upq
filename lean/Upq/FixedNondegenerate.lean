import Upq.UpperReynolds
import Upq.AuxiliaryImage
import Upq.QuadraticAdjoint

/-! # Nondegeneracy on the upper invariants -/

noncomputable section
open Finset
namespace Upq.Aux
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V}
variable {H : Sesqui V} (hr : Compact.Rational E) (ha : TensorPair.UnitAdjoint E sign H)
    (hn : H.Nondegenerate)
include hr ha hn

theorem fixed_nondegenerate {x : V} (hx : FixedUpper E x)
    (ho : ∀ y, FixedUpper E y → H x y = 0) : x = 0 := by
  apply hn.1
  intro y
  let N := LinearMap.ker (H x)
  have h0 (a b : Fin p) (w : V) : E (.inl a) (.inl b) w ∈ N := by
    have he := ha (.inl b) (.inl a) x w
    rw [hx b a] at he
    change H x _ = 0
    simpa [sign] using he.symm
  obtain ⟨z,hz,he⟩ := Compact.upper_reynolds hr N (fun a b v _ ↦ h0 a b v) y
    (fun a b ↦ h0 a b y)
  change H x (y-z) = 0 at he
  rwa [map_sub,ho z hz,sub_zero] at he

theorem total_injective {t : ℝ} (hs : ∀ y ∈ fixed E, y ∈ image E t)
    {x : Fin n → V} (hx : x ∈ fixed E) (he : total (P E t) x = 0) :
    x = 0 := by
  have ho (y : Fin n → V) (hy : y ∈ fixed E) : ∑ i, H (x i) (y i) = 0 := by
    obtain ⟨u,_,rfl⟩ := hs y hy
    have hh : ∑ i, H (x i) (total (P E t) u i) =
        ∑ i, H (total (P E t) x i) (u i) := (column_adjoint ha (offset p n-t) x u).symm
    rw [hh,he]
    simp
  funext i
  apply fixed_nondegenerate hr ha hn (hx i)
  intro v hv
  have h := ho (atIndex i v) (at_fixed i hv)
  rw [sum_eq_single i] at h
  · simpa [atIndex] using h
  · intro j _ hj
    simp [atIndex,Ne.symm hj]
  · simp

end Upq.Aux
