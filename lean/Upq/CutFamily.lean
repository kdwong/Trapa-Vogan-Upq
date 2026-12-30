import Upq.MarkedReturn
import Upq.StableRadical
import Upq.HighestExchange

/-! # Containment in the radical for a singular change of radial position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable {D : Rows}
variable {x : Row} {k : Fin (n+1)}

theorem highest_travel {U : Space (n+1)} (hu : U.Simple (frontWeight η b))
    {y : U.V} (hy : y ∈ U.weight (frontWeight η b)) (t : Fin n → ℝ) (l : List (Fin n)) :
    U.travel η b t l y = y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [travel,Module.End.mul_apply,highest_fixed hu.rational hu.dominant hy
      (hu.kill_highest hy) (Fin.succ_ne_zero _).symm,ih]

theorem through_lowest (ha : A.Presents D) {U : Space (n+1)}
    (hu : U.Simple (A.prepend x k).γ)
    {y : U.V} (hy : y ∈ U.weight (A.prepend x k).γ) :
    A.throughCut x k U y = y := by
  rw [prepend_γ] at hu hy
  have ho : y ∈ U.tailSpace.weight A.γ := by
    intro i
    have h := hy i.succ
    rw [front_old] at h
    exact h
  have he := fixes_highest ha hu.rational.tailSpace ho
    (fun i j h ↦ hu.kill_highest hy i.succ j.succ (Fin.succ_lt_succ_iff.mpr h))
  rw [throughCut,approach,returning,← show x.γ = x.u+x.v from rfl,Module.End.mul_apply,
    highest_travel hu hy,Module.End.mul_apply,he,Module.End.mul_apply,highest_travel hu hy,
    highest_travel hu hy]

def cutFamily (ha : A.Presents D) (hh : ∀ i, A.γ i ≤ x.γ)
    (hp : (A.prepend x k).Presents (x ::ₘ D)) : StableFamily (A.prepend x k) where
  vanishes U y := A.throughCut x k U y = 0
  natural := by
    intro U V hu hv f hf y _ he
    rw [throughCut,approach,returning,Module.End.mul_apply,Module.End.mul_apply,
      Module.End.mul_apply,travel_equiv hu hv f hf,
      opposition_map hu.tailSpace hv.tailSpace f (fun i j ↦ hf i.succ j.succ),
      travel_equiv hu hv f hf,travel_equiv hu hv f hf]
    exact (congrArg f he).trans (map_zero f)
  lowest := by
    intro U hu y hy he
    rwa [through_lowest ha hu hy] at he
  auxiliary := by
    intro U hu y hy he
    rw [cut_polynomial ha hh hp hu hy,he,map_zero]

end Order
end Upq.Angular
