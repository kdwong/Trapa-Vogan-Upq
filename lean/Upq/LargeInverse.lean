import Upq.RegularExchange

/-! # Cancellation of the reversed passage at a large integral displacement -/

noncomputable section
open Filter LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Upq.Specialization
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}

namespace Space

theorem large_exchange (hl : L.Rational) (η : Weight n) {i j : Fin n} (hij : i ≠ j) :
    ∀ᶠ z : ℝ in atTop, ∀ x ∈ L.weight η,
      L.exchange η i j (-z) (L.exchange η i j z x) = x := by
  let e := Module.finBasis ℂ (L.weight η)
  have hv (x : L.V) (hx : x ∈ L.weight η) :
      ∀ᶠ z : ℝ in atTop, L.exchange η i j (-z) (L.exchange η i j z x) = x := by
    obtain ⟨v,hv,hs⟩ := hl.strings hij hx
    have h (k) : ∀ᶠ z : ℝ in atTop,
        L.exchange η i j (-z) (L.exchange η i j z (v k)) = v k := by
      obtain ⟨m,hm⟩ := hs k
      filter_upwards [eventually_gt_atTop ((diff η i j:ℝ)/2 + m + 1)] with z hz
      have he := scalar_inverse (diff η i j) m (x := z) (by
        intro l h
        have he : (l:ℝ) < m := by exact_mod_cast h
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) l,Nat.cast_nonneg (α := ℝ) (diff η i j)])
      rw [hm.exchange,map_smul,hm.exchange,smul_smul,← Complex.ofReal_mul,he,
        Complex.ofReal_one,one_smul]
    filter_upwards [eventually_all.mpr h] with z hz
    rw [← hv,map_sum,map_sum]
    exact sum_congr rfl fun k _ ↦ hz k
  filter_upwards [eventually_all.mpr (fun k ↦ hv (e k).val (e k).property)] with z hz
  have he : (L.exchange η i j (-z)) ∘ₗ L.exchange η i j z ∘ₗ (L.weight η).subtype =
      (L.weight η).subtype := e.ext hz
  exact fun x hx ↦ DFunLike.congr_fun he ⟨x,hx⟩

theorem travel_cancel (hm : M.Rational) {s : Fin n → ℝ} {w : List (Fin n)}
    (he : ∀ i ∈ w, ∀ x ∈ M.weight (frontWeight η b),
      M.exchange (frontWeight η b) 0 i.succ (s i)
        (M.exchange (frontWeight η b) 0 i.succ (t i) x) = x)
    {x : M.V} (hx : x ∈ M.weight (frontWeight η b)) :
    M.travel η b s w (M.travel η b t w.reverse x) = x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons,travel_append,travel,travel,travel,Module.End.mul_apply,
      Module.End.mul_apply,Module.End.mul_apply,Module.End.one_apply,
      he i List.mem_cons_self _ (travel_weight hm _ _ hx)]
    exact ih fun j hj ↦ he j (List.mem_cons_of_mem _ hj)

end Space
end Upq.Angular
