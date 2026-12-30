import Upq.NumericalSum
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Passing the extra operator across the ordered product -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V} (h : Fusion H J B)

open Set
include h

theorem factor_list (t : ℝ) (i : Fin d) (l : List (Fin d)) (hi : i ∉ l) (x : V) :
    (l.map (factor J t)).prod (B i.succ i.val x) =
    B i.succ i.val ((l.map (factor J t)).prod x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hi
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply,factor]
    rw [ih hi.2,h.away_num (Fin.succ_ne_zero i) ((Fin.succ_injective _).ne hi.1)]

theorem list_factor (t : ℝ) (i : Fin d) (l : List (Fin d)) (hi : i ∉ l) (x : V) :
    factor J t i ((l.map fun j ↦ B j.succ j.val).prod x) =
    (l.map fun j ↦ B j.succ j.val).prod (factor J t i x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hi
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply,factor]
    rw [h.away_num (Fin.succ_ne_zero j) ((Fin.succ_injective _).ne (Ne.symm hi.1))]
    exact congrArg _ (ih hi.2)

theorem extra_list (t : ℝ) (l : List (Fin d)) (hl : l.Nodup) (x : V) :
    (l.map (factor J t)).prod ((l.map fun i ↦ B i.succ i.val).prod (B 0 (-t) x)) =
    B 0 (-t) ((l.map fun i ↦ B i.succ i.val).prod ((l.map (factor J t)).prod x)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply]
    have he := h.exchange i.succ 0 (Fin.succ_ne_zero _) i.val (-t)
    rw [h.symmetric i.succ,sub_neg_eq_add,add_comm _ t] at he
    rw [h.factor_list t i _ hi,ih hl,factor,he,← show factor J t i = numerical (J 0 i.succ) (t+i.val) from rfl,h.list_factor t i _ hi]

theorem extra_generic {t : ℝ} (ht : ∀ k : ℕ, k ≤ d → (t:ℂ)+k ≠ 0) {x : V}
    (hx : x ∈ Fixed (tail J)) :
    numerical (extraSum J) t (laterProduct B (B 0 (-t) x)) =
      B 0 (-t) (laterProduct B (numerical (extraSum J) t x)) := by
  obtain ⟨c,hc,he⟩ := h.scalar_factor ht
  have hh := h.extra_list t _ (List.nodup_finRange d) x
  have hs : ((List.finRange d).map fun i ↦ B i.succ i.val).prod = laterProduct B := by
    rw [laterProduct,products,List.ofFn_eq_map]
  rw [hs,he _ (h.later_fixed (h.extra_fixed hx _)),he x hx,map_smul,map_smul] at hh
  exact smul_right_injective _ hc hh

theorem extra_exchange [FiniteDimensional ℂ V] {x : V} (hx : x ∈ Fixed (tail J)) (t : ℝ) :
    numerical (extraSum J) t (laterProduct B (B 0 (-t) x)) =
      B 0 (-t) (laterProduct B (numerical (extraSum J) t x)) := by
  have hd := (Set.countable_range (fun k : ℕ ↦ -(k:ℝ))).dense_compl ℝ
  have he : (fun s : ℝ ↦ numerical (extraSum J) s (laterProduct B (B 0 (-s) x))) =
      fun s ↦ B 0 (-s) (laterProduct B (numerical (extraSum J) s x)) := by
    refine Continuous.ext_on hd ?_ ?_ ?_
    · have hb : Continuous (fun s : ℝ ↦ B 0 (-s) x) :=
        (h.cont 0).comp (continuous_id.neg.prodMk continuous_const)
      have hg := (laterProduct B).continuous_of_finiteDimensional.comp hb
      exact (Complex.continuous_ofReal.smul hg).add
        ((extraSum J).continuous_of_finiteDimensional.comp hg)
    · refine (h.cont 0).comp (continuous_id.neg.prodMk
        ((laterProduct B).continuous_of_finiteDimensional.comp (f := fun s : ℝ ↦ numerical (extraSum J) s x) ?_))
      exact (Complex.continuous_ofReal.smul continuous_const).add continuous_const
    · intro s hs
      apply h.extra_generic _ hx
      intro k _ hek
      exact hs ⟨k,(eq_neg_of_add_eq_zero_left (by exact_mod_cast hek : s + k = 0)).symm⟩
  exact congrFun he t

end Fusion
end Upq.Hermitian
