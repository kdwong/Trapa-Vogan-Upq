import Upq.Translation
import Mathlib.Tactic.Abel

/-! # Tensoring a compact module by a power of the determinant -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} (L : Space n) (r : ℤ)

abbrev twist : Space n where
  V := L.V
  E i j := L.E i j + (if i = j then (r : ℂ) else 0) • (1 : Module.End ℂ L.V)

theorem twist_apply (i j : Fin n) (v : L.V) :
    (L.twist r).E i j v = L.E i j v + (if i = j then (r : ℂ) else 0) • v := rfl

theorem twist_off {i j : Fin n} (h : i ≠ j) (v : L.V) :
    (L.twist r).E i j v = L.E i j v := by rw [twist_apply,if_neg h,zero_smul,add_zero]

theorem twist_weight (γ : Weight n) (v : L.V) :
    v ∈ (L.twist r).weight (translate γ r) ↔ v ∈ L.weight γ := by
  rw [mem_weight,mem_weight]
  apply forall_congr'
  intro i
  rw [twist_apply,if_pos rfl,translate,Int.cast_add,add_smul,add_left_inj]

variable {L}

theorem Rational.twist_bracket (h : L.Rational) (i j k l : Fin n) (x : L.V) :
    (L.twist r).E i j ((L.twist r).E k l x) - (L.twist r).E k l ((L.twist r).E i j x) =
    (if j = k then (L.twist r).E i l x else 0) -
    (if i = l then (L.twist r).E k j x else 0) := by
  rw [twist_apply,twist_apply,twist_apply,twist_apply,map_add,map_add,map_smul,map_smul,
    smul_add,smul_add,smul_comm (if i = j then (r : ℂ) else 0) (if k = l then (r : ℂ) else 0),
    sub_eq_iff_eq_add.mp (h.bracket i j k l x)]
  by_cases hj : j = k <;> by_cases hi : i = l
  · subst k l
    rw [if_pos rfl,if_pos rfl,if_pos rfl,if_pos rfl,twist_apply,twist_apply,
      if_pos rfl,if_pos rfl]
    abel
  · subst k
    rw [if_pos rfl,if_neg hi,if_pos rfl,if_neg hi,L.twist_off r hi]
    abel
  · subst l
    rw [if_neg hj,if_pos rfl,if_neg hj,if_pos rfl,L.twist_off r (Ne.symm hj)]
    abel
  · rw [if_neg hj,if_neg hi,if_neg hj,if_neg hi]
    abel

theorem Rational.twist (h : L.Rational) : (L.twist r).Rational := by
  refine ⟨h.twist_bracket r,?_,?_⟩
  · intro i j v w
    rw [twist_apply,twist_apply,inner_add_left,inner_add_right,h.hermitian,
      inner_smul_left,inner_smul_right]
    by_cases he : i = j
    · subst j
      simp
    · simp [he,Ne.symm he]
  · intro v
    refine Submodule.span_mono ?_ (h.integral v)
    rintro x ⟨γ,hx⟩
    exact ⟨translate γ r,(L.twist_weight r γ x).mpr hx⟩

theorem Simple.twist {δ : Weight n} (h : L.Simple δ) :
    (L.twist r).Simple (translate δ r) := by
  refine ⟨h.rational.twist r,translate_antitone h.dominant r,?_,?_⟩
  · intro S hs hn
    apply h.irreducible S _ hn
    intro i j v hv
    have he := hs i j v hv
    rw [twist_apply] at he
    exact (S.add_mem_iff_left (S.smul_mem _ hv)).mp he
  · obtain ⟨x,hx,hn,hk⟩ := h.highest
    exact ⟨x,(L.twist_weight r δ x).mpr hx,hn,fun i j hij ↦
      (L.twist_off r hij.ne x).trans (hk i j hij)⟩

end Upq.Angular.Space
