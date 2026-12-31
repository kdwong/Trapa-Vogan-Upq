/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Adapted for Lean 4.33 and the matrix units of Upq from
TauCeti/Algebra/Lie/GeneralLinear/Uniqueness.lean at
9a5cc9ccf8e5dc29d6fd1e212de824ac8db53632, section Exhaustion.
-/
import Upq.CompactRoots

/-! # Generation by the strictly lower triangular matrix units

We specialize the Lie span induction of Tau Ceti to the matrix unit
relations. The same argument applies to pairs of highest vectors.
-/

noncomputable section
namespace Upq.Angular
namespace Lowering
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (E : Fin n → Fin n → Module.End ℂ V) (v : V)

inductive Span : V → Prop
  | gen : Span v
  | zero : Span 0
  | add {x y} : Span x → Span y → Span (x+y)
  | smul (c : ℂ) {x} : Span x → Span (c • x)
  | lie {a b : Fin n} (h : b < a) {x} : Span x → Span (E a b x)

def span : Submodule ℂ V where
  carrier := {x | Span E v x}
  zero_mem' := .zero
  add_mem' := .add
  smul_mem' := .smul

variable {E v}

theorem stable {δ : Weight n}
    (br : ∀ i j k l x, E i j (E k l x) - E k l (E i j x) =
      (if j = k then E i l x else 0) - (if i = l then E k j x else 0))
    (hw : ∀ i, E i i v = (δ i : ℂ) • v) (hk : ∀ i j, i < j → E i j v = 0)
    {x : V} (hx : Span E v x) : ∀ i j, Span E v (E i j x) := by
  induction hx with
  | gen =>
    intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · rw [hk i j h]; exact .zero
    · rw [hw]; exact .smul _ .gen
    · exact .lie h .gen
  | zero => intro i j; rw [map_zero]; exact .zero
  | add _ _ ihy ihz => intro i j; rw [map_add]; exact .add (ihy i j) (ihz i j)
  | smul c _ ih => intro i j; rw [map_smul]; exact .smul _ (ih i j)
  | @lie a b h y _ ih =>
    intro i j
    rw [sub_eq_iff_eq_add.mp (br i j a b y)]
    refine .add ((span E v).sub_mem ?_ ?_) (.lie h (ih i j))
    · split; exact ih _ _; exact (span E v).zero_mem
    · split; exact ih _ _; exact (span E v).zero_mem

end Lowering
namespace Space
open Lowering Finset
open scoped InnerProductSpace
variable {n : ℕ} {L : Space n} {γ δ : Weight n} {v : L.V}

theorem Simple.generated (h : L.Simple δ) (hv : v ∈ L.weight δ) (hn : v ≠ 0)
    (hk : ∀ i j, i < j → L.E i j v = 0) (x : L.V) : Span L.E v x :=
  h.mem_stable (S := span L.E v)
    (fun i j _ hm ↦ stable h.rational.bracket (δ := δ) hv hk hm i j) hn Span.gen x

theorem Rational.distinct (h : L.Rational) {w : L.V} (hv : v ∈ L.weight δ)
    (hw : w ∈ L.weight γ) (hne : δ ≠ γ) : ⟪v,w⟫_ℂ = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have e := h.hermitian i i v w
  rw [hv i,hw i,inner_smul_left,inner_smul_right,map_intCast] at e
  exact (mul_eq_mul_right_iff.mp e).resolve_left (by exact_mod_cast hi)

theorem partial_box (i k : Fin n) : ∑ j ∈ Iic k, box i j = if i ≤ k then 1 else 0 := by
  simp [box]

theorem partial_changed (γ : Weight n) (i j k : Fin n) :
    ∑ l ∈ Iic k, (γ + box i - box j) l =
      (∑ l ∈ Iic k, γ l) + (if i ≤ k then 1 else 0) - (if j ≤ k then 1 else 0) := by
  simp only [Pi.sub_apply,Pi.add_apply,sum_sub_distrib,sum_add_distrib,partial_box]

theorem External.dominance {δ : Weight n} (hl : L.Simple δ)
    {γ : Weight n} {v : L.V} (hv : v ∈ L.weight γ) (hn : v ≠ 0) (k : Fin n) :
    ∑ i ∈ Iic k, γ i ≤ ∑ i ∈ Iic k, δ i := by
  obtain ⟨u,hu,hu₀,hk⟩ := hl.highest
  have aux (x : L.V) (hx : Span L.E u x) :
      ∀ (α : Weight n) (w : L.V), w ∈ L.weight α →
        (∑ i ∈ Iic k, δ i) < ∑ i ∈ Iic k, α i → ⟪x,w⟫_ℂ = 0 := by
    induction hx with
    | gen =>
      intro α w hw ht
      exact hl.rational.distinct hu hw (by rintro rfl; exact lt_irrefl _ ht)
    | zero => intros; exact inner_zero_left _
    | add _ _ ih ij =>
      intro α w hw ht
      rw [inner_add_left,ih α w hw ht,ij α w hw ht,add_zero]
    | smul c _ ih =>
      intro α w hw ht
      rw [inner_smul_left,ih α w hw ht,mul_zero]
    | @lie a b hab y _ ih =>
      intro α w hw ht
      rw [hl.rational.hermitian]
      apply ih _ _ (hl.rational.shift b a hw)
      rw [partial_changed]
      split_ifs <;> omega
  exact le_of_not_gt fun h ↦ hn (inner_self_eq_zero.mp
    (aux v (hl.generated hu hu₀ hk v) γ v hv h))

theorem Simple.kill_highest (h : L.Simple γ) {v : L.V} (hv : v ∈ L.weight γ)
    (i j : Fin n) (hij : i < j) : L.E i j v = 0 := by
  by_contra hn
  have hh := External.dominance h (h.rational.shift i j hv) hn i
  rw [partial_changed,if_pos le_rfl,if_neg hij.not_ge] at hh
  omega

theorem External.highestLine (h : L.Simple γ) : Module.finrank ℂ (L.weight γ) = 1 := by
  obtain ⟨u,hu,hu₀,hk⟩ := h.highest
  have e : L.weight γ = ℂ ∙ u := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
    intro x hx
    let S := ℂ ∙ u
    let y := x - S.starProjection x
    have hy : y ∈ L.weight γ := (L.weight γ).sub_mem hx
      (((Submodule.span_singleton_le_iff_mem _ _).mpr hu) ((S.orthogonalProjectionOnto x).property))
    have horth : y ∈ Sᗮ := S.sub_starProjection_mem_orthogonal x
    have hz : ∀ z, Span L.E u z → ⟪z,y⟫_ℂ = 0 := by
      intro z hz
      induction hz with
      | gen => exact (Submodule.mem_orthogonal _ _).mp horth _ (Submodule.mem_span_singleton_self u)
      | zero => exact inner_zero_left _
      | add _ _ ih ij => rw [inner_add_left,ih,ij,add_zero]
      | smul _ _ ih => rw [inner_smul_left,ih,mul_zero]
      | lie hab _ _ => rw [h.rational.hermitian,h.kill_highest hy _ _ hab,inner_zero_right]
    have he := sub_eq_zero.mp (show x - S.starProjection x = 0 from
      inner_self_eq_zero.mp (hz y (h.generated hu hu₀ hk y)))
    rw [he]
    exact (S.orthogonalProjectionOnto x).property
  rw [e,finrank_span_singleton hu₀]

end Space
end Upq.Angular
