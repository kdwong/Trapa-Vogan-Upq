import SharedGK.Modules.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Complex.Basic

/-! Left-relation quotients are unchanged by nonzero rescaling and algebra equivalence. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

theorem span_range_smul_ne_zero
    {A M S : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup M] [Module A M]
    [Module ℂ M] [IsScalarTower ℂ A M] (v : S → M) (c : S → ℂ) (hc : ∀ s, c s ≠ 0) :
    Submodule.span A (Set.range fun s ↦ c s • v s) = Submodule.span A (Set.range v) := by
  rw [Submodule.span_range_eq_iSup, Submodule.span_range_eq_iSup]
  apply iSup_congr
  intro s
  exact Submodule.span_singleton_group_smul_eq A (Units.mk0 (c s) (hc s)) (v s)

theorem algEquiv_left_span
    {A B S : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (v : S → A) :
    ((Submodule.span A (Set.range v)).restrictScalars ℂ).map e.toLinearMap =
      (Submodule.span B (Set.range fun s ↦ e (v s))).restrictScalars ℂ := by
  have he : (Ideal.span (Set.range v)).map e.toRingEquiv = Ideal.span (Set.range fun s ↦ e (v s)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  ext y
  change (∃ x ∈ (Ideal.span (Set.range v) : Ideal A), e x = y) ↔
    y ∈ (Ideal.span (Set.range fun s ↦ e (v s)) : Ideal B)
  rw [← he]
  exact (Ideal.mem_map_of_equiv e.toRingEquiv y).symm

theorem exists_scaled_relation_quotient_equiv
    {A B S : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (r : S → A) (t : S → B) (c : S → ℂ)
    (hc : ∀ s, c s ≠ 0) (hr : ∀ s, e (r s) = c s • t s) :
    let J := Submodule.span A (Set.range r)
    let K := Submodule.span B (Set.range t)
    ∃ q : (A ⧸ J) ≃ₗ[ℂ] (B ⧸ K),
      (∀ a, q (J.mkQ a) = K.mkQ (e a)) ∧ ∀ a x, q (a • x) = e a • q x := by
  intro J K
  have he : (J.restrictScalars ℂ).map e.toLinearMap = K.restrictScalars ℂ := by
    calc
      (J.restrictScalars ℂ).map e.toLinearMap =
          (Submodule.span B (Set.range fun s ↦ e (r s))).restrictScalars ℂ := algEquiv_left_span e r
      _ = (Submodule.span B (Set.range fun s ↦ c s • t s)).restrictScalars ℂ := by simp only [hr]
      _ = K.restrictScalars ℂ := congrArg (Submodule.restrictScalars ℂ) (span_range_smul_ne_zero t c hc)
  let q : (A ⧸ J) ≃ₗ[ℂ] (B ⧸ K) :=
    Submodule.Quotient.equiv (J.restrictScalars ℂ) (K.restrictScalars ℂ) e.toLinearEquiv he
  have hq (a : A) : q (J.mkQ a) = K.mkQ (e a) := rfl
  refine ⟨q, hq, fun a x ↦ ?_⟩
  obtain ⟨u, rfl⟩ := J.mkQ_surjective x
  calc
    q (a • J.mkQ u) = q (J.mkQ (a * u)) := congrArg q (J.mkQ.map_smul a u).symm
    _ = K.mkQ (e a * e u) := by rw [hq, map_mul]
    _ = e a • q (J.mkQ u) := by rw [hq, ← K.mkQ.map_smul]; rfl

end ClassicalFPP.SectionFive
