import Upq.Gram

/-! # The product formula in Lemma 2.1

Only commutation on the given cyclic vector is required. The adjoints
are with respect to the possibly indefinite ambient form. -/

noncomputable section
open Finset
open scoped ComplexOrder
namespace Upq
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V]

def HasAdjoints (H : Sesqui V) (A : Subalgebra ℂ (Module.End ℂ V)) : Prop :=
  ∀ a ∈ A, ∃ a' ∈ A, ∀ x y, H (a x) y = H x (a' y)

def doubleOrbit (A B : Subalgebra ℂ (Module.End ℂ V)) (v : V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (fun p : A × B ↦ p.1.val (p.2.val v)))

theorem adjoint_other {H : Sesqui V} (hH : H.IsSymm) {a a' : Module.End ℂ V}
    (h : ∀ x y, H (a x) y = H x (a' y)) (x y : V) : H (a' x) y = H x (a y) := by
  rw [← hH.eq y (a' x), ← h y x, hH.eq]

variable (H : Sesqui V) (A B : Subalgebra ℂ (Module.End ℂ V)) (v : V)

theorem double_pairing (hH : H.IsSymm) (ha : HasAdjoints H A) (hb : HasAdjoints H B)
    (hc : ∀ a ∈ A, ∀ b ∈ B, a (b v) = b (a v))
    (ho : ∀ b ∈ B, ∀ a ∈ A, H (b v) (a v) = H (b v) v * H v (a v))
    (a c : A) (b d : B) :
    H (a.val (b.val v)) (c.val (d.val v)) =
      H (a.val v) (c.val v) * H (b.val v) (d.val v) := by
  obtain ⟨a',ha',hadj⟩ := ha a.val a.property
  obtain ⟨d',hd',hdadj⟩ := hb d.val d.property
  have h₁ := A.mul_mem ha' c.property
  have h₂ := B.mul_mem hd' b.property
  rw [hadj, hadj v]
  change H (b.val v) ((a' * c.val) (d.val v)) = _
  rw [hc _ h₁ _ d.property, ← adjoint_other hH hdadj]
  change H ((d' * b.val) v) ((a' * c.val) v) = _
  rw [ho _ h₂ _ h₁]
  change H (d' (b.val v)) v * _ = _
  rw [adjoint_other hH hdadj, mul_comm]
  rfl

theorem gram_orbit (hH : H.IsSymm)
    (hp : ∀ a ∈ A, 0 ≤ (H (a v) (a v)).re) {ι : Type*} [Fintype ι] (f : ι → A) :
    (H.gram (fun i ↦ (f i).val v)).PosSemidef := by
  apply H.gram_pos hH
  intro c
  have ha : ∑ i, c i • (f i).val ∈ A :=
    A.sum_mem (fun i _ ↦ A.smul_mem (f i).property (c i))
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using hp _ ha

/-- Positivity of the form on the entire span of the two commuting
orbits. No finite-dimensionality assumption on the ambient module is used. -/
theorem double_nonnegative (hH : H.IsSymm) (ha : HasAdjoints H A) (hb : HasAdjoints H B)
    (hc : ∀ a ∈ A, ∀ b ∈ B, a (b v) = b (a v))
    (ho : ∀ b ∈ B, ∀ a ∈ A, H (b v) (a v) = H (b v) v * H v (a v))
    (hp : ∀ a ∈ A, 0 ≤ (H (a v) (a v)).re)
    (hq : ∀ b ∈ B, 0 ≤ (H (b v) (b v)).re)
    (w : V) (hw : w ∈ doubleOrbit A B v) : 0 ≤ (H w w).re := by
  exact H.positive_on_span (fun p : A × B ↦ p.1.val v) (fun p ↦ p.2.val v)
    (fun p ↦ p.1.val (p.2.val v))
    (fun f ↦ gram_orbit H A v hH hp (Prod.fst ∘ f))
    (fun f ↦ gram_orbit H B v hH hq (Prod.snd ∘ f))
    (fun i j ↦ double_pairing H A B v hH ha hb hc ho i.1 j.1 i.2 j.2) w hw

end Upq
