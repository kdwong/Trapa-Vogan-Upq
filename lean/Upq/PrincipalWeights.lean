import Upq.CompactOuter
import Upq.NormalizedFlag

/-! # Torus weights in the compact restriction of a principal series -/

noncomputable section
open ClassicalFPP
open scoped TensorProduct
namespace Upq
open Angular Upq.Compact
variable {p q : ℕ} {G : UnitaryPair p q} {T : Representations.{0} G.pair}
    {γ : Weight q} {ν : Fin q → ℝ} {σ : Equiv.Perm (Fin q)}

theorem Compact.rows (μ : Dominant p q) :
    ∃ (a : Weight p) (b : Weight q) (ha : Antitone a) (hb : Antitone b), μ = rowPair ha hb := by
  choose a he using μ.property.2.2.1
  choose b hf using μ.property.2.2.2
  have ha : Antitone a := fun i j h ↦ Int.cast_le (R := ℝ) |>.mp (by
    rw [← he,← he]; exact μ.property.1 h)
  have hb : Antitone b := fun i j h ↦ Int.cast_le (R := ℝ) |>.mp (by
    rw [← hf,← hf]; exact μ.property.2.1 h)
  exact ⟨a,b,ha,hb,Subtype.ext (congrArg₂ UnitaryWeight.mk (funext he) (funext hf))⟩

namespace UnitaryPair.Flag
variable (F : G.Flag T γ ν σ)

include F in
theorem restrict_nonzero {A : Space p} {B : Space q} (ha : A.Rational) (hb : B.Rational)
    {S : (A.V ⊗[ℂ] B.V) →ₗ[ℂ] T.V} (hS : Intertwines (outer A B) (G.units T) S)
    (hn : S ≠ 0) : F.ev.comp S ≠ 0 := by
  intro h
  have hz : F.a.Levi (outer A B) γ 0 := by constructor <;> intros <;> simp
  exact hn ((F.compact.2 _ _ (outer_rational ha hb) 0 hz).unique
    ⟨hS,h⟩ ⟨fun _ _ ↦ by simp,by simp⟩)

/-- Paired axes carry the sum of the two weights. The residual compact
group acts trivially. -/
theorem weights {A : Space p} {B : Space q} {a : Weight p} {b : Weight q}
    (ha : A.Simple a) (hb : B.Simple b)
    (ho : G.Occurs T (rowPair ha.dominant hb.dominant)) :
    ∃ (u : Weight p) (v : Weight q), (∃ x ∈ A.weight u, x ≠ 0) ∧
      (∃ y ∈ B.weight v, y ≠ 0) ∧ (∀ i, u (F.a.upper i) + v i = γ i) ∧
      (∀ k, u (F.a.extra k) = 0) := by
  obtain ⟨S,hS,hn⟩ := outer_occurs F.hc ha hb ho
  obtain ⟨u,x,v,y,hx,hy,hxy⟩ := detect_tensor ha.rational hb.rational
    (F.restrict_nonzero ha.rational hb.rational hS hn)
  change F.ev (S (x ⊗ₜ[ℂ] y)) ≠ 0 at hxy
  have ht (i : Fin p) : G.units T (.inl i) (.inl i) (S (x ⊗ₜ[ℂ] y)) =
      (u i : ℂ) • S (x ⊗ₜ[ℂ] y) := by
    rw [← show S (outer A B (.inl i) (.inl i) _) = _ from
      hS ⟨(.inl i,.inl i),rfl⟩ (x ⊗ₜ[ℂ] y)]
    simp [outer,hx i,TensorProduct.smul_tmul]
  refine ⟨u,v,⟨x,hx,fun h ↦ hxy (by simp [h])⟩,
    ⟨y,hy,fun h ↦ hxy (by simp [h])⟩,?_,?_⟩
  · intro i
    have hl : G.units T (.inr i) (.inr i) (S (x ⊗ₜ[ℂ] y)) =
        (v i : ℂ) • S (x ⊗ₜ[ℂ] y) := by
      rw [← show S (outer A B (.inr i) (.inr i) _) = _ from
        hS ⟨(.inr i,.inr i),rfl⟩ (x ⊗ₜ[ℂ] y)]
      simp [outer,hy i]
    have he := F.compact.1.1 i (S (x ⊗ₜ[ℂ] y))
    rw [Axes.H,Axes.D,ht,hl,← add_smul,map_smul,smul_eq_mul] at he
    exact_mod_cast mul_right_cancel₀ hxy he
  · intro k
    have he := F.compact.1.2 k k (S (x ⊗ₜ[ℂ] y))
    rw [ht,map_smul,smul_eq_mul] at he
    exact_mod_cast (mul_eq_zero.mp he).resolve_right hxy

end UnitaryPair.Flag
end Upq
end
