import Upq.RisingInverse
import Upq.RisingSymmetry

/-! # The weight subspace of the symmetric tensor power -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}

namespace Space

def symWeight (L : Space n) (d : ℕ) (η : Weight n) : Submodule ℂ (L.power d).V where
  carrier := {x | x ∈ (L.power d).weight η ∧ L.Signed (d := d) 1 x}
  zero_mem' := ⟨Submodule.zero_mem _,fun i j _ ↦ by rw [map_zero,smul_zero]⟩
  add_mem' := by
    rintro x y ⟨hx,hs⟩ ⟨hy,ht⟩
    exact ⟨Submodule.add_mem _ hx hy,fun i j hij ↦ by
      rw [map_add,smul_add,hs i j hij,ht i j hij]⟩
  smul_mem' := by
    rintro c x ⟨hx,hs⟩
    exact ⟨Submodule.smul_mem _ _ hx,fun i j hij ↦ by
      rw [map_smul,smul_comm,hs i j hij]⟩

theorem sym_mem {x : (L.power d).V} : x ∈ L.symWeight d η ↔
    x ∈ (L.power d).weight η ∧ L.Signed (d := d) 1 x := Iff.rfl

end Space
namespace Order
variable {x : (L.power d).V}

theorem sym_H (hl : L.Rational) (hx : x ∈ L.symWeight d A.γ) :
    A.H (L.power d) x ∈ L.symWeight d A.γ := by
  refine ⟨A.H_weight (hl.power _) hx.1,?_⟩
  intro i j hij
  rw [← shuffle_H hl,← map_smul,hx.2 i j hij]

theorem LinearExchange.sym_mem (he : A.LinearExchange u) (hl : L.Rational)
    (hx : x ∈ L.symWeight d A.γ) (z : ℝ) :
    A.rising L u z d x ∈ L.symWeight d A.γ :=
  ⟨A.lines_weight L u hl _ hx.1,he.symmetric hl hx.1 hx.2 z⟩

theorem LinearExchange.preimage (he : A.LinearExchange u) (hl : L.Rational)
    {z : ℝ} (hz : ∀ k, (u k:ℝ) < z) (hx : x ∈ L.symWeight d A.γ) :
    ∃ y ∈ L.symWeight d A.γ, A.rising L u z d y = x := by
  let R : Module.End ℂ (L.symWeight d A.γ) := (A.rising L u z d).restrict
    (fun _ hy ↦ he.sym_mem hl hy z)
  have hi : Function.Injective R :=
    fun _ _ e ↦ Subtype.ext (A.rising_injective L d hz (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi ⟨x,hx⟩
  exact ⟨y.val,y.property,congrArg Subtype.val hy⟩

end Order
end Upq.Angular
