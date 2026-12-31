import Upq.Aq.CenteredClass

/-! # Restriction of short exact sequences to kernels -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq.Pf
open Representations
variable {p q : ℕ} {G : UnitaryPair p q}
  {W X Y Z U V : Representations.{0} G.pair} {A B C : Virtual G}

/-- A short exact sequence in the category of the algebraic pair. -/
structure ExactPair (i : Y ⟶ X) (f : X ⟶ Z) : Prop where
  inj : Function.Injective (linearMap i)
  onto : Function.Surjective (linearMap f)
  exact : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f)

namespace ExactPair
variable {i : Y ⟶ X} {f : X ⟶ Z} (s : ExactPair i f)
include s

theorem zero (y : Y.V) : linearMap f (linearMap i y) = 0 :=
  (LinearMap.mem_ker.mp (s.exact ▸ (show linearMap i y ∈ LinearMap.range (linearMap i) from ⟨y,rfl⟩)))

theorem lift {x : X.V} (h : linearMap f x = 0) : ∃ y, linearMap i y = x := by
  change x ∈ LinearMap.range (linearMap i)
  rw [s.exact]
  exact h

/-- If a quotient of X factors through Z, its kernel is the extension
of the corresponding kernel in Z by Y. -/
theorem pull {g : Z ⟶ W} {j : U ⟶ X} {k : V ⟶ Z}
    (t : ExactPair j (f ≫ g)) (r : ExactPair k g) :
    ∃ (a : Y ⟶ U) (b : U ⟶ V), ExactPair a b := by
  obtain ⟨a,ha⟩ := exists_factor_of_range_le j t.inj i (by
    rw [t.exact,s.exact,linearMap_comp]
    exact LinearMap.ker_le_ker_comp _ _)
  obtain ⟨b,hb⟩ := exists_factor_of_range_le k r.inj (j ≫ f) (by
    rw [r.exact,LinearMap.range_le_ker_iff,← linearMap_comp,Category.assoc,linearMap_comp,
      ← LinearMap.range_le_ker_iff,t.exact])
  have ea (y) : linearMap j (linearMap a y) = linearMap i y :=
    DFunLike.congr_fun (congrArg linearMap ha) y
  have eb (u) : linearMap k (linearMap b u) = linearMap f (linearMap j u) :=
    DFunLike.congr_fun (congrArg linearMap hb) u
  refine ⟨a,b,fun y z e ↦ s.inj (by rw [← ea,← ea,e]),?_,?_⟩
  · intro v
    obtain ⟨x,hx⟩ := s.onto (linearMap k v)
    obtain ⟨u,hu⟩ := t.lift (x := x) (by rw [linearMap_comp,LinearMap.comp_apply,hx,r.zero])
    exact ⟨u,r.inj (by rw [eb,hu,hx])⟩
  ext u
  constructor
  · rintro ⟨y,rfl⟩
    exact r.inj (by rw [eb,ea,s.zero,map_zero])
  · intro hu
    obtain ⟨y,hy⟩ := s.lift (x := linearMap j u) (by rw [← eb,LinearMap.mem_ker.mp hu,map_zero])
    exact ⟨y,t.inj (by rw [ea,hy])⟩

/-- If a quotient of X is already a quotient of Y, the induced map
on the two kernels has quotient Z. -/
theorem restrict {g : X ⟶ W} {j : U ⟶ X} {k : V ⟶ Y}
    (t : ExactPair j g) (r : ExactPair k (i ≫ g)) :
    ∃ a : V ⟶ U, ExactPair a (j ≫ f) := by
  obtain ⟨a,ha⟩ := exists_factor_of_range_le j t.inj (k ≫ i) (by
    rw [t.exact,LinearMap.range_le_ker_iff,← linearMap_comp,Category.assoc,linearMap_comp,
      ← LinearMap.range_le_ker_iff,r.exact])
  have ea (v) : linearMap j (linearMap a v) = linearMap i (linearMap k v) :=
    DFunLike.congr_fun (congrArg linearMap ha) v
  refine ⟨a,fun v w e ↦ r.inj (s.inj (by rw [← ea,← ea,e])),?_,?_⟩
  · intro z
    obtain ⟨x,hx⟩ := s.onto z
    obtain ⟨y,hy⟩ := r.onto (linearMap g x)
    obtain ⟨u,hu⟩ := t.lift (x := x - linearMap i y) (by rw [map_sub]; exact sub_eq_zero.mpr hy.symm)
    exact ⟨u,by rw [linearMap_comp,LinearMap.comp_apply,hu,map_sub,s.zero,sub_zero,hx]⟩
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    exact (show linearMap f (linearMap j (linearMap a v)) = 0 by rw [ea,s.zero])
  · intro hu
    obtain ⟨y,hy⟩ := s.lift (x := linearMap j u) hu
    obtain ⟨v,hv⟩ := r.lift (x := y) (by rw [linearMap_comp,LinearMap.comp_apply,hy,t.zero])
    exact ⟨v,t.inj (by rw [ea,hv,hy])⟩

end ExactPair

end Upq.Aq.Pf
end
