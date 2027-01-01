import Upq.GridMetric
import Upq.GridTransport

/-! # The two new factors in the polynomial matrix coefficient -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule

open MvPolynomial Finset
namespace Grid
variable {p q : ℕ}

variable (c : Columns r s)

abbrev enlarge (m : Expo p q r s) := Finsupp.mapDomain (insertVar c) m

theorem extend_mon (m : Expo p q r s) : Grid.extend c (mon m) = mon (enlarge c m) :=
  rename_monomial _ _ _

theorem powers_old (m : Expo p q r s) (j : Index r s) :
    powers (enlarge c m) (c.old j) = powers m j := by
  funext i
  exact Finsupp.mapDomain_apply (insert_injective c) m (i,j)

theorem powers_zero (m : Expo p q r s) {j : Index (r+1) (s+1)} (h : j ∉ Set.range c.old) :
    powers (enlarge c m) j = 0 := by
  funext i
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨x,hx⟩
  exact h ⟨x.2,congrArg Prod.snd hx⟩

theorem extend_product (hd : (r:ℤ)-s = a-b) (g) (m n : Expo p q r s) :
    product a b g (enlarge c m) (enlarge c n) =
      (vacuumNorm g:ℂ)^2 * product a b g m n := by
  let f := factor g (enlarge c m) (enlarge c n)
  have ho (j : Index r s) : f (c.old j) = factor g m n j := by
    simp [f,factor,powers_old,sign_old]
  have ht : f (.inl c.top) = 1 := by
    simp [f,factor,powers_zero c _ (top_vacant c),Grid.vacuum]
  have hb : f (.inr c.bottom) = 1 := by
    norm_num [f,factor,powers_zero c _ (bottom_vacant c),Grid.vacuum]
  change correction g a b (r+1) * ∏ j, f j = _
  rw [Fintype.prod_sum_type,Fin.prod_univ_succAbove _ c.top,
    Fin.prod_univ_succAbove _ c.bottom,ht,hb,product,correction_pair g hd,← funext ho,Fintype.prod_sum_type]
  simp only [Columns.old,Sum.map_inl,Sum.map_inr]
  ring

end Grid
open Grid

namespace Stage.Coordinates
variable {F : Stage S r s} {A : F.Actions} {C : Coordinates A a b}
  {F' : Stage S (r+1) (s+1)} {A' : F'.Actions} {C' : Coordinates A' a b}

def extension (H : C.Factors) (H' : C'.Factors)
    (c : Columns r s) (hd : (r : ℤ)-s = a-b) : ColumnsExtension A A' c where
  j := C.insertion C' c
  equivariant := C.source_intertwines C' c hd
  vacuum g := by
    intro x y
    obtain ⟨f,rfl⟩ := C.basis.surjective x
    obtain ⟨k,rfl⟩ := C.basis.surjective y
    change F'.E.ω g (C.promote C' c (C.basis f)) (C.promote C' c (C.basis k)) = _
    rw [H.expansion]
    conv_lhs => rw [Grid.expand f,Grid.expand k]
    simp only [map_sum,map_smul,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,
      promote_basis,extend_mon,H' _ _ _,extend_product _ hd,smul_eq_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    ring

end Stage.Coordinates
end Upq.Oscillator
end
