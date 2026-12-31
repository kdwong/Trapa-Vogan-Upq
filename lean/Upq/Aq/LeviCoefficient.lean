import Upq.Aq.LeviExtreme
import ClassicalFPP.InvariantEnvelopingMultiplicity

/-! # Highest matrix coefficients determine the simple Levi module -/

noncomputable section
open ClassicalFPP CategoryTheory Finset TauCeti.UniversalEnvelopingAlgebra
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)
local notation "U" => UniversalEnvelopingAlgebra ℂ P.levi
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

/-- A highest vector and its dual coefficient determine all matrix
coefficients of their pair on the enveloping algebra. -/
theorem coefficient_vanishes (F : U →ₗ[ℂ] ℂ) (h : F 1 = 0)
    (hl : ∀ i j, i < j → ∀ a, F (ι (P.matrixUnit i j) * a) = 0)
    (hr : ∀ i j, j < i → ∀ a, F (a * ι (P.matrixUnit i j)) = 0)
    (hd : ∀ i a, F a = 0 → F (ι (P.matrixUnit i i) * a) = 0) (a) : F a = 0 := by
  suffices ∀ n, pbwFiltration ℂ P.levi n ≤ F.ker by
    obtain ⟨n,hn⟩ := exists_mem_pbwFiltration ℂ P.levi a
    exact this n hn
  intro n
  induction n with
  | zero =>
    rw [pbwFiltration_zero,Submodule.one_le]
    exact h
  | succ n ih =>
    apply (pbwFiltration_le_iff ℂ P.levi).mpr
    rintro (_|⟨x,l⟩) hm
    · exact h
    have hn := Nat.le_of_succ_le_succ hm
    let z := (l.map (ι : P.levi →ₗ⁅ℂ⁆ U)).prod
    have hz : F z = 0 := ih (prod_map_ι_mem_pbwFiltration ℂ P.levi hn)
    change F (ι x * z) = 0
    rw [P.as_sum x]
    simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc]
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    suffices F (ι (P.matrixUnit i j) * z) = 0 by rw [this,smul_zero]
    rcases lt_trichotomy i j with hij|rfl|hij
    · exact hl _ _ hij _
    · exact hd _ _ hz
    have hp : (P.matrixUnit i j :: l).Perm (l ++ [P.matrixUnit i j]) :=
      show ([P.matrixUnit i j] ++ l).Perm _ from List.perm_append_comm
    have hm := prod_map_ι_sub_prod_map_ι_mem_pbwFiltrationPrevious_of_perm ℂ P.levi hp
    rw [List.length_cons,pbwFiltrationPrevious_succ,List.map_cons,List.prod_cons,
      List.map_append,List.prod_append,List.map_singleton,List.prod_singleton] at hm
    have e := LinearMap.mem_ker.mp (ih (pbwFiltration_mono ℂ P.levi hn hm))
    rwa [map_sub,hr _ _ hij,sub_zero] at e

abbrev normalizedType (Z : Representations.{0} P.pair) :=
  pairCharacterTwist (detRadical P) Z

theorem normalizedType_action (Z : Representations.{0} P.pair) :
    (normalizedType P Z).action = P.normalized Z := by
  apply LieHom.ext
  intro a
  apply LinearMap.ext
  intro z
  exact (pairCharacterTwist_action (detRadical P) Z a z).trans (P.normalized_apply Z a z).symm

theorem simple_normalized (Z : Representations.{0} P.pair)
    [Nontrivial Z.V] (h : NoProper P (P.normalized Z)) :
    letI := (normalizedType P Z).envelopingModule
    IsSimpleModule U (normalizedType P Z).V := by
  let X := normalizedType P Z
  let := X.envelopingModule
  let := X.envelopingScalarTower
  have : Nontrivial X.V := ‹Nontrivial Z.V›
  rw [isSimpleModule_iff]
  constructor
  intro S
  have he := h (S.restrictScalars ℂ) (by
    intro i j v hv
    have hm := S.smul_mem (ι (P.matrixUnit i j)) hv
    change lift X.action (ι (P.matrixUnit i j)) v ∈ S at hm
    rw [UniversalEnvelopingAlgebra.lift_ι_apply,normalizedType_action] at hm
    exact hm)
  exact he.imp (fun e ↦ Submodule.restrictScalars_injective ℂ U X.V e)
    (fun e ↦ Submodule.restrictScalars_injective ℂ U X.V e)

variable {P} {X Y : Representations.{0} P.pair} {x : Fin (p+q) → ℤ}

structure Extreme (P : Parabolic G I) (X : Representations.{0} P.pair)
    (x : Fin (p+q) → ℤ) where
  v : X.V
  φ : Module.Dual ℂ X.V
  value : φ v = 1
  lower : ∀ i j, i < j → ∀ w, φ (P.normalized X (P.matrixUnit i j) w) = 0
  upper : ∀ i j, j < i → P.normalized X (P.matrixUnit i j) v = 0
  diag : ∀ i w, φ (P.normalized X (P.matrixUnit i i) w) = (x i:ℂ) * φ w

namespace Extreme
variable (u : Extreme P X x) (v : Extreme P Y x)

def matrix : U →ₗ[ℂ] ℂ :=
  u.φ.comp ((LinearMap.applyₗ (R := ℂ) u.v).comp (lift (P.normalized X)).toLinearMap)

theorem matrix_one : u.matrix 1 = 1 := by
  change u.φ ((lift (P.normalized X)) 1 u.v) = 1
  rw [map_one,Module.End.one_apply,u.value]

theorem matrix_left (z : P.levi) (a : U) :
    u.matrix (ι z * a) = u.φ (P.normalized X z (lift (P.normalized X) a u.v)) := by
  change u.φ ((lift (P.normalized X)) (ι z * a) u.v) = _
  rw [map_mul,Module.End.mul_apply,UniversalEnvelopingAlgebra.lift_ι_apply]

theorem matrix_right (a : U) (i j) (h : j < i) :
    u.matrix (a * ι (P.matrixUnit i j)) = 0 := by
  change u.φ ((lift (P.normalized X)) (_ * _) u.v) = _
  rw [map_mul,Module.End.mul_apply,UniversalEnvelopingAlgebra.lift_ι_apply,u.upper i j h,
    map_zero,map_zero]

theorem matrix_eq (a : U) : u.matrix a = v.matrix a := by
  suffices (u.matrix - v.matrix) a = 0 from sub_eq_zero.mp this
  refine coefficient_vanishes P _ (by rw [LinearMap.sub_apply,matrix_one,matrix_one,sub_self])
    (fun i j h z ↦ ?_) (fun i j h z ↦ ?_) (fun i z hz ↦ ?_) a
  · rw [LinearMap.sub_apply,matrix_left,matrix_left,u.lower i j h,v.lower i j h,sub_self]
  · rw [LinearMap.sub_apply,matrix_right _ _ _ _ h,matrix_right _ _ _ _ h,sub_self]
  rw [LinearMap.sub_apply,matrix_left,matrix_left,u.diag,v.diag,← mul_sub]
  exact mul_eq_zero_of_right _ hz

theorem matrix_smul (a : U) :
    letI := (normalizedType P X).envelopingModule
    u.matrix a = u.φ (a • (show (normalizedType P X).V from u.v)) := by
  have h : lift (P.normalized X) = lift (normalizedType P X).action :=
    congrArg (fun ρ : P.levi →ₗ⁅ℂ⁆ Module.End ℂ X.V ↦ lift ρ) (normalizedType_action P X).symm
  exact congrArg u.φ (DFunLike.congr_fun (DFunLike.congr_fun h a) u.v)

include u v in
theorem iso [Nontrivial X.V] [Nontrivial Y.V] (hx : NoProper P (P.normalized X))
    (hy : NoProper P (P.normalized Y)) : Nonempty (X ≅ Y) := by
  let T := normalizedType P X
  let S := normalizedType P Y
  let := T.envelopingModule
  let := S.envelopingModule
  let := T.envelopingScalarTower
  let := S.envelopingScalarTower
  let := finiteTangent P.pair
  have : IsSimpleModule U T.V := simple_normalized P X hx
  have : IsSimpleModule U S.V := simple_normalized P Y hy
  by_contra hn
  have h : ¬ Nonempty (T.V ≃ₗ[U] S.V) := by
    rintro ⟨e⟩
    have ht := T.intertwines_restrictScalars_of_enveloping (Y := S) P.leviPresentation.separates
      P.realized.connected e.toLinearMap
    exact hn ⟨Representations.isoOfLinearEquiv (X := X) (Y := Y) (e.restrictScalars ℂ)
      ((pairCharacterTwist_intertwines_iff (detRadical P) X Y _).mp ht)⟩
  obtain ⟨a,ha,hb⟩ := exists_smul_id_and_zero_on_finite_sets h {u.v} {v.v}
  have h₁ : u.matrix a = 1 :=
    (u.matrix_smul a).trans ((congrArg u.φ (ha u.v (mem_singleton_self _))).trans u.value)
  have h₂ : v.matrix a = 0 :=
    (v.matrix_smul a).trans ((congrArg v.φ (hb v.v (mem_singleton_self _))).trans (map_zero _))
  exact one_ne_zero (h₁.symm.trans ((u.matrix_eq v a).trans h₂))

end Extreme
end Upq.Aq.Pf.WeylTensor
end
