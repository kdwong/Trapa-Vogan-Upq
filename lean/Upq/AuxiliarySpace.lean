import Upq.CompactModule

/-! # Tensoring with the defining representation -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {m n : ℕ} (L : Space n)

abbrev Bundle := PiLp 2 (fun _ : Fin n ↦ L.V)

def component (i : Fin n) : L.Bundle →ₗ[ℂ] L.V :=
  (PiLp.proj 2 _ i).toLinearMap

def assemble {W : Type} [AddCommGroup W] [Module ℂ W] (f : Fin n → W →ₗ[ℂ] L.V) :
    W →ₗ[ℂ] L.Bundle :=
  (WithLp.linearEquiv 2 ℂ (Fin n → L.V)).symm.toLinearMap.comp (LinearMap.pi f)

theorem assemble_apply {W : Type} [AddCommGroup W] [Module ℂ W]
    (f : Fin n → W →ₗ[ℂ] L.V) (x : W) (i : Fin n) :
    L.component i (L.assemble f x) = f i x := rfl

theorem bundle_ext {x y : L.Bundle} (h : ∀ i, L.component i x = L.component i y) :
    x = y := PiLp.ext h

section
variable {M : Space m}

/-- Restriction of the matrix units to a prescribed list of indices. -/
abbrev subrank (M : Space m) (j : Fin n → Fin m) : Space n where
  V := M.V
  E a b := M.E (j a) (j b)

theorem Rational.subrank (hm : M.Rational) {j : Fin n → Fin m} (hj : Function.Injective j) :
    (M.subrank j).Rational := by
  refine ⟨?_,fun i l ↦ hm.hermitian _ _,?_⟩
  · intro a b c d v
    simpa only [hj.eq_iff] using hm.bracket (j a) (j b) (j c) (j d) v
  · intro v
    refine Submodule.span_mono ?_ (hm.integral v)
    rintro u ⟨γ,hγ⟩
    exact ⟨γ ∘ j,fun i ↦ hγ (j i)⟩

def restrictBundle (M : Space m) (j : Fin n → Fin m) :
    M.Bundle →ₗ[ℂ] (M.subrank j).Bundle :=
  (M.subrank j).assemble fun i ↦ M.component (j i)

theorem restrictBundle_apply (M : Space m) (j : Fin n → Fin m) (x : M.Bundle) (i : Fin n) :
    (M.subrank j).component i (M.restrictBundle j x) = M.component (j i) x := rfl

end

abbrev defining : Space n where
  V := L.Bundle
  E i j := L.assemble fun k ↦ L.E i j ∘ₗ L.component k + if i = k then L.component j else 0

abbrev contragredient : Space n where
  V := L.Bundle
  E i j := L.assemble fun k ↦ L.E i j ∘ₗ L.component k - if j = k then L.component i else 0

theorem defining_apply (i j k : Fin n) (x : L.Bundle) :
    L.component k (L.defining.E i j x) =
      L.E i j (L.component k x) + if i = k then L.component j x else 0 := by
  change L.component k (L.assemble _ x) = _
  rw [assemble_apply,LinearMap.add_apply,comp_apply]
  split <;> rfl

theorem contragredient_apply (i j k : Fin n) (x : L.Bundle) :
    L.component k (L.contragredient.E i j x) =
      L.E i j (L.component k x) - if j = k then L.component i x else 0 := by
  change L.component k (L.assemble _ x) = _
  rw [assemble_apply,LinearMap.sub_apply,comp_apply]
  split <;> rfl

/-- The direct sum in Section 6.1. -/
theorem defining_weight (γ : Weight n) (x : L.Bundle) :
    x ∈ L.defining.weight γ ↔ ∀ k, L.component k x ∈ L.weight (γ-box k) := by
  constructor
  · intro h k i
    have he := congrArg (L.component k) (L.defining.mem_weight γ x |>.mp h <| i)
    rw [defining_apply,map_smul] at he
    rw [Pi.sub_apply,box,Int.cast_sub,sub_smul]
    by_cases hi : i = k
    · subst i
      simp only [if_true] at he ⊢
      simpa using eq_sub_of_add_eq he
    · simpa [hi] using he
  · intro h i
    apply bundle_ext
    intro k
    rw [defining_apply,map_smul,(L.mem_weight _ _).mp (h k) i,Pi.sub_apply,box,
      Int.cast_sub,sub_smul]
    split
    · subst i
      simp
    · simp

end Upq.Angular.Space
