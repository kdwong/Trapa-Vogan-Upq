import Upq.Aq.LeviSpectrum
import Upq.Aq.ReflectionTrace
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-! # Permuting the coordinates of a Levi character -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {α β γ : Type} {p q : ℕ} {G : UnitaryPair p q} {I : Columns}

def rename (π : β ≃ α) : RingOf α →+* RingOf β :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    { toFun := fun x ↦ x ∘ π, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

theorem rename_single (π : β ≃ α) (x : α → ℤ) (n : ℤ) :
    rename π (AddMonoidAlgebra.single x n) = AddMonoidAlgebra.single (x ∘ π) n :=
  AddMonoidAlgebra.mapDomain_single

theorem rename_twice (π : β ≃ α) (σ : γ ≃ β) (F : RingOf α) :
    rename σ (rename π F) = rename (σ.trans π) F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | single => rw [rename_single,rename_single,rename_single]; rfl

private theorem rename_moment (π : β ≃ α) (F : RingOf α) (l : Tests β) :
    moment l (rename π F) = moment (l.map fun t ↦ (π t.1,t.2)) F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | single =>
    rw [rename_single,moment_single,moment_single]
    simp [evaluate,List.map_map,Function.comp_def]

variable (P : Parabolic G I) (e : α ≃ Fin (p+q))

theorem rename_inducing (π : β ≃ α) (Z : Representations.{0} P.pair)
    (hz : FiniteDimensional ℂ Z.V) :
    rename π (inducing P e Z) = inducing P (π.trans e) Z := by
  apply moment_ext
  intro l
  rw [rename_moment,inducing_weights P e Z hz _,inducing_weights P (π.trans e) Z hz _]
  simp only [operators,List.map_map,Function.comp_def]
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing
private theorem flip {i j k : Fin (p+q)} (hij : i ≠ j)
    (h : P.layout.block i = P.layout.block j) :
    let H := P.unitAt h + P.unitAt h.symm
    let A := P.diagonal k
    let B := P.diagonal (swap i j k)
    ⁅H,B⁆ = -⁅H,A⁆ ∧ ⁅H,⁅H,A⁆⁆ = (A-B) + (A-B) := by
  dsimp only
  let f := G.coords.lie.toLieHom.comp P.levi.incl
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (G.coords.lie.toLinearEquiv.injective h)
  have hx : f (P.unitAt h) = Matrix.single i j 1 := P.matrix_unit h
  have hy : f (P.unitAt h.symm) = Matrix.single j i 1 := P.matrix_unit h.symm
  have hd (a) : f (P.diagonal a) = Matrix.single a a 1 := P.diagonal_matrix a
  constructor <;> apply hf
  all_goals
    simp only [f.map_lie,map_add,map_sub,map_neg,hx,hy,hd]
    by_cases hi : k = i
    · subst k
      simp [Ring.lie_def,mul_add,add_mul,mul_sub,sub_mul,
        Matrix.single_mul_single_of_ne _ _ _ _ hij,
        Matrix.single_mul_single_of_ne _ _ _ _ hij.symm] <;> abel
    by_cases hj : k = j
    · subst k
      simp [Ring.lie_def,mul_add,add_mul,mul_sub,sub_mul,
        Matrix.single_mul_single_of_ne _ _ _ _ hij,
        Matrix.single_mul_single_of_ne _ _ _ _ hij.symm] <;> abel
    simp [swap_apply_of_ne_of_ne hi hj,Ring.lie_def,add_mul,mul_add,
      Matrix.single_mul_single_of_ne _ _ _ _ hi,
      Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hi),
      Matrix.single_mul_single_of_ne _ _ _ _ hj,
      Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hj)]

variable [DecidableEq α]

private theorem reflected {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : P.levi →ₗ⁅ℂ⁆ Module.End ℂ V)
    {i j : α} (hne : i ≠ j) (h : P.layout.block (e i) = P.layout.block (e j)) (l : Tests α) :
    LinearMap.trace ℂ V (operators (fun a ↦ f (P.diagonal (e a))) l) =
      LinearMap.trace ℂ V (operators (fun a ↦ f (P.diagonal ((swap i j).trans e a))) l) := by
  refine reflection_trace (f (P.unitAt h + P.unitAt h.symm)) _ _ ?_ l
  intro a
  have he : e (swap i j a) = swap (e i) (e j) (e a) := by
    by_cases hi : a = i
    · simp [hi]
    by_cases hj : a = j
    · simp [hj]
    rw [swap_apply_of_ne_of_ne hi hj,swap_apply_of_ne_of_ne (e.injective.ne hi) (e.injective.ne hj)]
  rw [trans_apply,he]
  obtain ⟨h₁,h₂⟩ := flip P (k := e a) (e.injective.ne hne) h
  have g₁ := congrArg f h₁
  have g₂ := congrArg f h₂
  rw [f.map_lie,map_neg,f.map_lie] at g₁
  rw [f.map_lie,f.map_lie,map_add f (_ - _) (_ - _),map_sub] at g₂
  exact ⟨g₁,g₂⟩

private theorem swap_inducing (Z : Representations.{0} P.pair) (hz : FiniteDimensional ℂ Z.V)
    {i j : α} (hne : i ≠ j) (h : P.layout.block (e i) = P.layout.block (e j)) :
    rename (swap i j) (inducing P e Z) = inducing P e Z := by
  rw [rename_inducing _ _ _ _ hz]
  let U := P.N.normalizedInflationFunctor.obj Z
  let f := U.action.comp P.into
  apply Eq.symm
  apply moment_ext
  intro l
  rw [inducing_weights P e _ hz l,inducing_weights P ((swap i j).trans e) _ hz l]
  simp only [coordinate_unit]
  exact reflected P e f hne h l

variable [Fintype α]

theorem invariant_inducing (Z : Representations.{0} P.pair) (hz : FiniteDimensional ℂ Z.V)
    (σ : Perm α) (hs : ∀ i, P.layout.block (e (σ i)) = P.layout.block (e i)) :
    rename σ (inducing P e Z) = inducing P e Z := by
  by_cases hx : ∀ x, σ x = x
  · rw [show σ = 1 from Equiv.ext hx]
    apply moment_ext
    intro l
    rw [rename_moment]
    simp
  push Not at hx
  obtain ⟨x,hx⟩ := hx
  let τ := swap x (σ x)
  have ht (k : α) : P.layout.block (e (τ k)) = P.layout.block (e k) :=
    apply_swap_eq_self (v := P.layout.block ∘ e) (hs x).symm k
  have ih := invariant_inducing Z hz (τ * σ) (fun i ↦ (ht _).trans (hs i))
  have he : rename τ (inducing P e Z) = inducing P e Z :=
    swap_inducing P e Z hz (Ne.symm hx) (hs x).symm
  rw [← show (σ.trans τ : Perm α) = τ * σ from rfl,← rename_twice,he] at ih
  exact ih
termination_by σ.support.card
decreasing_by exact Perm.card_support_swap_mul hx

end Upq.Aq.Pf.WeylTensor
end
