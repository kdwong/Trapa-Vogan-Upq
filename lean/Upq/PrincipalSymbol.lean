import Upq.AdjointFiltration
import Upq.CompactInvariants
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # The Poincaré–Birkhoff–Witt filtration

We use the trace pairing to identify the dual of the matrix Lie algebra
with the matrix algebra. Thus the symbol of the matrix unit Eᵢⱼ is Xⱼᵢ.
The infinitesimal action on polynomial functions is differentiation in
the direction X Eₐᵦ − Eₐᵦ X. -/

noncomputable section
open Finset
namespace Upq
namespace Kernel
variable {p q : ℕ}

abbrev Mat (p q : ℕ) := Matrix (Index p q) (Index p q) ℂ

/-- Homogeneous polynomials written as functions on the matrix space. -/
inductive Homogeneous : ℕ → (Mat p q → ℂ) → Prop
  | constant (c : ℂ) : Homogeneous 0 (fun _ ↦ c)
  | entry (i j : Index p q) : Homogeneous 1 (fun X ↦ X i j)
  | zero (n : ℕ) : Homogeneous n (fun _ ↦ 0)
  | add {n f g} : Homogeneous n f → Homogeneous n g →
      Homogeneous n (fun X ↦ f X + g X)
  | mul {n m f g} : Homogeneous n f → Homogeneous m g →
      Homogeneous (n+m) (fun X ↦ f X * g X)

def direction (a b : Index p q) (X : Mat p q) : Mat p q :=
  X * Matrix.single a b 1 - Matrix.single a b 1 * X

def FixedPolynomial (f : Mat p q → ℂ) : Prop := ∀ (a b : Index p q), sign a = sign b →
  ∀ X : Mat p q, HasDerivAt (fun t : ℂ ↦ f (X + t • direction a b X)) 0 0

theorem direction_entry (a b i j : Index p q) (X : Mat p q) :
    direction a b X i j = (if b = j then X i a else 0) - (if a = i then X b j else 0) := by
  simp [direction,Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite,ite_mul,
    sum_ite_irrel]

namespace PBW
open ClassicalFPP TauCeti.UniversalEnvelopingAlgebra MvPolynomial
attribute [local instance] basisOrder
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n m : ℕ}

local notation "𝓘" => Index p q × Index p q

/-- The principal symbol in trace coordinates. FPP uses ordered PBW
monomials, so equivariance is asserted on the indicated filtration piece. -/
def symbol (n : ℕ) : UEA p q →ₗ[ℂ] (Mat p q → ℂ) :=
  LinearMap.pi fun X ↦ (aeval (R := ℂ) (fun i : 𝓘 ↦ X i.2 i.1)).toLinearMap.comp
    (pbwSymbol (basis p q) n)

theorem symbol_apply (n : ℕ) (u : UEA p q) (X : Mat p q) :
    symbol n u X = eval (fun i : 𝓘 ↦ X i.2 i.1) (pbwSymbol (basis p q) n u) := rfl

theorem mono : Monotone (level (p := p) (q := q)) := pbwFiltration_mono ℂ _

theorem scalar (c : ℂ) : algebraMap ℂ (UEA p q) c ∈ level 0 :=
  algebraMap_mem_pbwFiltration ℂ _ c 0

theorem scalar_symbol (c : ℂ) (X : Mat p q) : symbol 0 (algebraMap ℂ _ c) X = c := by
  have h : symbol 0 1 X = 1 := by
    rw [symbol_apply, ← (basis p q).pbwBasis_zero, pbwSymbol_pbwBasis, map_zero, if_pos rfl]
    simp
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, h, smul_eq_mul, mul_one]

theorem unit (i j : Index p q) : e i j ∈ level 1 := ι_mem_pbwFiltration_one ℂ _ (unitMatrix i j)

private theorem linear_entry (i j : Index p q) :
    pbwSymbol (basis p q) 1 (e i j) = MvPolynomial.X (i,j) := by
  rw [e, ← basis_apply i j, pbwSymbol_ι, pbwLinearSymbol, Module.Basis.constr_basis]

theorem unit_symbol (i j : Index p q) (X : Mat p q) : symbol 1 (e i j) X = X j i := by
  rw [symbol_apply, linear_entry, eval_X]

theorem mul {u v : UEA p q} (hu : u ∈ level n) (hv : v ∈ level m) : u * v ∈ level (n+m) :=
  mul_mem_pbwFiltration ℂ _ hu hv

theorem mul_symbol {u v : UEA p q} (hu : u ∈ level n) (hv : v ∈ level m) (X : Mat p q) :
    symbol (n+m) (u*v) X = symbol n u X * symbol m v X := by
  simp only [symbol_apply, pbwSymbol_mul _ hu hv, map_mul]

private theorem previous {u : UEA p q} (hu : u ∈ level n) (hz : symbol n u = 0) :
    u ∈ pbwFiltrationPrevious ℂ (UnitaryMatrixLie p q) n := by
  apply (pbwSymbol_eq_zero_iff (basis p q) hu).mp
  apply (homogeneousComponent_isHomogeneous _ _).eq_zero_of_forall_eval_eq_zero
  intro r
  let X : Mat p q := Matrix.of fun i j ↦ r (j,i)
  exact congrFun hz X

theorem bottom {u : UEA p q} (hu : u ∈ level 0) (hz : symbol 0 u = 0) : u = 0 :=
  previous hu hz

theorem lower {u : UEA p q} (hu : u ∈ level (n+1)) (hz : symbol (n+1) u = 0) :
    u ∈ level n := previous hu hz

private theorem monomial_homogeneous (s : 𝓘 →₀ ℕ) (c : ℂ) :
    Homogeneous s.degree (fun X : Mat p q ↦
      eval (fun i : 𝓘 ↦ X i.2 i.1) (monomial s c)) := by
  induction s using Finsupp.induction with
  | zero => simpa only [map_zero, ← C_apply, eval_C] using
      (Homogeneous.constant (p := p) (q := q) c)
  | single_add i k s _ _ ih =>
    have hk (k : ℕ) : Homogeneous k (fun X : Mat p q ↦ X i.2 i.1 ^ k) := by
      induction k with
      | zero => simpa using (Homogeneous.constant (p := p) (q := q) 1)
      | succ k h => simpa only [pow_succ] using h.mul (.entry i.2 i.1)
    simp only [map_add, Finsupp.degree_single, monomial_single_add, map_mul, map_pow, eval_X]
    exact (hk k).mul ih

theorem homogeneous {u : UEA p q} (_hu : u ∈ level n) : Homogeneous n (symbol n u) := by
  let f := (basis p q).pbwEval u
  have hs (s : Finset (𝓘 →₀ ℕ)) (h : ∀ i ∈ s, Finsupp.degree i = n) :
      Homogeneous n (fun X : Mat p q ↦ ∑ i ∈ s, eval (fun a : 𝓘 ↦ X a.2 a.1)
        (monomial i (coeff i f))) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (Homogeneous.zero (p := p) (q := q) n)
    | @insert a s ha ih =>
      simp only [sum_insert ha]
      exact (show Homogeneous n _ from h a (mem_insert_self _ _) ▸
        monomial_homogeneous a (coeff a f)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))
  have he : symbol n u = fun X : Mat p q ↦ eval (fun a : 𝓘 ↦ X a.2 a.1)
      (homogeneousComponent n f) := rfl
  rw [he]
  simp only [homogeneousComponent_apply, map_sum]
  exact hs _ fun i hi ↦ (mem_filter.mp hi).2

private theorem eval_derivation (a b : Index p q) (A : Mat p q)
    (f : MvPolynomial (𝓘) ℂ) :
    HasDerivAt (fun t : ℂ ↦ eval (fun i : 𝓘 ↦ (A + t • direction a b A) i.2 i.1) f)
      (eval (fun i : 𝓘 ↦ A i.2 i.1)
        (pbwAdjointDerivation (basis p q) (unitMatrix a b) f)) 0 := by
  let D := pbwAdjointDerivation (basis p q) (unitMatrix a b)
  let r (t : ℂ) (i : 𝓘) := (A + t • direction a b A) i.2 i.1
  have hx (z : 𝓘) : HasDerivAt (fun t ↦ eval (r t) (MvPolynomial.X z))
      (eval (fun i : 𝓘 ↦ A i.2 i.1) (D (MvPolynomial.X z))) 0 := by
    obtain ⟨i,j⟩ := z
    have he : D (MvPolynomial.X (i,j)) = pbwSymbol (basis p q) 1 (ad a b (e i j)) := by
      rw [← linear_entry]
      exact (pbwSymbol_envelopingAdjoint (basis p q) (unitMatrix a b) (unit i j)).2.symm
    rw [he, ← symbol_apply, ad_entry, map_sub, Pi.sub_apply]
    simp only [eval_X, r, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    convert! ((hasDerivAt_id' (0 : ℂ)).mul_const (direction a b A j i)).const_add (A j i)
      using 1
    simp only [one_mul, direction_entry]
    split_ifs <;> simp [unit_symbol]
  change HasDerivAt (fun t ↦ eval (r t) f) (eval (fun i : 𝓘 ↦ A i.2 i.1) (D f)) 0
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : D (MvPolynomial.C c) = 0 := D.map_algebraMap c
    simp only [hc, eval_C, map_zero]
    exact hasDerivAt_const _ _
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
    have hr : r 0 = (fun i : 𝓘 ↦ A i.2 i.1) := by funext j; simp [r]
    convert! hf.mul (hx i) using 1
    rw [hr]
    ring

/-- Infinitesimal equivariance on the associated graded algebra. -/
theorem equivariant {u : UEA p q} (hu : u ∈ level n) (a b : Index p q) (X : Mat p q) :
    HasDerivAt (fun t : ℂ ↦ symbol n u (X + t • direction a b X)) (symbol n (ad a b u) X) 0 := by
  have he := (pbwSymbol_envelopingAdjoint (basis p q) (unitMatrix a b) hu).2
  change pbwSymbol (basis p q) n (ad a b u) = _ at he
  simp only [symbol_apply,he]
  exact eval_derivation a b X _

end PBW

end Kernel
end Upq
