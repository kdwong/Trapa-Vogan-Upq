import ClassicalFPP.SectionTenAdditive
import ClassicalFPP.ZuckermanTensorProjection
import Upq.Aq.ExteriorTensor
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Sign

/-! # The tensor identity for finite-dimensional Levi types

The first coordinate of a cell is the index of its factor. The second
is an integral entry of the infinitesimal character, with the ambient
shift restored. Entries in one factor are unordered. Repetitions inside
a factor correspond to a singular Weyl numerator. -/
noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open scoped Classical
variable {p q n : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J : Columns} {c d : Column} {k δ : ℤ} {α β γ : Type}


namespace WeylTensor

abbrev RingOf (α : Type) := AddMonoidAlgebra ℤ (α → ℤ)

variable {κ : Type} (c : α → κ) [Fintype α] [DecidableEq α]

/-- Alternation over the permutations preserving the Levi blocks.
The entries of x already include the shift by the half sum of roots. -/
def numerator (x : α → ℤ) : RingOf α :=
  ∑ σ : Perm α, if ∀ i, c (σ i) = c i then
    AddMonoidAlgebra.single (x ∘ σ) (σ.sign : ℤ) else 0

def shift (δ : ℤ) (s : α → Bool) (i : α) : ℤ := δ * (s i).toNat

/-- The torus character of the exterior power of the defining
representation or its dual, for δ equal to 1 or -1 respectively. -/
def exterior (δ : ℤ) (m : ℕ) : RingOf α :=
  ∑ s : α → Bool, if (∑ i, (s i).toNat) = m then
    AddMonoidAlgebra.single (shift δ s) 1 else 0

/-- Multiplication by the exterior character commutes with alternation.
This identity includes weights on the walls. -/
theorem pieri (x : α → ℤ) (δ : ℤ) (m : ℕ) :
    numerator c x * exterior δ m =
      ∑ s : α → Bool, if (∑ i, (s i).toNat) = m then
        numerator c (x + shift δ s) else 0 := by
  unfold numerator exterior
  simp only [← Finset.sum_filter]
  rw [sum_mul,sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [mul_sum]
  simp only [sum_filter]
  apply Fintype.sum_equiv (σ.arrowCongr (Equiv.refl Bool))
  intro s
  change _ = if (∑ i, (s (σ.symm i)).toNat) = m then
    AddMonoidAlgebra.single ((x + shift δ (s ∘ σ.symm)) ∘ σ) (σ.sign : ℤ) else 0
  rw [show (∑ i, (s (σ.symm i)).toNat) = ∑ i, (s i).toNat from
    σ.symm.sum_comp (fun i ↦ (s i).toNat)]
  have he : (x + shift δ (s ∘ σ.symm)) ∘ σ = x ∘ σ + shift δ s := by
    funext i
    simp [shift]
  rw [he]
  split
  · rw [AddMonoidAlgebra.single_mul_single,mul_one]
  · rfl

/-- The two equal entries of a singular Levi weight give cancelling
terms, also after any additive operation on the character. -/
theorem collision (x : α → ℤ) (E : RingOf α →+ Virtual G)
    {i j : α} (hij : i ≠ j) (hc : c i = c j) (hx : x i = x j) :
    E (numerator c x) = 0 := by
  let ρ := Equiv.swap i j
  have hρ {β : Type} (f : α → β) (h : f i = f j) (k : α) : f (ρ k) = f k := by
    by_cases hi : k = i
    · simpa [ρ,hi] using h.symm
    by_cases hj : k = j
    · simpa [ρ,hj] using h
    rw [show ρ k = k from Equiv.swap_apply_of_ne_of_ne hi hj]
  have he : numerator c x = -numerator c x := by
    rw [numerator,← sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.mulLeft ρ)
    intro σ
    have h₁ : x ∘ (ρ * σ) = x ∘ σ := funext fun k ↦ hρ x hx (σ k)
    have h₂ : (∀ k, c ((ρ * σ) k) = c k) ↔ ∀ k, c (σ k) = c k := by
      simp only [Equiv.Perm.mul_apply,hρ c hc]
    simp only [Equiv.coe_mulLeft,h₁,h₂,map_mul,Units.val_mul]
    rw [show (ρ.sign : ℤ) = -1 by simp [ρ,Equiv.Perm.sign_swap hij]]
    split <;> simp [AddMonoidAlgebra.single_neg]
  have hn := congrArg E he
  rw [map_neg] at hn
  ext k
  have hm := DFunLike.congr_fun hn k
  rw [Finsupp.neg_apply] at hm
  rw [Finsupp.zero_apply]
  omega

end WeylTensor

def translateCell (k : ℤ) (f : ℤ → ℤ) (v : Cell) : Cell := (v.1,f v.2 + k)

def move (δ : ℤ) (v : α → Cell) (s : α → Bool) (i : α) : Cell :=
  ((v i).1,(v i).2 + δ * (s i).toNat)

abbrev EulerMap (G : UnitaryPair p q) :=
  Multiset ℤ → Multiset ℤ → Multiset Cell → Virtual G

def initial (V : EulerMap G) (I : Columns) := V (opens 0 I) (closes 0 I) (cells 0 I)

def deform (V : EulerMap G) : Cohomological G :=
  fun I k f ↦ V (opens 0 I) (closes 0 I) ((cells 0 I).map (translateCell k f))

/-- Centered Euler induction for finite-dimensional Levi types. The
operators are tensor product by an exterior power of the defining module
or its dual followed by projection to a generalized infinitesimal
character. -/
structure Family (G : UnitaryPair p q) where
  V : EulerMap G
  project : ℤ → Projectors G
  positive : ∀ δ, δ = 1 ∨ δ = -1 → ∀ m L, Monotone (project δ m L)
  singular : ∀ A B R, ¬ R.Nodup → V A B R = 0
  /-- Pieri's formula and the tensor identity before central selection. -/
  tensor : ∀ {I : Columns}, Signature I p q → ∀ {α : Type} [Fintype α] [DecidableEq α] (v : α → Cell),
    (enum v).Nodup → (enum v).map Prod.fst = opens 0 I + closes 0 I →
    ∀ δ, δ = 1 ∨ δ = -1 → ∀ (m : ℕ) (L : Multiset ℤ),
      project δ m L (V (opens 0 I) (closes 0 I) (enum v)) =
        ∑ s : α → Bool,
          if (∑ i, (s i).toNat) = m ∧ (enum (move δ v s)).map Prod.snd = L
            then V (opens 0 I) (closes 0 I) (enum (move δ v s)) else 0
  /-- Concentration at a one-dimensional inducing representation. -/
  zero : ∀ {I X}, Signature I p q → Admissible I → Induces G I X →
    Subsingleton X.V → initial V I = 0
  simple : ∀ {I X}, Signature I p q → Admissible I → Induces G I X →
    ∀ (hc : X.IsHarishChandra) (hi : X.IsIrreducible), initial V I = singletonClass G ⟨X,hc,hi⟩

/-- Unprojected Euler induction. The variables consist of the sizes
of both compact parts of each factor and the shifted highest weights.
Equal entries in one factor give the zero Weyl numerator. -/
structure LeviInduction (G : UnitaryPair p q) where
  V : EulerMap G
  T : Exterior G
  /-- The centered Euler class at a character is the actual alternating
  sum of the normalized derived functors, in every range. -/
  line : ∀ {I}, Signature I p q → ∀ (P : Parabolic G I) (Z : Representations.{0} P.pair),
    P.character Z →
      EulerClass G (fun j ↦ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z)
        P.N.degree (initial V I)
  singular : ∀ A B R, ¬ R.Nodup → V A B R = 0
  spectrum : ∀ {I}, Signature I p q → ∀ R : Multiset Cell,
    R.map Prod.fst = opens 0 I + closes 0 I →
      Supported (V (opens 0 I) (closes 0 I) R) (R.map Prod.snd)
  /-- Tensor identity and the exterior Pieri rule before projection. -/
  tensor : ∀ {I : Columns}, Signature I p q → ∀ {α : Type} [Fintype α] [DecidableEq α] (v : α → Cell),
    (enum v).Nodup → (enum v).map Prod.fst = opens 0 I + closes 0 I →
    ∀ δ, δ = 1 ∨ δ = -1 → ∀ m : ℕ,
      T.tensor δ m (V (opens 0 I) (closes 0 I) (enum v)) =
        ∑ s : α → Bool,
          if (∑ i, (s i).toNat) = m
            then V (opens 0 I) (closes 0 I) (enum (move δ v s)) else 0

namespace LeviInduction
variable (M : LeviInduction G)

theorem selected (hs : Signature I p q) [Fintype α] [DecidableEq α] (v : α → Cell)
    (hn : (enum v).Nodup) (he : (enum v).map Prod.fst = opens 0 I + closes 0 I)
    (δ : ℤ) (hd : δ = 1 ∨ δ = -1) (m : ℕ) (L : Multiset ℤ) :
    M.T.project δ m L (M.V (opens 0 I) (closes 0 I) (enum v)) =
      ∑ s : α → Bool, if (∑ i, (s i).toNat) = m ∧ (enum (move δ v s)).map Prod.snd = L
        then M.V (opens 0 I) (closes 0 I) (enum (move δ v s)) else 0 := by
  apply M.T.selected (χ := fun s ↦ (enum (move δ v s)).map Prod.snd) (M.tensor hs v hn he δ hd m)
  intro s _
  apply M.spectrum hs
  rw [enum_map,← he,enum_map]
  rfl

theorem middle (hs : Signature I p q) (ha : Admissible I) (hx : Induces G I X) :
    Series G X (initial M.V I) := by
  obtain ⟨P,Z,hZ,⟨e⟩⟩ := hx
  exact (M.line hs P Z hZ).middle (External.trapa P Z hs (admissible_iff_mediocre.mp ha) hZ).1 e

def family : Family G where
  V := M.V
  project := M.T.project
  positive := M.T.positive
  singular := M.singular
  tensor := by
    intro I hs α _ _ v hn he
    exact M.selected hs v hn he
  zero := fun hs ha hx hn ↦ (M.middle hs ha hx).trivial hn
  simple := fun hs ha hx hc hi ↦ (M.middle hs ha hx).simple hc hi

end LeviInduction
namespace WeylTensor

/-- The regular chamber with ordering given by r inside each block. -/
def chamber (c r x : α → ℤ) : Prop :=
  Function.Injective (fun i ↦ (c i,x i)) ∧
    ∀ i j, c i = c j → r i < r j → x i < x j

open ClassicalFPP.Representations

/-- Tensor the ambient modules by the dual of a finite-dimensional
module. The dual convention agrees with FPP's right adjoint. -/
abbrev ambientTensor (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V] :=
  tensorRight (finiteDualModule G.algebraic.separates W) G.algebraic.separates

variable (P : Parabolic G I)

local instance restrictedFinite (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V] :
    FiniteDimensional ℂ (restrictCompact P.N.compact W).V :=
  inferInstanceAs (FiniteDimensional ℂ W.V)

abbrev restrictedTensor (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V] :=
  tensorRight (finiteDualModule P.N.ambientPresentation.separates
    (restrictCompact P.N.compact W)) P.N.ambientPresentation.separates

abbrev derived (n : ℕ) :=
  zuckermanDerived (Q := P.N.ambientPair) G.algebraic.preservesBracket
    P.N.ambient_bracket P.N.compact.coordinate.toCoalgHom.toLinearMap n

/-- Tensor on composition series, prior to induction. -/
def Acts (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V]
    (T : Virtual G →+ Virtual G) : Prop :=
  ∀ {X A}, Series G X A → Series G ((ambientTensor W).obj X) (T A)

set_option maxHeartbeats 1000000 in
/-- FPP's derived projection formula transports each composition
series. The same bound on the nonzero degrees works after tensoring. -/
theorem project_euler (Z : Representations.{0} P.pair)
    (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V]
    (T : Virtual G →+ Virtual G) (hT : Acts W T) {A : Virtual G}
    (h : EulerClass G (fun j ↦ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z)
      P.N.degree A) :
    EulerClass G (fun j ↦ (derived P j).obj
      ((restrictedTensor P W).obj (P.N.normalizedCoinductionFunctor.obj Z)))
        P.N.degree (T A) := by
  let D j := (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z
  let e (j : ℕ) := (zuckermanDerivedTensorDualIso P.N.compact
    G.algebraic.separates P.N.ambientPresentation.separates W
    G.algebraic.preservesBracket P.N.ambient_bracket j).app
      (P.N.normalizedCoinductionFunctor.obj Z)
  obtain ⟨n,hn,B,hB,hzero,rfl⟩ := h
  refine ⟨n,hn,fun j ↦ T (B j),fun j ↦ (hT (hB j)).of_iso (e j).symm,?_,?_⟩
  · intro j hj
    let : Subsingleton (D j).V := hzero j hj
    have hz : Subsingleton ((ambientTensor W).obj (D j)).V := by
      change Subsingleton (TensorProduct ℂ (D j).V (finiteDualModule G.algebraic.separates W).V)
      infer_instance
    exact @Function.Surjective.subsingleton _ _ _ hz (surjective_of_epi (e j).hom)
  · rw [map_sum]
    exact sum_congr rfl fun _ _ ↦ map_zsmul _ _ _

/-- A filtration by normalized coinductions from finite-dimensional Levi
modules. All its arrows are morphisms of the ambient algebraic pair with
the smaller compact group. -/
inductive ParabolicFiltration :
    Representations.{0} P.N.ambientPair → List (Representations.{0} P.pair) → Prop
  | nil {X : Representations.{0} P.N.ambientPair} : Subsingleton X.V → ParabolicFiltration X []
  | step {X Y : Representations.{0} P.N.ambientPair} {Z : Representations.{0} P.pair}
      {l} (i : Y ⟶ X) (f : X ⟶ P.N.normalizedCoinductionFunctor.obj Z)
      (hi : Function.Injective (linearMap i)) (hf : Function.Surjective (linearMap f))
      (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f))
      (hz : FiniteDimensional ℂ Z.V) (h : ParabolicFiltration Y l) :
      ParabolicFiltration X (Z :: l)

abbrev cohomology (X : Representations.{0} P.N.ambientPair) (j : ℕ) :=
  (derived P j).obj X

/-- The bounded long exact sequence on composition factors. D j is the
class of the image of the connecting map into degree j of the submodule.
There is no incoming map at degree zero. -/
def LongExact : Prop := ∀ {X Y Z : Representations.{0} P.N.ambientPair}
    (i : Y ⟶ X) (f : X ⟶ Z),
    Function.Injective (linearMap i) → Function.Surjective (linearMap f) →
    LinearMap.range (linearMap i) = LinearMap.ker (linearMap f) →
    ∀ (A C : ℕ → Virtual G) (n : ℕ),
      (∀ j, Series G (cohomology P X j) (A j)) →
      (∀ j, Series G (cohomology P Z j) (C j)) →
      (∀ j > n, Subsingleton (cohomology P X j).V) →
      (∀ j > n, Subsingleton (cohomology P Z j).V) →
      ∃ B D : ℕ → Virtual G, (∀ j, Series G (cohomology P Y j) (B j)) ∧
        (∀ j > n+1, Subsingleton (cohomology P Y j).V) ∧
        D 0 = 0 ∧ D (n+2) = 0 ∧ ∀ j, B j + C j = A j + D j + D (j+1)

/-- Additivity of the centered Euler characteristic. -/
theorem euler_exact (h : LongExact P)
    {X Y Z : Representations.{0} P.N.ambientPair} (i : Y ⟶ X) (f : X ⟶ Z)
    (hi : Function.Injective (linearMap i)) (hf : Function.Surjective (linearMap f))
    (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f))
    {U V : Virtual G} (hU : EulerClass G (cohomology P X) P.N.degree U)
    (hV : EulerClass G (cohomology P Z) P.N.degree V) :
    EulerClass G (cohomology P Y) P.N.degree (U - V) := by
  obtain ⟨m,hm,A,hA,ha,rfl⟩ := hU
  obtain ⟨n,hn,C,hC,hc,rfl⟩ := hV
  let k := max m n
  obtain ⟨B,D,hB,hb,h₀,hd,hD⟩ := h i f hi hf he A C k hA hC
    (fun j hj ↦ ha j (by omega)) (fun j hj ↦ hc j (by omega))
  let s := fun j : ℕ ↦ (-1 : ℤ)^(j+P.N.degree)
  have cancel (t : ℕ) :
      ∑ j ∈ range t, s j • (D j + D (j+1)) = -(s t • D t) := by
    induction t with
    | zero => simp [h₀]
    | succ t ih =>
      rw [sum_range_succ,ih,smul_add,neg_add_cancel_left]
      simp only [s,show t+1+P.N.degree = t+P.N.degree+1 by omega,pow_succ,mul_neg_one,
        neg_smul,neg_neg]
  have extend (L : ℕ → Virtual G) (m : ℕ) (hle : m ≤ k)
      (hz : ∀ j > m, L j = 0) :
      ∑ j ∈ range (m+1), s j • L j = ∑ j ∈ range (k+2), s j • L j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw [hz _ (by rw [mem_range] at hj; omega),smul_zero]
  refine ⟨k+1,by omega,B,hB,hb,?_⟩
  change (∑ j ∈ range (m+1), s j • A j) - (∑ j ∈ range (n+1), s j • C j) = _
  rw [extend A m (by omega) (fun j hj ↦ (hA j).trivial (ha j hj)),
    extend C n (by omega) (fun j hj ↦ (hC j).trivial (hc j hj)),sub_eq_iff_eq_add]
  have ht := cancel (k+2)
  rw [hd,smul_zero,neg_zero] at ht
  rw [← add_zero (∑ j ∈ range (k+2), s j • A j),← ht,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← smul_add,← smul_add,← add_assoc,← hD]

/-- Euler induction on a filtered module is the sum of its values on the
successive quotients. The order of the filtration is immaterial. -/
theorem filtered_euler (h : LongExact P)
    (C : Representations.{0} P.pair → RingOf α) (E : RingOf α →+ Virtual G)
    (hC : ∀ Z : Representations.{0} P.pair, FiniteDimensional ℂ Z.V →
      EulerClass G (cohomology P (P.N.normalizedCoinductionFunctor.obj Z))
        P.N.degree (E (C Z))) {X l} (hl : ParabolicFiltration P X l)
    {A : Virtual G} (hA : EulerClass G (cohomology P X) P.N.degree A) :
    A = E (l.map C).sum := by
  induction hl generalizing A with
  | @nil X hz =>
    obtain ⟨n,_,B,hB,_,rfl⟩ := hA
    rw [List.map_nil,List.sum_nil,map_zero]
    refine sum_eq_zero fun j _ ↦ ?_
    have : (derived P j).Additive := by
      unfold derived zuckermanDerived
      exact SectionTen.derived_additive _ _
    have hs := (zero_iff _).mp ((derived P j).map_isZero ((zero_iff _).mpr hz))
    rw [(hB j).trivial hs,smul_zero]
  | @step X Y Z l i f hi hf he hz _ ih =>
    have eq := ih (euler_exact P h i f hi hf he hA (hC Z hz))
    rw [List.map_cons,List.sum_cons,map_add,add_comm]
    exact sub_eq_iff_eq_add.mp eq

/-- Finite-dimensional characters in a Levi Weyl chamber. C records
shifted Levi numerators and D the ordinary character of the restricted
dual coefficient. The filtration is a statement before taking any
derived functor. Its last equality is an identity of finite characters. -/
structure InducingCharacters (c r : α → ℤ) [Fintype α] [DecidableEq α]
    (T : Exterior G) (E : RingOf α →+ Virtual G) where
  C : Representations.{0} P.pair → RingOf α
  D : Representations.{0} G.pair → RingOf α
  exact : LongExact P
  irreducible : ∀ x, chamber c r x →
    ∃ Z : Representations.{0} P.pair, FiniteDimensional ℂ Z.V ∧ C Z = numerator c x
  value : ∀ Z : Representations.{0} P.pair, FiniteDimensional ℂ Z.V →
    EulerClass G (cohomology P (P.N.normalizedCoinductionFunctor.obj Z)) P.N.degree (E (C Z))
  filtration : ∀ (Z : Representations.{0} P.pair), FiniteDimensional ℂ Z.V →
    ∀ (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V],
      ∃ l, ParabolicFiltration P
        ((restrictedTensor P W).obj (P.N.normalizedCoinductionFunctor.obj Z)) l ∧
        (l.map C).sum = C Z * D W
  exteriorPower : ∀ δ, δ = 1 ∨ δ = -1 → ∀ m,
    ∃ (W : Representations.{0} G.pair) (_hf : FiniteDimensional ℂ W.V),
      Acts W (T.tensor δ m) ∧ D W = exterior δ m

/-- The tensor identity on Levi numerators follows from the filtration,
the long exact sequence, and the derived projection formula. -/
theorem InducingCharacters.product [Fintype α] [DecidableEq α] {c r : α → ℤ}
    {T : Exterior G} {E : RingOf α →+ Virtual G} (M : InducingCharacters P c r T E)
    {x : α → ℤ} (hx : chamber c r x) (hd : δ = 1 ∨ δ = -1) (m : ℕ) :
    T.tensor δ m (E (numerator c x)) = E (numerator c x * exterior δ m) := by
  obtain ⟨Z,hZ,he⟩ := M.irreducible x hx
  obtain ⟨W,hf,ht,hw⟩ := M.exteriorPower δ hd m
  obtain ⟨l,hl,hc⟩ := M.filtration Z hZ W
  rw [← he,← hw,← hc]
  exact filtered_euler P M.exact M.C E M.value hl (project_euler P Z W _ ht (M.value Z hZ))

/-- Euler induction on a finite-dimensional Levi representation. The
Weyl chamber chooses a basis of shifted alternating characters. -/
structure EulerOperation (G : UnitaryPair p q) where
  V : EulerMap G
  T : Exterior G
  line : ∀ {I}, Signature I p q → ∀ (P : Parabolic G I) (Z : Representations.{0} P.pair),
    P.character Z →
      EulerClass G (fun j ↦ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z)
        P.N.degree (initial V I)
  spectrum : ∀ {I}, Signature I p q → ∀ R : Multiset Cell, R.Nodup →
    R.map Prod.fst = opens 0 I + closes 0 I →
      Supported (V (opens 0 I) (closes 0 I) R) (R.map Prod.snd)
  character : ∀ {I}, Signature I p q → ∀ {α : Type} [Fintype α] [DecidableEq α]
    (c r : α → ℤ), enum c = opens 0 I + closes 0 I → chamber c r r →
    ∃ (P : Parabolic G I) (E : RingOf α →+ Virtual G),
      Nonempty (InducingCharacters P c r T E) ∧ ∀ x, chamber c r x →
        E (numerator c x) = V (opens 0 I) (closes 0 I) (enum fun i ↦ (c i,x i))

namespace EulerOperation
variable (M : EulerOperation G)

def extend : EulerMap G := fun A B R ↦ if R.Nodup then M.V A B R else 0

theorem regular_shift {c r : α → ℤ} (_hr : chamber c r r)
    (hd : δ = 1 ∨ δ = -1) (s : α → Bool)
    (hi : Function.Injective (fun i ↦ (c i,(r + shift δ s) i))) :
    chamber c r (r + shift δ s) := by
  refine ⟨hi,?_⟩
  intro i j he hij
  have hne : (r + shift δ s) i ≠ (r + shift δ s) j :=
    fun e ↦ hij.ne (congrArg r (hi (Prod.ext he e)))
  simp only [Pi.add_apply,shift] at hne ⊢
  rcases hd with rfl|rfl <;> cases h₁ : s i <;> cases h₂ : s j <;>
    simp [h₁,h₂] at hne ⊢ <;> omega

theorem enum_regular [Fintype α] {v : α → Cell} :
    (enum v).Nodup ↔ Function.Injective v := by
  rw [enum,Multiset.nodup_map_iff_inj_on univ.nodup]
  constructor
  · exact fun h i j e ↦ h i (by simp) j (by simp) e
  · exact fun h _ _ _ _ e ↦ h e

theorem tensor (hs : Signature I p q) [Fintype α] [DecidableEq α] (v : α → Cell)
    (hn : (enum v).Nodup) (he : (enum v).map Prod.fst = opens 0 I + closes 0 I)
    (δ : ℤ) (hd : δ = 1 ∨ δ = -1) (m : ℕ) :
    M.T.tensor δ m (M.extend (opens 0 I) (closes 0 I) (enum v)) =
      ∑ s : α → Bool, if (∑ i, (s i).toNat) = m
        then M.extend (opens 0 I) (closes 0 I) (enum (move δ v s)) else 0 := by
  let c := Prod.fst ∘ v
  let r := Prod.snd ∘ v
  have hr : chamber c r r := ⟨enum_regular.mp hn,fun _ _ _ h ↦ h⟩
  rw [enum_map] at he
  obtain ⟨P,E,⟨K⟩,hE⟩ := M.character hs c r he hr
  have h₀ : E (numerator c r) = M.V (opens 0 I) (closes 0 I) (enum v) := hE r hr
  have hp := K.product P hr hd m
  rw [extend,if_pos hn,← h₀,hp,pieri,map_sum]
  apply sum_congr rfl
  intro s _
  rw [apply_ite E,map_zero]
  split
  · rw [extend]
    split
    · next hh => exact hE _ (regular_shift hr hd s (enum_regular.mp hh))
    · next hh =>
      rw [enum_regular,Function.Injective] at hh
      push Not at hh
      obtain ⟨i,j,hij,hn'⟩ := hh
      have hc := congrArg Prod.fst hij
      have hx := congrArg Prod.snd hij
      exact collision c (r + shift δ s) E hn' hc hx
  · rfl

def induction : LeviInduction G where
  V := M.extend
  T := M.T
  line := by
    intro I hs P Z hZ
    rw [initial,extend,if_pos (cells_nodup 0 I)]
    exact M.line hs P Z hZ
  singular := fun A B R h ↦ if_neg h
  spectrum := by
    intro I hs R he
    rw [extend]
    split
    · next hn => exact M.spectrum hs R hn he
    · intro U h
      exact (h rfl).elim
  tensor := by
    intro I hs α _ _ v hn he δ hd m
    exact M.tensor hs v hn he δ hd m

end EulerOperation
end WeylTensor

/-- The additive Euler operation, its values on lines, infinitesimal
characters and the finite-dimensional filtration on the inducing side. -/
axiom External.cohomologicalEuler (G : UnitaryPair p q) : WeylTensor.EulerOperation G

def External.eulerInduction (G : UnitaryPair p q) : LeviInduction G :=
  (External.cohomologicalEuler G).induction

def External.leviCharacters (G : UnitaryPair p q) : Family G :=
  (External.eulerInduction G).family

end Upq.Aq.Pf
