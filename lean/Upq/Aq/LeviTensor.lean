import ClassicalFPP.SectionTenAdditive
import ClassicalFPP.ZuckermanTensorProjection
import Upq.Aq.NumeratorSymmetry
import Upq.Aq.DerivedClasses
import Upq.Aq.ExteriorOperation
import Upq.Aq.LeviSpectrum
import Upq.Aq.EulerSpectrum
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

variable {κ : Type} (c : α → κ) [Fintype α] [DecidableEq α]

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
  rw [singular_numerator c x hij hc hx,map_zero]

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

open ClassicalFPP.Representations

variable (P : Parabolic G I)
attribute [local instance] restrictedFinite

set_option maxHeartbeats 1000000 in
/-- FPP's derived projection formula transports each composition
series. The same bound on the nonzero degrees works after tensoring. -/
theorem project_euler (Z : Representations.{0} P.pair)
    (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V]
    (T : Virtual G →+ Virtual G) (hT : Acts W T) {A : Virtual G}
    (h : EulerClass G (fun j ↦ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z)
      P.N.degree A) :
    EulerClass G (fun j ↦ (derived P j).obj
      (P.coinduceQ.obj (parabolicTensor P (P.N.normalizedInflationFunctor.obj Z) W)))
        P.N.degree (T A) := by
  let D j := (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z
  let e (j : ℕ) := (zuckermanDerivedTensorDualIso P.N.compact
    G.algebraic.separates P.N.ambientPresentation.separates W
    G.algebraic.preservesBracket P.N.ambient_bracket j).app
      (P.N.normalizedCoinductionFunctor.obj Z) ≪≫
    (derived P j).mapIso ((P.coinduceQ_tensor (restrictCompact P.N.compact W)).app
      (P.N.normalizedInflationFunctor.obj Z))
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

abbrev cohomology (X : Representations.{0} P.N.ambientPair) (j : ℕ) :=
  (derived P j).obj X

/-- The bounded long exact sequence on composition factors. D j is the
class of the image of the connecting map into degree j of the submodule.
There is no incoming map at degree zero. -/
theorem longExact {X Y Z : Representations.{0} P.N.ambientPair}
    (i : Y ⟶ X) (f : X ⟶ Z)
    (hi : Function.Injective (linearMap i)) (hf : Function.Surjective (linearMap f))
    (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f))
    (A C : ℕ → Virtual G) (n : ℕ)
    (hA : ∀ j, Series G (cohomology P X j) (A j))
    (hC : ∀ j, Series G (cohomology P Z j) (C j))
    (ha : ∀ j > n, Subsingleton (cohomology P X j).V)
    (hc : ∀ j > n, Subsingleton (cohomology P Z j).V) :
    Connecting (cohomology P Y) A C n := by
  let S := ShortComplex.mk i f (by
    apply hom_ext
    rw [linearMap_comp,linearMap_zero,← LinearMap.range_le_ker_iff,he])
  have hs : S.ShortExact := {
    exact := (shortComplex_exact_iff_range S).mpr he
    mono_f := mono_of_injective i hi
    epi_g := epi_of_surjective f hf }
  let _ := enoughInjectives P.N.ambient_bracket
  exact derived_classes (zuckermanFunctor (Q := P.N.ambientPair) G.algebraic.preservesBracket
    P.N.compact.coordinate.toCoalgHom.toLinearMap) S hs A C n hA hC ha hc

/-- Additivity of the centered Euler characteristic. -/
theorem euler_exact
    {X Y Z : Representations.{0} P.N.ambientPair} (i : Y ⟶ X) (f : X ⟶ Z)
    (hi : Function.Injective (linearMap i)) (hf : Function.Surjective (linearMap f))
    (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f))
    {U V : Virtual G} (hU : EulerClass G (cohomology P X) P.N.degree U)
    (hV : EulerClass G (cohomology P Z) P.N.degree V) :
    EulerClass G (cohomology P Y) P.N.degree (U - V) := by
  obtain ⟨m,hm,A,hA,ha,rfl⟩ := hU
  obtain ⟨n,hn,C,hC,hc,rfl⟩ := hV
  let k := max m n
  obtain ⟨B,D,hB,hb,h₀,hd,hD⟩ := longExact P i f hi hf he A C k hA hC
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
theorem filtered_euler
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
    have eq := ih (euler_exact P i f hi hf he hA (hC Z hz))
    rw [List.map_cons,List.sum_cons,map_add,add_comm]
    exact sub_eq_iff_eq_add.mp eq

/-- Evaluation of the centered Euler characteristic on finite-dimensional
inducing modules, in one ordered system of weight coordinates. -/
structure InducingCharacters (c r : α → ℤ) [Fintype α] [DecidableEq α]
    (E : RingOf α →+ Virtual G) where
  e : α ≃ Fin (p+q)
  order : ∀ i, ((P.layout.block (e i)).val : ℤ) = c i
  value : ∀ Z : Representations.{0} P.pair, FiniteDimensional ℂ Z.V →
    EulerClass G (cohomology P (P.N.normalizedCoinductionFunctor.obj Z)) P.N.degree
      (E (shiftedCharacter P e c r Z))

/-- The tensor identity on Levi numerators follows from the filtration,
the long exact sequence, and the derived projection formula. -/
theorem InducingCharacters.product [Fintype α] [DecidableEq α] {c r : α → ℤ}
    {E : RingOf α →+ Virtual G} (M : InducingCharacters P c r E) (T : Exterior G)
    (hr : chamber c r r) (hd : δ = 1 ∨ δ = -1) (m : ℕ) :
    T.tensor δ m (E (numerator c r)) = E (numerator c r * exterior δ m) := by
  obtain ⟨Z,hZ,he,_⟩ := basis_representation P M.e M.order hr hr
  obtain ⟨W,hf,hw⟩ := wedge_exists (G := G) hd m
  obtain ⟨l,hl,hc⟩ := exterior_filtration P M.e Z hZ W hw hd
  have hsum : (l.map (shiftedCharacter P M.e c r)).sum =
      shiftedCharacter P M.e c r Z * exterior δ m := by
    rw [shiftedCharacter,mul_right_comm,← hc]
    clear hl hc
    induction l with
    | nil => simp
    | cons Y l ih => simp only [List.map_cons,List.sum_cons,add_mul,ih,shiftedCharacter]
  rw [← he,← hsum]
  exact filtered_euler P _ E M.value hl
    (project_euler P Z W _ (exterior_acts T W hw hd) (M.value Z hZ))

/-- Euler induction on a finite-dimensional Levi representation. The
Weyl chamber chooses a basis of shifted alternating characters. -/
structure EulerOperation (G : UnitaryPair p q) where
  V : EulerMap G
  line : ∀ {I}, Signature I p q → ∀ (P : Parabolic G I) (Z : Representations.{0} P.pair),
    P.character Z →
      EulerClass G (fun j ↦ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z)
        P.N.degree (initial V I)
  character : ∀ {I}, Signature I p q → ∀ {α : Type} [Fintype α] [DecidableEq α]
    (c r : α → ℤ), enum c = opens 0 I + closes 0 I → chamber c r r →
    ∃ P : Parabolic G I, Nonempty (InducingCharacters P c r
      (onChamber c r fun x ↦ V (opens 0 I) (closes 0 I) (enum fun i ↦ (c i,x i))))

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

/-- The infinitesimal character is already determined by the
highest weight on each Levi block. -/
theorem spectrum (hs : Signature I p q) (R : Multiset Cell) (hn : R.Nodup)
    (he : R.map Prod.fst = opens 0 I + closes 0 I) :
    Supported (M.V (opens 0 I) (closes 0 I) R) (R.map Prod.snd) := by
  obtain ⟨v,hv⟩ := enumerate (α := Fin R.card) R (Fintype.card_fin _).symm
  rw [← hv] at hn he ⊢
  rw [enum_map] at he ⊢
  let c := Prod.fst ∘ v
  let r := Prod.snd ∘ v
  have hr : chamber c r r := ⟨enum_regular.mp hn,fun _ _ _ h ↦ h⟩
  obtain ⟨P,⟨K⟩⟩ := M.character hs c r he hr
  obtain ⟨Z,hZ,hc,hχ⟩ := basis_representation P K.e K.order hr hr
  have h := K.value Z hZ
  rw [hc,onChamber_numerator c hr _ hr] at h
  exact h.supported hχ

theorem tensor (hs : Signature I p q) [Fintype α] [DecidableEq α] (v : α → Cell)
    (hn : (enum v).Nodup) (he : (enum v).map Prod.fst = opens 0 I + closes 0 I)
    (δ : ℤ) (hd : δ = 1 ∨ δ = -1) (m : ℕ) :
    (exteriorOperation G).tensor δ m (M.extend (opens 0 I) (closes 0 I) (enum v)) =
      ∑ s : α → Bool, if (∑ i, (s i).toNat) = m
        then M.extend (opens 0 I) (closes 0 I) (enum (move δ v s)) else 0 := by
  let c := Prod.fst ∘ v
  let r := Prod.snd ∘ v
  have hr : chamber c r r := ⟨enum_regular.mp hn,fun _ _ _ h ↦ h⟩
  rw [enum_map] at he
  let V (x : α → ℤ) := M.V (opens 0 I) (closes 0 I) (enum fun i ↦ (c i,x i))
  let E := onChamber c r V
  obtain ⟨P,⟨K⟩⟩ := M.character hs c r he hr
  have hE (x : α → ℤ) (hx : chamber c r x) : E (numerator c x) = V x :=
    onChamber_numerator c hr V hx
  have h₀ : E (numerator c r) = M.V (opens 0 I) (closes 0 I) (enum v) := hE r hr
  have hp : (exteriorOperation G).tensor δ m (E (numerator c r)) = E (numerator c r * exterior δ m) :=
    K.product P (exteriorOperation G) hr hd m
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
  T := exteriorOperation G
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

end Upq.Aq.Pf
