import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Exact.Basic

noncomputable section

namespace ClassicalFPP

variable {k A B C : Type*} [Field k]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]

/-- A filtration-preserving map restricted to the indicated filtration terms. -/
def restrictFiltration (F : ℕ → Submodule k A) (G : ℕ → Submodule k B)
    (f : A →ₗ[k] B) (hf : ∀ i, F i ≤ (G i).comap f) (i : ℕ) : F i →ₗ[k] G i :=
  (f.comp (F i).subtype).codRestrict (G i) (fun x ↦ hf i x.property)

private abbrev previousFiltration (F : ℕ → Submodule k A) (i : ℕ) : Submodule k (F (i + 1)) :=
  (F i).comap (F (i + 1)).subtype

/-- The associated graded term in positive filtration degree. -/
abbrev FiltrationSuccessor (F : ℕ → Submodule k A) (i : ℕ) :=
  F (i + 1) ⧸ previousFiltration F i

/-- The induced map on successive filtration quotients. -/
def successiveFiltrationMap (F : ℕ → Submodule k A) (G : ℕ → Submodule k B)
    (f : A →ₗ[k] B) (hf : ∀ i, F i ≤ (G i).comap f) (i : ℕ) :
    FiltrationSuccessor F i →ₗ[k] FiltrationSuccessor G i :=
  (previousFiltration F i).mapQ (previousFiltration G i)
    (restrictFiltration F G f hf (i + 1)) (fun _ hx ↦ hf i hx)

/-- Exactness of all associated graded terms implies exactness for an exhaustive filtration. -/
theorem exact_of_successiveFiltration
    (F : ℕ → Submodule k A) (G : ℕ → Submodule k B) (H : ℕ → Submodule k C)
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (hgf : g.comp f = 0)
    (hf : ∀ i, F i ≤ (G i).comap f) (hg : ∀ i, G i ≤ (H i).comap g)
    (hexhaustive : ∀ x : B, ∃ i : ℕ, x ∈ G i)
    (hzero : Function.Exact (restrictFiltration F G f hf 0) (restrictFiltration G H g hg 0))
    (hsucc : ∀ i, Function.Exact (successiveFiltrationMap F G f hf i)
      (successiveFiltrationMap G H g hg i)) :
    Function.Exact f g := by
  have hcomp (x : A) : g (f x) = 0 := LinearMap.congr_fun hgf x
  have lift : ∀ (i : ℕ) (x : B), x ∈ G i → g x = 0 → ∃ y : A, f y = x := by
    intro i
    induction i with
    | zero =>
      intro x hx hcycle
      have hz : restrictFiltration G H g hg 0 ⟨x, hx⟩ = 0 := Subtype.ext hcycle
      obtain ⟨y, hy⟩ := (hzero ⟨x, hx⟩).mp hz
      exact ⟨y, congrArg Subtype.val hy⟩
    | succ i ih =>
      intro x hx hcycle
      let X : G (i + 1) := ⟨x, hx⟩
      let q := (previousFiltration G i).mkQ
      have he : successiveFiltrationMap G H g hg i (q X) = 0 := by
        change (previousFiltration H i).mkQ (restrictFiltration G H g hg (i + 1) X) = 0
        rw [show restrictFiltration G H g hg (i + 1) X = 0 from Subtype.ext hcycle, map_zero]
      obtain ⟨y, hy⟩ := (hsucc i (q X)).mp he
      obtain ⟨v, rfl⟩ := (previousFiltration F i).mkQ_surjective y
      change q (restrictFiltration F G f hf (i + 1) v) = q X at hy
      have hp : X - restrictFiltration F G f hf (i + 1) v ∈ previousFiltration G i := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change q (X - restrictFiltration F G f hf (i + 1) v) = 0
        rw [map_sub, hy, sub_self]
      have hdiff : x - f v ∈ G i := hp
      have hcycle' : g (x - f v) = 0 := by
        rw [map_sub, hcycle, hcomp, sub_zero]
      obtain ⟨w, hw⟩ := ih _ hdiff hcycle'
      exact ⟨w + v, by rw [map_add, hw, sub_add_cancel]⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := hexhaustive x
    exact lift i x hi hx
  · rintro ⟨y, rfl⟩
    exact hcomp y

/-- Exactness follows by successively correcting cocycles along a finite descending filtration. -/
theorem exact_of_finite_descendingFiltration
    (G : ℕ → Submodule k B) (f : A →ₗ[k] B) (g : B →ₗ[k] C)
    (hgf : g.comp f = 0) (N : ℕ) (hG₀ : G 0 = ⊤) (hGN : G N = ⊥)
    (hstep : ∀ i < N, ∀ x : B, x ∈ G i → g x = 0 →
      ∃ y : A, x - f y ∈ G (i + 1)) : Function.Exact f g := by
  have hcomp (y : A) : g (f y) = 0 := LinearMap.congr_fun hgf y
  have lift : ∀ t ≤ N, ∀ x : B, x ∈ G (N - t) → g x = 0 → ∃ y : A, f y = x := by
    intro t
    induction t with
    | zero =>
      intro _ x hx _
      have hx₀ : x = 0 := by simpa only [Nat.sub_zero, hGN, Submodule.mem_bot] using hx
      exact ⟨0, by rw [map_zero, hx₀]⟩
    | succ t ih =>
      intro ht x hx hz
      have hi : N - (t + 1) < N := by omega
      obtain ⟨y, hy⟩ := hstep (N - (t + 1)) hi x hx hz
      have hy' : x - f y ∈ G (N - t) := by
        simpa only [show N - (t + 1) + 1 = N - t by omega] using hy
      have hz' : g (x - f y) = 0 := by rw [map_sub, hz, hcomp, sub_zero]
      obtain ⟨z, hz⟩ := ih (by omega) (x - f y) hy' hz'
      exact ⟨z + y, by rw [map_add, hz, sub_add_cancel]⟩
  intro x
  constructor
  · intro hx
    apply lift N le_rfl x
    · rw [Nat.sub_self, hG₀]
      exact Submodule.mem_top
    · exact hx
  · rintro ⟨y, rfl⟩
    exact hcomp y

end ClassicalFPP
