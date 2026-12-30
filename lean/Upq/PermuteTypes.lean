import Upq.CompactRoots
import Upq.CompactSigns

/-! # Permuting the compact coordinates -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {A B : Order n}

/-- The action of a permutation matrix in a finite-dimensional unitary
representation of U(n). This is the ordinary integration theorem for
compact Lie algebras with integral torus weights, followed by conjugation
of the matrix units by a permutation matrix. See Hall, Lie Groups, Lie
Algebras, and Representations, Chapters 5 and 12. -/
axiom Space.External.permutation (hl : L.Rational) (π : Equiv.Perm (Fin n)) :
    ∃ f : Module.End ℂ L.V, (∀ x y, ⟪f x,f y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
      ∀ i j x, L.E (π i) (π j) (f x) = f (L.E i j x)

namespace Order
def Crossing.permute (π : Equiv.Perm (Fin n)) (c : Crossing n) : Crossing n :=
  ⟨π c.i,π c.j,c.x⟩

structure Relabel (A B : Order n) (π : Equiv.Perm (Fin n)) : Prop where
  row : ∀ i, B.row (π i) = A.row i
  pos : ∀ i, B.σ i = π (A.σ i)

namespace Relabel
variable {π : Equiv.Perm (Fin n)} (h : Relabel A B π)
include h

theorem weight (i : Fin n) : B.γ (π i) = A.γ i := by rw [γ,h.row]; rfl

theorem word : B.word = A.word.map (Crossing.permute π) := by
  have ho (i : Fin n) : B.outward i = Crossing.permute π ∘ A.outward i := by
    funext j
    simp [outward,Crossing.permute,h.pos,ν,h.row]
  have hi (i : Fin n) : B.inward i = Crossing.permute π ∘ A.inward i := by
    funext j
    simp [inward,Crossing.permute,h.pos,ν,h.row]
  rw [Order.word,Order.word,List.map_flatMap]
  congr 1
  funext i
  simp only [sweep,ho,hi,List.map_append,List.map_map]

theorem product (hl : L.Rational) {f : Module.End ℂ L.V}
    (hf : ∀ i j x, L.E (π i) (π j) (f x) = f (L.E i j x))
    (w : List (Crossing n)) (x : L.V) :
    B.operator L (w.map (Crossing.permute π)) (f x) = f (A.operator L w x) := by
  have he (i j : Fin n) (t : ℝ) (v : L.V) :
      L.exchange B.γ (π i) (π j) t (f v) = f (L.exchange A.γ i j t v) := by
    unfold Space.exchange
    simp only [Space.diff,h.weight]
    apply Hermitian.spectral_map
    intro y
    unfold Space.raise
    rw [h.weight,h.weight]
    split <;> simp only [hl.adjoint,Module.End.mul_apply,hf]
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    simp only [List.map_cons,Crossing.permute,operator,Module.End.mul_apply,he]
    exact ih _

theorem nonnegative (hl : L.Rational) (hp : B.Nonnegative L) : A.Nonnegative L := by
  obtain ⟨f,hi,hf⟩ := Space.External.permutation hl π
  intro v hv
  have hw : f v ∈ L.weight B.γ := by
    intro i
    obtain ⟨j,rfl⟩ := π.surjective i
    rw [h.weight,hf,hv,map_smul]
  have hh := hp _ hw
  rw [H,h.word,h.product hl hf,hi] at hh
  exact hh

end Relabel
end Order
end Upq.Angular
