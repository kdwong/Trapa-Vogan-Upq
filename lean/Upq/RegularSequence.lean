import Upq.RationalSequence
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Specialization of families of vectors, including families with a second parameter -/

noncomputable section
open Filter Finset LinearMap
namespace Upq.Specialization
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def Regular (f : ℕ → V) (y : V) : Prop := ∀ l : V →ₗ[ℂ] ℂ, Scalar (fun n ↦ l (f n)) (l y)

namespace Regular
variable {f g : ℕ → V} {x y : V}

theorem const (x : V) : Regular (fun _ ↦ x) x := fun _ ↦ Scalar.const _

theorem map (hf : Regular f x) (T : V →ₗ[ℂ] W) :
    Regular (fun n ↦ T (f n)) (T x) := fun l ↦ hf (l.comp T)

theorem congr (hf : Regular f x) (he : f =ᶠ[atTop] g) : Regular g x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  intro l
  filter_upwards [hf l,eventually_ge_atTop N] with n hn h
  exact hn.congr fun i ↦ congrArg l (hN _ (h.trans (Nat.le_add_right n i)))

theorem add (hf : Regular f x) (hg : Regular g y) :
    Regular (fun n ↦ f n + g n) (x+y) := by
  intro l
  simp only [map_add]
  exact (hf l).add (hg l)

theorem sub (hf : Regular f x) (hg : Regular g y) :
    Regular (fun n ↦ f n - g n) (x-y) := by
  intro l
  simp only [map_sub]
  exact (hf l).sub (hg l)

theorem smul {s z} (hs : Scalar s z) (hf : Regular f x) :
    Regular (fun n ↦ s n • f n) (z • x) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact hs.mul (hf l)

theorem sum {ι : Type} {u : Finset ι} {b : ι → ℕ → V} {a : ι → V}
    (h : ∀ i ∈ u, Regular (b i) (a i)) :
    Regular (fun n ↦ ∑ i ∈ u, b i n) (∑ i ∈ u, a i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using const (0:V)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj ↦ h j (mem_insert_of_mem hj)))

theorem unique (hf : Regular f x) (hg : Regular f y) : x = y := by
  let b := Module.Free.chooseBasis ℂ V
  exact b.ext_elem (fun i ↦ (hf (b.coord i)).unique (hg (b.coord i)))

end Regular
end Upq.Specialization
