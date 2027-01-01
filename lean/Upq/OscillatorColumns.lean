import Upq.TensorExtension

/-! # Tensoring with the two opposite vacuum columns -/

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
namespace Stage
variable (F : Stage S r s)
variable {F} {F' : Stage S (r+1) (s+1)}
variable {A : F.Actions} {A' : F'.Actions} {c : Columns r s}

/-- A pair of opposite single-column vacua on the polynomial space. -/
structure ColumnsExtension (A : F.Actions) (A' : F'.Actions) (c : Columns r s) where
  j : F.E.poly.Inclusion F'.E.poly c
  equivariant : Intertwines A.U A'.U j.map
  vacuum : ∀ g u v,
    F'.E.ω g (j.map u) (j.map v) = (vacuumNorm g:ℂ)^2 * F.E.ω g u v

namespace ColumnsExtension
variable (e : ColumnsExtension A A' c)

theorem omega (t : Cartan (min D.p D.q)) (u v : F.E.Y) :
    F'.E.ω (P.a t) (e.j.map u) (e.j.map v) =
      ((amplitude t ^ 2 : ℝ) : ℂ) * F.E.ω (P.a t) u v := by
  rw [e.vacuum,vacuum_cartan,Complex.ofReal_pow]

theorem isometry (u v : F.E.Y) : F'.E.ω 1 (e.j.map u) (e.j.map v) = F.E.ω 1 u v := by
  simpa [P.zero,amplitude] using e.omega 0 u v

/-- The extension on the algebraic tensor product. -/
structure Lift where
  map : F.J.B.V →ₗ[ℂ] F'.J.B.V
  injective : Function.Injective map
  pure : ∀ u x, map (F.E.pure u x) = F'.E.pure (e.j.map u) x

theorem lift (h : A.Unitary) (h' : A'.Unitary) : Nonempty e.Lift := by
  obtain ⟨L,hi,hL⟩ := Extends.exists_map (F := F) (F' := F') h.positive h'.positive e.isometry
  exact ⟨⟨L,hi,hL⟩⟩

namespace Lift
variable {e} (L : e.Lift)

set_option maxHeartbeats 550000 in
theorem source (i j : Index D.p D.q) (h : sign i = sign j) (v : F.J.B.V) :
    F'.sourceAction i j (L.map v) = L.map (F.sourceAction i j v) := by
  induction v using F.E.induction with
  | hp u x =>
    rw [L.pure,A'.pure_action i j h,A.pure_action i j h,map_sub,L.pure,L.pure,
      e.equivariant ⟨(i,j),h⟩]
  | hz => simp only [map_zero]
  | ha _ _ hx hy => simp only [map_add,hx,hy]
  | hs _ _ hx => simp only [map_smul,hx]

theorem fixed (x : F.W.V) : L.map (F.ι x) ∈ F'.fixedSpace := by
  have hx : F.ι x ∈ F.fixedSpace := x.property
  simp only [fixedSpace,Joint.fixedSpace,mem_iInf,LinearMap.mem_ker] at hx ⊢
  intro i j h
  exact (L.source i j h _).trans (by rw [hx i j h,map_zero])

theorem grade (d : ℝ) (x : F.W.V) (hx : x ∈ F.W.grade d) :
    L.map (F.ι x) ∈ F'.tensors (F'.E.poly.grade d) := by
  suffices F.tensors (F.E.poly.grade d) ≤ (F'.tensors (F'.E.poly.grade d)).comap L.map from
    this (show F.ι x ∈ F.tensors (F.E.poly.grade d) from hx)
  refine span_le.mpr ?_
  rintro _ ⟨u,hu,y,rfl⟩
  change L.map (F.E.pure u y) ∈ F'.tensors (F'.E.poly.grade d)
  rw [L.pure]
  exact subset_span ⟨_,e.j.grade d u hu,_,rfl⟩

theorem old (i j : Index r s) (h : sign i = sign j) (v : F.J.B.V) :
    F'.J.G.units F'.J.B (c.old i) (c.old j) (L.map v) = L.map (F.J.G.units F.J.B i j v) := by
  have ho : sign (c.old i) = sign (c.old j) := by
    cases i <;> cases j <;> exact h
  induction v using F.E.induction with
  | hp u x =>
    rw [L.pure,F'.transport _ _ ho,F.transport i j h,e.j.old i j h,L.pure]
  | hz => simp only [map_zero]
  | ha _ _ hx hy => simp only [map_add,hx,hy]
  | hs _ _ hx => simp only [map_smul,hx]

theorem new (i : Index (r+1) (s+1)) (b : ℂ)
    (h : ∀ u, F'.E.poly.E i i (e.j.map u) = b • e.j.map u) (v : F.J.B.V) :
    F'.J.G.units F'.J.B i i (L.map v) = b • L.map v := by
  induction v using F.E.induction with
  | hp u x => rw [L.pure,F'.transport i i rfl,h,map_smul,LinearMap.smul_apply]
  | hz => simp
  | ha _ _ hx hy => simp only [map_add,hx,hy,smul_add]
  | hs d _ hx => rw [map_smul,map_smul,hx,smul_comm]

def inclusion : F.W.Inclusion F'.W c where
  map := (L.map.comp F.ι).codRestrict F'.fixedSpace L.fixed
  injective := fun _ _ h ↦ F.injective (L.injective (congrArg Subtype.val h))
  grade := L.grade
  old := fun i j h x ↦ Subtype.ext (L.old i j h (F.ι x))
  top := fun x ↦ Subtype.ext (L.new _ _ e.j.top (F.ι x))
  bottom := fun x ↦ Subtype.ext (L.new _ _ e.j.bottom (F.ι x))

end Lift
end ColumnsExtension
end Stage
end Upq.Oscillator
end
