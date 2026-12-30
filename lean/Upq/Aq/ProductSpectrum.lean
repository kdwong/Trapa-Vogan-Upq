import Upq.Aq.LineEntries
import Upq.Aq.MiddleRoots

/-! # Numbering the middle block by its original row -/
noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q m n : ℕ} {J : Columns} {G : UnitaryPair p q}

namespace Middle
variable {p' q' : ℕ} {e : ℤ} {hn : 0 < p+q} {ha : 0 < m+n}
  {d : Layout (frame p q m n e hn ha) p' q'} (s : Middle e hn ha d)


def slots : Fin (p+q) ≃ d.fiber (mid e hn ha) :=
  Equiv.ofBijective (fun i ↦ ⟨s.idx i, s.member i⟩) (by
    constructor
    · exact fun _ _ h ↦ s.idx.injective (congrArg Subtype.val h)
    rintro ⟨a,ha'⟩
    obtain ⟨i,rfl⟩ := (s.range a).mpr ha'
    exact ⟨i,rfl⟩)

def numbering : d.Numbering where
  number k :=
    if h : k = mid e hn ha then by
      subst k
      exact s.slots.symm
    else d.numbered.number k

theorem number_idx (i : Fin (p+q)) : s.numbering.index (s.idx i) = i.val := by
  rw [s.numbering.index_eq (show d.block (s.idx i) = mid e hn ha from s.member i)]
  simp only [numbering]
  exact congrArg Fin.val (s.slots.symm_apply_apply i)

theorem position_idx {a : Fin (p'+q')} {i : Fin (p+q)}
    (h : s.numbering.order a = s.idx i) : m+n + i.val = a.val := by
  have he := s.numbering.position a
  rw [h,s.number_idx,s.member_val] at he
  simpa [frame,Column.size] using he

def label (f : Fin (p+q) → ℤ) (a : Fin (p'+q')) : ℤ :=
  if h : d.block a = mid e hn ha then
    f (s.slots.symm ⟨a,h⟩) + (↑(m+n) : ℤ)
  else s.numbering.label a

theorem label_idx (f : Fin (p+q) → ℤ) (i : Fin (p+q)) :
    s.label f (s.idx i) = f i + (↑(m+n) : ℤ) := by
  rw [label,dif_pos (show d.block (s.idx i) = mid e hn ha from s.member i)]
  exact congrArg (fun j ↦ f j + (↑(m+n) : ℤ)) (s.slots.symm_apply_apply i)

theorem label_out (f : Fin (p+q) → ℤ) {i : Fin (p'+q')} (h : (d.block i).val ≠ 1) :
    s.label f i = s.numbering.label i :=
  dif_neg (fun he ↦ h (congrArg Fin.val he))

theorem labels_outer (f : Fin (p+q) → ℤ) (k : Fin (frame p q m n e hn ha).length)
    (h : k.val ≠ 1) :
    ∑ a : d.fiber k, ({s.label f a.val} : Multiset ℤ) = (frame p q m n e hn ha)[k].entries := by
  rw [← s.numbering.labels]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [s.label_out f (by rw [a.property]; exact h)]

theorem labels_inner (f : Fin (p+q) → ℤ) :
    ∑ a : d.fiber (mid e hn ha), ({s.label f a.val} : Multiset ℤ) =
      raise (m+n) (List.ofFn f) := by
  rw [← Equiv.sum_comp s.slots (fun a ↦ ({s.label f a.val} : Multiset ℤ)),raise,
    Multiset.map_coe,List.map_ofFn,Layout.coe_ofFn]
  exact sum_congr rfl fun i _ ↦ congrArg (fun z ↦ ({z} : Multiset ℤ)) (s.label_idx f i)

theorem row (f : Fin (p+q) → ℤ) :
    (List.ofFn (s.label f ∘ s.numbering.order) : Multiset ℤ) =
      enlarged (p+q) (m+n) e (List.ofFn f) := by
  rw [s.numbering.label_sum]
  let F := fun k : Fin (frame p q m n e hn ha).length ↦
    ∑ a : d.fiber k, ({s.label f a.val} : Multiset ℤ)
  have he : ∑ k, F k = F ⟨0,by simp [frame]⟩ + (F (mid e hn ha) + F ⟨2,by simp [frame]⟩) :=
    (Fin.sum_univ_three F).trans (add_assoc _ _ _)
  rw [he]
  unfold F
  rw [s.labels_outer f ⟨0,by simp [frame]⟩ (by simp),
    s.labels_outer f ⟨2,by simp [frame]⟩ (by simp),s.labels_inner]
  rfl

end Middle

/-! ## The character formula for a middle module between two determinant lines -/

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

namespace Relative.ProductCoordinates
variable {p' q' : ℕ} {H : UnitaryPair p' q'} {e : ℤ} {hn : 0 < p+q} {ha : 0 < m+n}
  {X : Representations.{0} G.pair} {P : Parabolic H (frame p q m n e hn ha)}
  {Z : Representations.{0} P.pair} (C : ProductCoordinates X Z)
local notation "M" => UnitaryMatrixLie p q

open Central
variable (f : Fin (p+q) → ℤ)

abbrev row := C.s.label f ∘ C.s.numbering.order

theorem highest_inner (a : Fin (p'+q')) (i : Fin (p+q))
    (h : C.s.numbering.order a = C.s.idx i) :
    highest _ (C.row f) a = highest _ f i := by
  rw [highest_eq,highest_eq,row,Function.comp_apply,h,C.s.label_idx]
  have he := C.s.position_idx h
  have hr := P.layout.rank_total
  simp only [frame,rank_cons,Column.size,rank_nil] at hr
  have h' : f i + (↑(m+n):ℤ) + 1 - ↑(p'+q') + a.val = f i + 1 - ↑(p+q) + i.val := by omega
  exact_mod_cast h'

theorem highest_outer (a : Fin (p'+q'))
    (h : (P.layout.block (C.s.numbering.order a)).val ≠ 1) :
    highest _ (C.row f) a = (P.weight (C.s.numbering.order a) : ℂ) := by
  rw [highest_eq,row,Function.comp_apply,C.s.label_out f h,Parabolic.weight]
  exact_mod_cast C.s.numbering.label_weight a

theorem ordered_lower (a b : Fin (p'+q')) (hab : b < a)
    (h : P.layout.block (C.s.numbering.order a) = P.layout.block (C.s.numbering.order b))
    (v : U P.levi) : C.μ f (ι (P.N.projection (P.root h.le)) * v) = 0 := by
  by_cases hm : (P.layout.block (C.s.numbering.order a)).val = 1
  · obtain ⟨i,hi⟩ := (C.s.range_val _).mpr hm
    obtain ⟨j,hj⟩ := (C.s.range_val (C.s.numbering.order b)).mpr (by rw [← h]; exact hm)
    have hi' := C.s.position_idx hi.symm
    have hj' := C.s.position_idx hj.symm
    have hji : j < i := by omega
    have hh := C.μ_lower f i j hji v
    simp only [hi,hj] at hh
    exact hh
  rw [C.μ_outer _ _ _ hm h,if_neg (C.s.numbering.order.injective.ne hab.ne'),zero_mul]

theorem ordered_diag (a : Fin (p'+q')) (v : U P.levi) :
    C.μ f (ι (P.N.projection (P.root (i := C.s.numbering.order a) le_rfl)) * v) =
      highest _ (C.row f) a * C.μ f v := by
  by_cases hm : (P.layout.block (C.s.numbering.order a)).val = 1
  · obtain ⟨i,hi⟩ := (C.s.range_val _).mpr hm
    rw [C.highest_inner f a i hi.symm,← hi]
    exact C.μ_diag f i v
  rw [C.μ_outer _ _ _ hm rfl,if_pos rfl,C.highest_outer f a hm]

include C in
theorem spectrum {L : Multiset ℤ} (hs : Spectrum G X L)
    {Y : Representations.{0} H.pair} {j : ℕ} (iso : Y ≅ (P.N.rightInductionFunctor H.algebraic.preservesBracket j).obj Z) :
    Spectrum H Y (enlarged (p+q) (m+n) e L) := by
  obtain ⟨g,rfl,hg⟩ := hs
  rw [← C.s.row g]
  exact P.spectrum_by_functional Z iso (C.μ g) (C.μ_one g)
    (C.μ_center (Central.character_of_row hg)) _ C.s.numbering.antitone (C.row g)
    (C.ordered_lower g) (C.ordered_diag g)

end Relative.ProductCoordinates

theorem ExtendsBy.spectrum {p' q' : ℕ} {H : UnitaryPair p' q'} {e : ℤ}
    {hn : 0 < p+q} {ha : 0 < m+n} {X : Representations.{0} G.pair} {Y : Representations.{0} H.pair}
    {L : Multiset ℤ} (he : ExtendsBy e hn ha G H X Y) (hs : Spectrum G X L) :
    Spectrum H Y (enlarged (p+q) (m+n) e L) := by
  obtain ⟨P,Z,hp,⟨iso⟩⟩ := he
  obtain ⟨C⟩ := Relative.product_coordinates hp
  exact C.spectrum hs iso

end Upq.Aq

end
