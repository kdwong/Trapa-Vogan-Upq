import Upq.Aq.RealEuler
import Upq.Aq.EulerTrace

/-! # The exterior tensor law after an increasing change of coordinates

A labelled enumeration of the restored entries is transported once.
The same labelling then controls every translated character. -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf

section
open scoped Classical
variable {p q n : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J : Columns} {c d : Column} {k δ : ℤ} {α β γ : Type}

variable {f : ℤ → ℤ}

theorem open_shift (a k : ℤ) (I : Columns) : opens a (shift k I) = opens a I := by
  induction I generalizing a <;> simp_all [shift,Column.shift]

theorem close_shift (a k : ℤ) (I : Columns) : closes a (shift k I) = closes a I := by
  induction I generalizing a <;> simp_all [shift,Column.shift]

theorem entries_shift (a k : ℤ) (I : Columns) :
    cells a (shift k I) = (cells a I).map (translateCell k id) := by
  induction I generalizing a <;>
    simp_all [shift, stripe, Column.entries_shift, Function.comp_def, translateCell]

theorem deform_id (V : EulerMap G) (I : Columns) (k : ℤ) :
    deform V I k id = initial V (shift k I) := by
  rw [initial,open_shift,close_shift,entries_shift]
  rfl

theorem transport_labels [Fintype α] {x : α → ℤ} (hx : enum x = entries I) :
    ∃ a : α → ℤ, enum (fun i ↦ (a i,x i)) = cells 0 I := by
  have hc := congrArg Multiset.card hx
  simp only [enum_card,card_entries] at hc
  obtain ⟨v,hv⟩ := enumerate (α := α) (cells 0 I) (by simp [hc])
  have h : enum (Prod.snd ∘ v) = enum x := by rw [← enum_map,hv,cells_snd,hx]
  obtain ⟨e,rfl⟩ := enum_equiv h
  exact ⟨Prod.fst ∘ v ∘ e,(enum_comp e v).trans hv⟩

theorem Family.tensor_law (M : Family G) (hs : Signature I p q) (k : ℤ) :
    TensorLaw (fun m E ↦ M.project 1 m E) (entries I) k (deform M.V I k) := by
  intro x hx
  obtain ⟨a,ha⟩ := transport_labels hx
  let l := fun (y : Fin (entries I).card → ℤ) i ↦ (a i,y i)
  have hv (g : ℤ → ℤ) : enum (l (coords k g x)) = (cells 0 I).map (translateCell k g) := by
    rw [← ha,enum_map]
    rfl
  refine ⟨fun y ↦ M.V (opens 0 I) (closes 0 I) (enum (l y)),fun g _ ↦ ?_,?_⟩
  · exact congrArg (M.V (opens 0 I) (closes 0 I)) (hv g)
  intro f hf m E
  let v := l (coords k f x)
  have hr : (enum v).Nodup := by
    rw [show enum v = _ from hv f,Multiset.nodup_map_iff_of_injective (Contours.regularize k hf)]
    exact cells_nodup 0 I
  have hc : (enum v).map Prod.fst = opens 0 I + closes 0 I := by
    rw [show enum v = _ from hv f,Multiset.map_map]
    exact cells_fst 0 I
  rw [deform,← hv f]
  refine (M.tensor hs v hr hc _ (Or.inl rfl) m E).trans ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have he : move 1 v s = l (raiseBy (coords k f x) s) := by
    funext i
    simp only [move,l,v,raiseBy,one_mul]
  rw [he,enum_map]
  rfl
end

section
open Angular
open scoped Classical
variable {p q n h : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J U V : Columns} {w c : Column} {D S T : Rows} {A : Order q} {s : Table q}
  {t a b k r z : ℤ} {f g : ℤ → ℤ} {α β : Type} {L E : Multiset ℤ}

/-! ## Classical induction formulas in the group of virtual characters

The basis consists of simple Harish–Chandra modules up to isomorphism.
The order compares the coefficients of each simple module. The two
induction formulas must refer to the very same tensor and projection
operators. The analytic and compact conventions are recorded in
entries 21–22 of the catalogue of assumptions.
-/

/-- The centered alternating sum of cohomological inductions of
finite-dimensional Levi types with restored coordinates f(x)+k. -/
structure CohomologicalFormulas (G : UnitaryPair p q) (P : Laurent q) (H : Weyl q)
    (π : Projectors G) (C : Cohomological G) : Prop where
  /-- Tensor identity and the exterior Pieri rule, before selection. -/
  tensor : ∀ {J}, Signature J p q → ∀ k, TensorLaw (fun m E ↦ π m E) (entries J) k (C J k)
  /-- Concentration for characters in Trapa's mediocre range. -/
  zero : ∀ {J k} {X : Representations.{0} G.pair}, Signature J p q → Admissible J →
    Induces G (shift k J) X → Subsingleton X.V → C J k id = 0
  simple : ∀ {J k} {X : Representations.{0} G.pair}, Signature J p q → Admissible J →
    Induces G (shift k J) X → ∀ (hc : X.IsHarishChandra) (hi : X.IsIrreducible),
      C J k id = singletonClass G ⟨X,hc,hi⟩
  /-- Knapp–Vogan (5.108a), in Weyl numerator form. -/
  euler : TorusFormula G P H C

/-- The joint choice of exterior powers, normalized cohomological and
real induction, and compact weight multiplicities. -/
structure Formulas (G : UnitaryPair p q) where
  P : Laurent q
  H : Weyl q
  π : Projectors G
  positive : ∀ m E, Monotone (π m E)
  C : Cohomological G
  R : Principal G
  coho : CohomologicalFormulas G P H π C
  real : PrincipalFormulas G H π R

/-- The compact Euler and Weyl character formulas for the same
Euler operation as in the cohomological tensor identity. -/
axiom External.compactCharacter (G : UnitaryPair p q) :
    Refine.SeriesFormula G (External.leviCharacters G).V

/-- Normalized real induction and its tensor identity on the inducing
torus. The exterior action is the one on actual composition factors. -/
axiom External.principalCharacter (G : UnitaryPair p q) (T : Exterior G) :
    Nonempty (Isotropic.PrincipalOperation G T)

theorem External.inductionFormulas (G : UnitaryPair p q) :
    Refine.TraceFormula G (External.leviCharacters G).V ∧
      Nonempty (Isotropic.RealInduction G (External.eulerInduction G).T) := by
  obtain ⟨M⟩ := External.principalCharacter G (External.eulerInduction G).T
  exact ⟨(External.compactCharacter G).trace,⟨M.induction⟩⟩

theorem formulas (G : UnitaryPair p q) : Nonempty (Formulas G) := by
  let M := External.leviCharacters G
  obtain ⟨h,⟨R₀⟩⟩ := External.inductionFormulas G
  let R := R₀.selected
  refine ⟨Laurent.coefficients q,Contours.weyl q,M.project 1,M.positive 1 (.inl rfl),deform M.V,R.ordinary,
    ⟨fun hs ↦ M.tensor_law hs,?_,?_,Contours.torus_formula (Refine.euler h.euler)⟩,R.principal⟩
  · intro J k X hs ha hx hn
    rw [deform_id]
    exact M.zero (hs.shift k) (ha.shift k) hx hn
  intro J k X hs ha hx hc hi
  rw [deform_id]
  exact M.simple (hs.shift k) (ha.shift k) hx hc hi

/-! ## Comparison of the projected modules -/

namespace Formulas
variable (M : Formulas G)

theorem detects (hi : Square q I) (hw : Cover p q I w k) (hx : Induced G I w k X)
    (hs : Ordered I s) (hf : Inflation f) (hl : L.card = q)
    (h : Character M.H.K (originAt p q k) f I s L ≠ 0) : Nontrivial X.V := by
  by_contra hn
  have hz := M.coho.zero (hw.signature hi.sig) (hw.admissible hi.adm) hx
    (not_nontrivial_iff_subsingleton.mp hn)
  have ht := (M.coho.tensor (hw.signature hi.sig) k).zero hz (fun m E ↦ map_zero (M.π m E)) hf
  apply (TorusFormula.character M.coho.euler hi.sig hw hs hf hl).mpr h
  rw [ht,map_zero]

theorem coho_simple (hi : Square q I) (hw : Cover p q I w k) (hx : Induced G I w k X)
    (F : LargeFlag G X A (originAt p q k)) :
    M.C (I++[w]) k id = singletonClass G ⟨F.Z.Y,F.Z.hc,F.Z.simple⟩ := by
  have he : Induced G I w k F.Z.Y := F.target.symm ▸ hx
  exact M.coho.simple (hw.signature hi.sig) (hw.admissible hi.adm) he F.Z.hc F.Z.simple

theorem initial (hi : Square q I) (hw : Cover p q I w k) (hx : Induced G I w k X)
    (hs : Ordered I s) (ha : A.Presents D) (F : LargeFlag G X A (originAt p q k)) :
    Character M.H.K (originAt p q k) id I s (sums (originAt p q k) id D) ≠ 0 := by
  have hq : (sums (originAt p q k) id D).card = q := (sums_card ..).trans (A.card D ha)
  apply (TorusFormula.character M.coho.euler hi.sig hw hs id_inflation hq).mp
  rw [M.coho_simple hi hw hx F,mult_single,tested_id hw.count,sums_id ha,compactType.lower F.angle]
  exact_mod_cast (mult_nonzero F.Z.hc (F.occurs F.Z)).ne'

theorem principalClass (hi : Square q I) (hw : Cover p q I w k) (hx : Induced G I w k X)
    (F : LargeFlag G X A (originAt p q k)) :
    0 < M.C (I++[w]) k id ∧ M.C (I++[w]) k id ≤ M.R A w k id := by
  rw [M.coho_simple hi hw hx F]
  refine ⟨lt_of_le_of_ne (Finsupp.single_nonneg.mpr (by decide)) ?_,
    M.real.quotient hw.pure hw.count hw.low F.F F.Z⟩
  exact Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)

include M in
/-- Projection in exterior degree zero forces equality of the two
infinitesimal characters before translation. -/
theorem same_labels (hi : Square q I) (hw : Cover p q I w k) (hx : Induced G I w k X)
    (F : LargeFlag G X A (originAt p q k)) :
    entries (I++[w]) = endpoints A.rows + w.entries := by
  obtain ⟨hp,h⟩ := M.principalClass hi hw hx F
  let E := liftIC (entries (I++[w])) k id
  have he := M.positive 0 E h
  have hu := (M.coho.tensor (hw.signature hi.sig) k).central id_inflation E
  have hv := (M.real.tensor A w k hw.pure hw.count hw.low).central id_inflation E
  rw [hu,hv,if_pos (show liftIC (entries (I++[w])) k id = E from rfl)] at he
  split at he
  · rename_i heq
    exact (translateEntries_inj k heq).symm
  exact (hp.not_ge he).elim

theorem translated (hi : Square q I) (hw : Cover p q I w k) (hx : Induced G I w k X)
    (F : LargeFlag G X A (originAt p q k)) (hf : Inflation f) :
    0 ≤ M.C (I++[w]) k f ∧ M.C (I++[w]) k f ≤ M.R A w k f := by
  have h := M.coho.tensor (hw.signature hi.sig) k
  rw [same_labels M hi hw hx F] at h
  obtain ⟨hp,hle⟩ := M.principalClass hi hw hx F
  refine h.preserve (M.real.tensor A w k hw.pure hw.count hw.low)
    (fun u v ↦ 0 ≤ u ∧ u ≤ v) ⟨hp.le,hle⟩ ?_ hf
  intro m E u v h
  exact ⟨(map_zero (M.π m E)).symm.trans_le (M.positive m E h.1),M.positive m E h.2⟩

theorem principal_mult (hi : Square q I) (hw : Cover p q I w k) (hx : Induced G I w k X)
    (F : LargeFlag G X A (originAt p q k)) (hs : Ordered I s)
    (hf : Inflation f) (hl : L.card = q)
    (h : Character M.H.K (originAt p q k) f I s L ≠ 0) :
    mult G (tested w q f) L (M.R A w k f) ≠ 0 := by
  obtain ⟨hp,hle⟩ := M.translated hi hw hx F hf
  have hu := mult_mono G (tested w q f) L hp
  rw [map_zero] at hu
  exact ((lt_of_le_of_ne hu ((TorusFormula.character M.coho.euler hi.sig hw hs hf hl).mpr h).symm).trans_le
    (mult_mono G _ _ hle)).ne'

end Formulas

/-! ## The compact tests of Section 23 -/

theorem principal_lower (M : Formulas G) (hw : Cover p q I w k)
    (ha : A.Presents D) (hf : Inflation f) (hl : L.card = q)
    (h : mult G (tested w q f) L (M.R A w k f) ≠ 0) :
    M.H.K L (sums (originAt p q k) f D) ≠ 0 := by
  have hp : (tested w q f).card = p := (tested_card ..).trans hw.count
  obtain ⟨a,b,h₁,h₂,h₃⟩ := M.real.restriction hw.pure hw.count hw.low hf _ _ hp hl h
  have hu : (enum a + residual w f).card = p := by simp [residual,hw.count]
  have hz := upper_zero (CompactWeights.triangular p) hw.count hf a
    (CompactWeights.central p _ _ hp hu h₁) h₁
  have hb : b = angle (originAt p q k) f ∘ A.row :=
    funext fun i ↦ by simpa only [hz,zero_add,Function.comp_apply] using h₃ i
  rw [sums,← ha.1]
  rw [hb,← enum_map] at h₂
  exact h₂

theorem tests (M : Formulas G) (hi : Square q I) (hw : Cover p q I w k)
    (hx : Induced G I w k X) (hs : Ordered I s) : CompactTests M.H.K G I w k X s := by
  refine ⟨M.H.triangular,?_,?_⟩
  · intro f L hf hl h
    exact M.detects hi hw hx hs hf hl h
  intro D A ha F
  refine ⟨M.initial hi hw hx hs ha F,?_⟩
  intro f L hf hl h
  have hm := M.principal_mult hi hw hx F hs hf hl h
  exact (M.H.triangular.support _ _ hl ((sums_card ..).trans (A.card D ha))
    (principal_lower M hw ha hf hl hm)).1

theorem testFormula : TestFormula := by
  intro p q G I w k X hi hw hx
  obtain ⟨s,hs⟩ := ordered hi.sig
  obtain ⟨M⟩ := formulas G
  exact ⟨s,M.H.K,hs.array,tests M hi hw hx hs⟩

/-- Nonvanishing and identification, independently of the appended
covering string and with arbitrary repetitions in the coordinates. -/
theorem criterion : Criterion := TestFormula.criterion testFormula
end

end Upq.Aq.Pf

end