import Upq.Aq.GeneratedQuotient
import Upq.Aq.Recovery
import Upq.Aq.Simple
import Upq.Realization

/-! # The real principal series at large upper rank -/

noncomputable section
open ClassicalFPP
namespace Upq.Aq
open Angular

variable {p q h : ℕ} {L : Multiset ℤ} {r d : ℤ}
  {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {D : Blocks} {T : Rows} {A : Order q}

/-- Method II of Wong–Zhang, §2.2, for blocks without parallelograms.
There are no residual lower entries, and the residual compact entries
are twice ρ_h. Thus the compact representation on the remaining axes
is trivial. Only occurrence as a subquotient is used here. -/
axiom External.methodII (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hd : D.Labels G X) (hp : p = q+h)
    (h₁ : D.singles = Blocks.steps h) (h₂ : D.negatives = 0)
    (hn : ∀ b ∈ D, ¬ b.IsParallelogram)
    {γ : Angular.Weight q} {ν : Fin q → ℝ} {σ : Equiv.Perm (Fin q)}
    (he : characters γ ν = D.paired) (ha : Antitone γ)
    (hv : ∀ i, 0 ≤ ν i) (hs : Antitone (ν ∘ σ))
    {M : Representations.{0} G.pair} (F : G.Flag M γ ν σ) :
    X.IsSubquotient M

structure LargeFlag (G : UnitaryPair p q) (X : Representations.{0} G.pair) (A : Order q)
    (r : ℤ) where
  M : Representations.{0} G.pair
  F : G.Flag M (Angular.translate A.γ r) A.ν A.σ
  Z : G.SimpleQuotient M
  target : Z.Y = X
  angle : Antitone (Angular.translate A.γ r)
  occurs : ∀ U : G.SimpleQuotient M, G.Occurs U.Y (dominantLower p angle)
  bound : ∀ i, |Angular.translate A.γ r i| ≤ ((p-q:ℕ):ℤ)

theorem LargeFlag.fixed (F : LargeFlag G X A r) : UpperFixed G X := by
  refine ⟨dominantLower p F.angle,?_,fun _ ↦ rfl⟩
  have h := F.occurs F.Z
  rw [F.target] at h
  exact h

theorem toFlag (hc : X.IsHarishChandra) (hi : X.IsIrreducible) (hd : D.Labels G X)
    (hp : p = q+h) (hs : D.Saturated h) (he : ClassOf r T = D.paired)
    (hb : Bounded T r h) (ha : A.Presents T) : Nonempty (LargeFlag G X A r) := by
  let γ := Angular.translate A.γ r
  have hγ := translate_antitone ha.2.1 r
  have hb' := hb.angular ha
  have hc' : characters γ A.ν = D.paired := by
    unfold γ
    rw [A.characters_eq,ha.1,he]
  obtain ⟨M,⟨F⟩,ho⟩ := A.flag_lowest G hp hγ hb' ha.2.2
  obtain ⟨C,_,hr,_⟩ := F.picture (A := A)
  have hx := External.methodII hc hi hd hp hs.full hs.none hs.shapes hc' hγ
    A.nonnegative ha.2.2 F
  obtain ⟨Z,hZ⟩ := quotient_of_generating_type hx hc hi F.hc ho (Picture.line hr F.hc hγ)
    (Picture.occurs hr F.hc hγ) (hd.prescribed_type hs hγ hc').1
  exact ⟨M,F,Z,hZ,hγ,ho,by simpa [hp] using hb'⟩

/-- Lemma 21.4 in a common integral lattice. The identification is
available for every angular order and compatible radial order. -/
theorem large_flag (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hl : Spectrum G X L) (hp : p = q+h) (hw : Window q h L)
    (hshift : r + 2*d = 1 - (p+q:ℕ)) :
    ∃ T, T.card = q ∧ Bounded T r h ∧
      L = translateEntries (-d) (endpoints T) + string (q:ℤ) h ∧
      ∀ A : Order q, A.Presents T → Nonempty (LargeFlag G X A r) := by
  obtain ⟨D,hd,hs⟩ := External.labels hc hi hl
  obtain ⟨T,ht,hb,he,heq⟩ := integral_pairs hd.1 hs hp hw hshift
  exact ⟨T,ht,hb,heq,fun _ ha ↦ toFlag hc hi hd hp (Blocks.saturate hd.1 hs hp hw) he hb ha⟩

end Upq.Aq
