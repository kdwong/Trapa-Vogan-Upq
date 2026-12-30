import Upq.Presentations

/-! # The common endpoint lattice, Section 5.1

The doubled origin is a single integer r. We take r = D+1 for a
module of rank (n+D,n). Translating each endpoint by −r/2 translates
the angular character by −r and leaves all radii unchanged. -/

noncomputable section
namespace Upq.Angular
variable {n p d : ℕ}

def translate (γ : Weight n) (r : ℤ) : Weight n := fun i ↦ γ i + r

theorem translate_antitone {γ : Weight n} (h : Antitone γ) (r : ℤ) : Antitone (translate γ r) :=
  fun _ _ hij ↦ add_le_add_left (h hij) r

@[simp] theorem translate_neg (γ : Weight n) (r : ℤ) :
    translate (translate γ r) (-r) = γ := by funext i; simp [translate]

theorem First.translate {γ δ : Weight n} (h : First γ δ) (r : ℤ) :
    First (translate γ r) (translate δ r) := by
  obtain ⟨ha,i,j,hij,rfl⟩ := h
  refine ⟨translate_antitone ha r,i,j,hij,?_⟩
  funext a
  simp only [Angular.translate,Pi.add_apply,Pi.sub_apply]
  omega

abbrev Character := ℤ × ℝ

def characters (γ : Weight n) (ν : Fin n → ℝ) : Multiset Character :=
  Finset.univ.val.map (fun i ↦ (γ i,ν i))

def Row.character (r : ℤ) (x : Row) : Character := (x.γ+r,x.radius)

def ClassOf (r : ℤ) (L : Rows) := L.map (Row.character r)

theorem Order.characters_eq (A : Order n) (r : ℤ) :
    characters (translate A.γ r) A.ν = ClassOf r A.rows := by
  rw [ClassOf,Order.rows,Multiset.map_map]
  rfl

end Upq.Angular
