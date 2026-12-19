module

public import Mathlib.Logic.Relation

/-!
# The reflexive transitive closure of a symmetric relation is symmetric

The form with the symmetry of the relation as a hypothesis, of Mathlib's instance
`Relation.ReflTransGen.stdSymm`.
-/

@[expose] public section

namespace Relation.ReflTransGen

variable {α : Type*} {r : α → α → Prop}

theorem symm_of_symm (hr : ∀ a b, r a b → r b a) {a b : α} (h : ReflTransGen r a b) :
    ReflTransGen r b a :=
  have : Std.Symm r := ⟨hr⟩
  Std.Symm.symm a b h

end Relation.ReflTransGen
