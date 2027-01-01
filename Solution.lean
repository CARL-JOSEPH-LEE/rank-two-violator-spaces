module

public import Mathlib
public import Paper.Violators

@[expose] public section

namespace Registry

open Finset
open scoped Classical
variable {X : Type}

/-- A minimal subset with the same violators as the given subinstance. -/
def Basis (V : Finset X → Finset X) (S e : Finset X) : Prop :=
  e ⊆ S ∧ V e = V S ∧ ∀ t ⊆ e, V t = V e → t = e

/-- Local comparison of subsets of U. -/
def Compare (U : Finset X) (V : Finset X → Finset X) (S T : Finset X) : Prop :=
  S ⊆ U ∧ T ⊆ U ∧ Disjoint S (V T)

/-- Local comparison admits an integer potential detecting every change in the violator set. -/
theorem potential (U : Finset X) (V : Finset X → Finset X)
    (consistent : ∀ S ⊆ U, Disjoint S (V S))
    (locality : ∀ S T, S ⊆ T → T ⊆ U → Disjoint T (V S) → V S = V T)
    (unique : ∀ S ⊆ U, ∃! e, Basis V S e)
    (dim : ∀ S ⊆ U, ∀ e, Basis V S e → e.card ≤ 2) :
    ∃ w : Finset X → ℤ, ∀ S ⊆ U, ∀ T ⊆ U, Disjoint S (V T) →
      w S ≤ w T ∧ (w S = w T ↔ V S = V T) := IntervalPriorityApplication.potential U V consistent locality unique dim

/-- Mutually reachable subinstances have the same violators and mutually reachable bases coincide. -/
theorem acyclic (U : Finset X) (V : Finset X → Finset X)
    (consistent : ∀ S ⊆ U, Disjoint S (V S))
    (locality : ∀ S T, S ⊆ T → T ⊆ U → Disjoint T (V S) → V S = V T)
    (unique : ∀ S ⊆ U, ∃! e, Basis V S e)
    (dim : ∀ S ⊆ U, ∀ e, Basis V S e → e.card ≤ 2) :
    ∀ S T, Relation.TransGen (Compare U V) S T → Relation.TransGen (Compare U V) T S →
      V S = V T ∧ (Basis V S S → Basis V T T → S = T) := IntervalPriorityApplication.acyclic U V consistent locality unique dim

end Registry
