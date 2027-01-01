module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Violators

@[expose] public section

/-! Complementing a prescribed partition of the faces of a simplicial
    complex. The conclusion says which facet is first at each face. -/
namespace IntervalPriorityApplication

open Finset
open scoped Classical

variable {X : Type} {U : Finset X}

theorem reverse_inclusion {A B : Finset X} (h : A ⊆ B) : U \ B ⊆ U \ A := by
  intro x hx
  obtain ⟨hU, hb⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hU, fun ha => hb (h ha)⟩

theorem reverse_twice {A : Finset X} (h : A ⊆ U) : U \ (U \ A) = A := by
  ext x
  simp only [mem_sdiff]
  have hx : x ∈ A → x ∈ U := fun ha => h ha
  tauto

/-- F(S) is the top of the block of S, with prescribed restriction face R(F(S)).
    For facet tops, sorting by increasing rank gives precisely these new faces.
    The proof also covers nonmaximal tops missing at most two vertices. -/
theorem prescribed (U : Finset X) (K : Finset (Finset X))
    (F R : Finset X → Finset X)
    (inside : ∀ S ∈ K, S ⊆ U)
    (down : ∀ S ∈ K, ∀ T ⊆ S, T ∈ K)
    (tops : ∀ S ∈ K, F S ∈ K ∧ (U \ F S).card ≤ 2)
    (blocks : ∀ S ∈ K, ∀ T ∈ K, F T = F S ↔ R (F S) ⊆ T ∧ T ⊆ F S) :
    ∃ rank : Finset X → ℕ, ∀ S ∈ K, ∀ T ∈ K, S ⊆ T →
      F S ≠ T → rank (F S) < rank T := by
  let B := U.powerset.filter fun A => U \ A ∈ K
  let k := fun A => U \ F (U \ A)
  have sub : ∀ A ∈ B, A ⊆ U := fun _ ha => mem_powerset.mp (mem_filter.mp ha).1
  have rev : ∀ A ∈ B, U \ A ∈ K := fun _ ha => (mem_filter.mp ha).2
  have dual : ∀ S ∈ K, U \ S ∈ B := by
    intro S hs
    refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, ?_⟩
    rwa [reverse_twice (inside S hs)]
  have up : ∀ A ∈ B, ∀ T ⊆ U, A ⊆ T → T ∈ B := by
    intro A ha T ht at'
    exact mem_filter.mpr ⟨mem_powerset.mpr ht, down _ (rev A ha) _ (reverse_inclusion at')⟩
  have law : PairBasis.Rule B k := by
    intro A ha
    have ca := rev A ha
    have fa := (tops _ ca).1
    obtain ⟨low, high⟩ := (blocks _ ca _ ca).mp rfl
    refine ⟨dual _ fa, ?_, (tops _ ca).2, ?_, ?_⟩
    · simpa only [reverse_twice (sub A ha)] using reverse_inclusion (U := U) high
    · intro T kt ta
      have ct := down _ fa (U \ T) (by
        have h := reverse_inclusion (U := U) kt
        simpa only [k, reverse_twice (inside _ fa)] using h)
      have h : U \ T ⊆ F (U \ A) := by
        simpa only [k, reverse_twice (inside _ fa)] using reverse_inclusion (U := U) kt
      have eq := (blocks _ ca _ ct).mpr ⟨low.trans (reverse_inclusion ta), h⟩
      exact congrArg (fun Z => U \ Z) eq
    · intro T ht eq
      have cu := up _ ha _ (union_subset (sub _ ha) (sub _ ht)) subset_union_left
      have ft := (tops _ (rev T ht)).1
      have same : F (U \ A) = F (U \ T) := by
        simpa only [k, reverse_twice (inside _ fa), reverse_twice (inside _ ft)]
          using congrArg (fun Z => U \ Z) eq
      have low' := ((blocks _ ca _ (rev _ ht)).mp same.symm).1
      have meet : R (F (U \ A)) ⊆ U \ (A ∪ T) := by
        intro x hx
        obtain ⟨hu, xa⟩ := mem_sdiff.mp (low hx)
        exact mem_sdiff.mpr ⟨hu, fun h => (mem_union.mp h).elim xa (mem_sdiff.mp (low' hx)).2⟩
      have h := (blocks _ ca _ (rev _ cu)).mpr
        ⟨meet, (reverse_inclusion subset_union_left).trans high⟩
      exact ⟨cu, congrArg (fun Z => U \ Z) h⟩
  obtain ⟨p, hp⟩ := row B k sub up law
  refine ⟨fun T => p (U \ T), ?_⟩
  intro S hs T ht st ne
  have e : k (U \ S) = U \ F S := by simp only [k, reverse_twice (inside S hs)]
  change p (U \ F S) < p (U \ T)
  rw [← e]
  apply hp _ (dual S hs) _ (reverse_inclusion st)
  intro bad
  rw [e] at bad
  apply ne
  simpa only [reverse_twice (inside _ (tops S hs).1), reverse_twice (inside _ ht)]
    using congrArg (fun Z => U \ Z) bad

end IntervalPriorityApplication
