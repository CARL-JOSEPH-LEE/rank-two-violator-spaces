module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.SampleCompression.RankTwoIntervalPriority

@[expose] public section

namespace IntervalPriorityApplication

open Finset PairBasis
open scoped Classical

variable {X : Type} [DecidableEq X]

/-- A partition into Boolean intervals, represented by the map to their
    lower endpoints. This formula also requires *every* intermediate set
    to be in the family, even when the family is only an upper ideal. -/
def Blocks (B : Finset (Finset X)) (k : Finset X → Finset X) : Prop :=
  ∀ S ∈ B, (k S).card ≤ 2 ∧ ∃ D, ∀ T : Finset X,
    T ∈ B ∧ k T = k S ↔ k S ⊆ T ∧ T ⊆ D

theorem rule_iff {A B : Finset (Finset X)} (down : Hereditary A)
    (sub : B ⊆ A) (up : Upper A B) (k : Finset X → Finset X) :
    Rule B k ↔ Blocks B k := by
  constructor
  · intro rule S hs
    obtain ⟨D, hd, eq, top⟩ := rule.intervals.top S hs
    refine ⟨(rule S hs).2.2.1, D, ?_⟩
    intro T
    constructor
    · rintro ⟨ht, t⟩
      exact ⟨t ▸ (rule T ht).2.1, top T ht t⟩
    · rintro ⟨st, td⟩
      have h := up _ (rule S hs).1 _ (down D (sub hd) T td) st
      exact ⟨h, (rule.intervals.keep D hd T (eq.symm ▸ st) td).trans eq⟩
  · intro h S hs
    obtain ⟨size, D, blk⟩ := h S hs
    obtain ⟨ks, sd⟩ := (blk S).mp ⟨hs, rfl⟩
    refine ⟨((blk _).mpr ⟨Subset.refl _, ks.trans sd⟩).1, ks, size, ?_, ?_⟩
    · intro T lo hi
      exact ((blk _).mpr ⟨lo, hi.trans sd⟩).2
    · intro T ht eq
      exact (blk _).mpr ⟨ks.trans subset_union_left,
        union_subset sd ((blk _).mp ⟨ht, eq.symm⟩).2⟩

/-- Characterization expressed directly for prescribed interval partitions. -/
theorem classification (A : Finset (Finset X)) (h : Hereditary A) :
    (SectionPeels A ↔ (∃ k, Blocks A k) ∧
      ∀ k, Blocks A k → ∃ p, Ranks A k p) ∧
    (SectionPeels A ↔ (∃ k, Blocks A k) ∧
      ∀ B ⊆ A, Upper A B → ∀ k, Blocks B k → ∃ p, Ranks B k p) := by
  have self : Upper A A := fun _ _ _ ht _ => ht
  have full := rule_iff h (Subset.refl A) self
  obtain ⟨f, g⟩ := PairBasis.classification h
  constructor
  · simpa only [Full, full] using f
  · refine g.trans ?_
    unfold Relative
    simp only [full]
    exact and_congr_right fun _ => forall_congr' fun B => forall_congr' fun sub =>
      forall_congr' fun up => forall_congr' fun k =>
        imp_congr_left (rule_iff h sub up k)

end IntervalPriorityApplication
